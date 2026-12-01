#!/usr/bin/env python3
"""Lean Cards backend.

Serves the static game and checks proofs by running the real Lean 4 compiler.
The client never sends Lean source: it sends card plays ("moves"), which the
server turns into tactics from a whitelist, so nothing arbitrary reaches Lean.
"""
import json
import os
import re
import subprocess
import tempfile
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

from levels import LEVELS, lemma_info

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", 8765))
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")


class BadMove(Exception):
    pass


# Lemma arguments are subterms of the goal: names, numbers, + * and brackets.
TERM = re.compile(r"^[A-Za-z0-9_' +*()]{1,200}$")
PRELUDE = open(os.path.join(ROOT, "lean", "Prelude.lean"), encoding="utf-8").read()


def hyp_name(move, key="hyp"):
    name = move.get(key, "")
    if not isinstance(name, str) or not IDENT.match(name):
        raise BadMove(f"bad name: {name!r}")
    return name


def term(arg):
    depth = 0
    for ch in arg if isinstance(arg, str) else "":
        depth += (ch == "(") - (ch == ")")
        if depth < 0:
            break
    if not isinstance(arg, str) or not TERM.match(arg) or depth != 0:
        raise BadMove(f"bad term: {arg!r}")
    return f"({arg})"


def move_to_tactic(level, move):
    """Turn a card play into a Lean tactic, rejecting anything unexpected:
    the card must be one the level deals."""
    card = move.get("card")
    if card not in level["cards"]:
        raise BadMove(f"card not in this level: {card!r}")
    arrow = "← " if move.get("reverse") else ""
    if card == "rfl":
        # Strict, like the Natural Number Game's: both sides must already match
        # as written. Plain `rfl` would compute, e.g. close a + 0 = a.
        return "with_reducible rfl"
    if card == "symm":
        return "symm"
    if card == "exact":
        # Strict like rfl: the fact must match the goal as written.
        return f"with_reducible exact {hyp_name(move)}"
    if card == "rw":
        # `rewrite` rather than `rw`: core `rw` tries rfl afterwards and would
        # close goals by itself, making the rfl card pointless.
        return f"rewrite [{arrow}{hyp_name(move)}]"
    if card == "induction":
        # Two goals, 0 and succ, with the hypothesis named ih. (Lines after the
        # first are indented to sit in the proof's tactic block.)
        v = hyp_name(move, "var")
        return f"induction {v} with\n  | zero => ?_\n  | succ {v} ih => ?_"
    info = lemma_info(card, level)
    if info and move.get("lemma") == card:
        args = move.get("args")
        if not isinstance(args, list) or len(args) != len(info["vars"]):
            raise BadMove(f"bad use of {card}: {args!r}")
        return f"rewrite [{arrow}{card}{''.join(' ' + term(a) for a in args)}]"
    raise BadMove(f"unknown card: {card!r}")


def library(level):
    """Lean source of every theorem proved before `level`, using each
    level's reference solution as the proof."""
    out = []
    for lvl in LEVELS.values():
        if lvl["theorem"] and lvl["position"] < level["position"]:
            body = "\n".join(f"  {move_to_tactic(lvl, m)}" for m in lvl["solution"])
            out.append(f"theorem {lvl['theorem']} {lvl['binders']} : {lvl['statement']} := by\n{body}\n")
    return "\n".join(out)


def lean_source(level, tactics):
    body = "\n".join(f"  {t}" for t in tactics) or "  skip"
    return (f"{PRELUDE}\n{library(level)}\n"
            f"theorem level {level['binders']} : {level['statement']} := by\n{body}\n")


def parse_goals(text):
    """Parse Lean's pretty-printed goal list ("x y : ℕ\\nh : ...\\n⊢ goal")."""
    goals = []
    for block in re.split(r"\n\s*\n", text.strip()):
        hyps, target, case = [], None, None
        lines = block.split("\n")
        i = 0
        while i < len(lines):
            line = lines[i]
            # continuation lines of a long hypothesis/target are indented
            while i + 1 < len(lines) and lines[i + 1].startswith("  "):
                i += 1
                line += " " + lines[i].strip()
            if line.startswith("case "):
                case = line[5:].strip()
            elif line.startswith("⊢"):
                target = line[1:].strip()
            elif " : " in line:
                names, typ = line.split(" : ", 1)
                hyps.append({"names": names.split(), "type": typ.strip()})
            i += 1
        if target is not None:
            goals.append({"case": case, "hyps": hyps, "target": target})
    return goals


def check(level_id, moves):
    level = LEVELS[level_id]
    tactics = [move_to_tactic(level, m) for m in moves]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(lean_source(level, tactics))
        path = f.name
    try:
        proc = subprocess.run(["lean", "--json", path], capture_output=True, text=True, timeout=60)
    finally:
        os.unlink(path)

    messages = [json.loads(l) for l in proc.stdout.splitlines() if l.startswith("{")]
    errors = [m for m in messages if m.get("severity") == "error"]
    unsolved = [m for m in errors if m.get("kind") == "Tactic.unsolvedGoals"]
    other = [m for m in errors if m not in unsolved]
    if other:
        # The last move failed; report Lean's own message.
        return {"ok": False, "error": other[0]["data"], "tactics": tactics}
    if proc.returncode != 0 and not unsolved:
        return {"ok": False, "error": proc.stderr or proc.stdout or "Lean failed", "tactics": tactics}
    goals = parse_goals(unsolved[0]["data"].split("\n", 1)[1]) if unsolved else []
    return {"ok": True, "solved": not goals, "goals": goals, "tactics": tactics}


class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *a, **kw):
        super().__init__(*a, directory=os.path.join(ROOT, "static"), **kw)

    def end_headers(self):
        self.send_header("Cache-Control", "no-store")
        super().end_headers()

    def _json(self, obj, status=200):
        data = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        if self.path.startswith("/api/level/"):
            lid = self.path.rsplit("/", 1)[1]
            if lid not in LEVELS:
                return self._json({"error": "no such level"}, 404)
            level = LEVELS[lid]
            # The client gets everything but the solution, plus what each
            # rule/theorem card says.
            public = {k: v for k, v in level.items() if k != "solution"}
            lemmas = {c: lemma_info(c, level) for c in level["cards"] if lemma_info(c, level)}
            return self._json({"id": lid, **public, "lemmas": lemmas})
        return super().do_GET()

    def do_POST(self):
        if self.path != "/api/check":
            return self._json({"error": "not found"}, 404)
        try:
            req = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))))
            if req.get("level") not in LEVELS:
                return self._json({"error": "no such level"}, 404)
            return self._json(check(req["level"], req.get("moves", [])))
        except BadMove as e:
            return self._json({"ok": False, "error": str(e)}, 400)


if __name__ == "__main__":
    print(f"Lean Cards on http://localhost:{PORT}")
    # Threaded: the client prefetches several checks at once.
    ThreadingHTTPServer(("127.0.0.1", PORT), Handler).serve_forever()
