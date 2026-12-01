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

from levels import LEVELS

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", 8765))
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")


class BadMove(Exception):
    pass


# Library lemmas the algebra cards rewrite with: name -> number of arguments.
LEMMAS = {
    "Nat.add_comm": 2, "Nat.mul_comm": 2, "Nat.add_assoc": 3,
    "Nat.left_distrib": 3, "Nat.right_distrib": 3,
    "Nat.add_zero": 1, "Nat.zero_add": 1, "Nat.mul_one": 1, "Nat.one_mul": 1,
}
# Lemma arguments are subterms of the goal: names, numbers, + * and brackets.
TERM = re.compile(r"^[A-Za-z0-9_' +*()]{1,200}$")


def hyp_name(move):
    hyp = move.get("hyp", "")
    if not IDENT.match(hyp):
        raise BadMove(f"bad hypothesis name: {hyp!r}")
    return hyp


def term(arg):
    depth = 0
    for ch in arg if isinstance(arg, str) else "":
        depth += (ch == "(") - (ch == ")")
        if depth < 0:
            break
    if not isinstance(arg, str) or not TERM.match(arg) or depth != 0:
        raise BadMove(f"bad term: {arg!r}")
    return f"({arg})"


def move_to_tactic(move):
    """Turn a card play into a Lean tactic, rejecting anything unexpected."""
    card = move.get("card")
    arrow = "← " if move.get("reverse") else ""
    if card == "rfl":
        # A strict rfl, like the Natural Number Game's: both sides must already
        # match as written. Plain `rfl` would compute, e.g. close x + 0 = x.
        return "with_reducible rfl"
    if card == "symm":
        return "symm"
    if card == "exact":
        # Strict like rfl: the fact must match the goal as written.
        return f"with_reducible exact {hyp_name(move)}"
    if card == "rw":
        # `rewrite` rather than `rw`: core `rw` tries rfl afterwards and would
        # close the goal by itself, making the rfl card pointless.
        return f"rewrite [{arrow}{hyp_name(move)}]"
    if "lemma" in move:
        name, args = move["lemma"], move.get("args")
        if LEMMAS.get(name) is None or not isinstance(args, list) or len(args) != LEMMAS[name]:
            raise BadMove(f"bad lemma use: {name!r} {args!r}")
        return f"rewrite [{arrow}{name} {' '.join(term(a) for a in args)}]"
    raise BadMove(f"unknown card: {card!r}")


def lean_source(level, tactics):
    body = "\n".join(f"  {t}" for t in tactics) or "  skip"
    # ℕ is Mathlib notation; core Lean needs it declared or it silently
    # becomes an auto-bound type variable.
    return f"notation \"ℕ\" => Nat\n\ntheorem level {level['binders']} : {level['statement']} := by\n{body}\n"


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
    tactics = [move_to_tactic(m) for m in moves]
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
            return self._json({"id": lid, **LEVELS[lid]})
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
