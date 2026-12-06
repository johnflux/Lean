#!/usr/bin/env python3
"""Lean Cards backend.

Serves the static game and checks proofs by running the real Lean 4 compiler.
The client never sends Lean source: it sends card plays ("moves"), which the
server turns into tactics from a whitelist, so nothing arbitrary reaches Lean.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import threading
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, unquote, urlsplit

from levels import GAMES, LEVELS, card_infos, game_map, lemma_info, public_level, script_info, world_map
import gameimport
import levels
from mathrepl import REPL, errors, sandboxed

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", 8765))
# A plain Lean name: letters of any alphabet (ε, N₁), digits, _ and '.
IDENT = re.compile(r"^[^\W\d][\w']*$")



# Game covers are photos and drawings thousands of pixels wide, shown a few
# hundred wide: the front page gets copies no wider than it asks for, made
# once (WebP, keeping any transparency, with cwebp; else a smaller PNG with
# macOS's sips) and kept in .cache/thumbs. (Without either: the original.)
THUMBS = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".cache", "thumbs")
_thumb_lock = threading.Lock()


def shrunk(path, width):
    """A copy of the image at path no wider than width (and smaller in bytes),
    or None."""
    if not path.lower().endswith((".png", ".jpg", ".jpeg", ".webp")):
        return None  # (an SVG is small, and sharp at any size)
    st = os.stat(path)
    key = hashlib.sha1(f"{path}|{st.st_mtime_ns}|{st.st_size}|{width}".encode()).hexdigest()[:16]
    better = lambda f: os.path.isfile(f) and os.path.getsize(f) < st.st_size
    with _thumb_lock:
        made = [os.path.join(THUMBS, key + ext) for ext in (".webp", ".png")]
        if any(os.path.isfile(f) for f in made):
            return next((f for f in made if better(f)), None)
        os.makedirs(THUMBS, exist_ok=True)
        # (never blown up: no wider than it is)
        w = min(width, _width(path) or width)
        if shutil.which("cwebp"):
            out = made[0]
            cmd = ["cwebp", "-quiet", "-q", "82", "-resize", str(w), "0", path, "-o", out]
        elif shutil.which("sips"):
            out = made[1]
            cmd = ["sips", "-s", "format", "png", "--resampleWidth", str(w), path, "--out", out]
        else:
            return None
        try:
            subprocess.run(cmd, check=True, capture_output=True, timeout=60)
        except (OSError, subprocess.SubprocessError):
            return None
        # (kept even if no smaller, so it isn't made again; then not used)
        return out if better(out) else None


def _width(path):
    """An image's width in pixels, from macOS's sips (None if it can't say)."""
    if not shutil.which("sips"):
        return None
    try:
        r = subprocess.run(["sips", "-g", "pixelWidth", path], capture_output=True, text=True, timeout=20)
        return int(r.stdout.rsplit(":", 1)[1])
    except (OSError, subprocess.SubprocessError, ValueError, IndexError):
        return None

class BadMove(Exception):
    pass


# Lemma arguments are subterms of the goal: names, numbers, + * and brackets.
# (^ for powers, Greek letters for names like ε)
TERM = re.compile(r"^[A-Za-z0-9_' +*()^α-ωΑ-Ω]{1,200}$")
PRELUDE = open(os.path.join(ROOT, "lean", "Prelude.lean"), encoding="utf-8").read()
# For the first worlds, on Lean's own ℕ: the laws from school as cards.
LAWS = open(os.path.join(ROOT, "lean", "Laws.lean"), encoding="utf-8").read()
# For Mathlib worlds: their definitions (imports come from the REPL).
ANALYSIS = open(os.path.join(ROOT, "lean", "Analysis.lean"), encoding="utf-8").read()
# How every game shows ∃: with its variables' types (∃ a : A, …). It needs
# Lean's own library, so our plain worlds import it.
QUANTIFIERS = gameimport.QUANTIFIERS
# The board's view of the goals (lean/GameGoals.lean): text with a table of its
# pieces — types, and conv paths for swapping exactly one. Mathlib worlds only;
# added when Lean runs, not to the setup the known routes are stamped with.
GOALS = open(os.path.join(ROOT, "lean", "GameGoals.lean"), encoding="utf-8").read()
GOALS_IMPORT = "Mathlib.Tactic.Widget.Conv"
# (for our own levels, on plain Lean: the same table, without Mathlib's conv
# paths — the part between GameGoals.lean's CONV markers becomes a stub)
GOALS_CORE = re.sub(r"-- CONV BEGIN\n.*?-- CONV END\n",
                    "private def pathTo (_ : Expr) (_ : SubExpr.Pos) : MetaM (Option (List String × Nat)) :=\n  pure none\n",
                    GOALS, flags=re.S)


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
    if card == "focus":
        # Not a card: clicking a waiting goal brings it to the front. Goals
        # rotate, so goal k (1-based) becomes first after k - 1 steps.
        k = move.get("goal")
        if not isinstance(k, int) or not 2 <= k <= 20:
            raise BadMove(f"bad goal to focus: {k!r}")
        return f"rotate_left {k - 1}"
    if level.get("imported"):
        return imported_tactic(level, move)
    if card == "lean":
        return typed_tactic(move.get("tactic"))
    if card not in level["cards"]:
        raise BadMove(f"card not in this level: {card!r}")
    arrow = "← " if move.get("reverse") else ""
    if card == "rfl":
        # Strict, like the Natural Number Game's: both sides must already match
        # as written. Plain `rfl` would compute, e.g. close a + 0 = a.
        # (A strict level's won't even work out 2 + 2 = 4: lean/Laws.lean.)
        return "same_sides" if level.get("strict") else "with_reducible rfl"
    if card == "symm":
        return "symm"
    if card == "exact":
        # Strict like rfl: the fact must match the goal as written.
        return f"with_reducible exact {hyp_name(move)}"
    if card == "rw":
        # `rewrite` rather than `rw`: core `rw` tries rfl afterwards and would
        # close goals by itself, making the rfl card pointless.
        # (at h2: in that fact instead of the goal)
        at = f" at {hyp_name(move, 'at')}" if move.get("at") else ""
        return f"rewrite [{arrow}{hyp_name(move)}]{at}"
    if card == "intro":
        # Names come from the goal (∀ ε > 0 → ε hε); each must be a plain name.
        names = move.get("names")
        if not isinstance(names, list) or not 1 <= len(names) <= 3:
            raise BadMove(f"bad intro: {names!r}")
        return "intro " + " ".join(hyp_name({"n": n}, "n") for n in names)
    script = script_info(card, level)
    if script:
        # A card whose moves the level itself wrote: the client only picks one.
        i = move.get("option", 0)
        if not isinstance(i, int) or not 0 <= i < len(script["options"]):
            raise BadMove(f"bad option for {card}: {i!r}")
        return script["options"][i]["tactic"]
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


# Typed in the Lean view: any one line of tactic — but nothing that skips
# the proof (sorry, admit, stop) and none of Lean's ways to run code on this
# machine (run_tac, native_decide, IO, unsafe, eval%, …) or to start a
# command of its own (one line, no #). Not a sandbox, but Lean's escape
# hatches are words, and those words are refused.
TYPED_BANNED = re.compile(
    r"\b(sorry|admit|stop|run_tac|run_cmd|run_elab|run_meta|native_decide|native|unsafe\w*|set_option|open|"
    r"IO|EIO|BaseIO|ST|eval|by_elab|elab\w*|macro\w*|syntax|Lean|System|implemented_by|extern|import|"
    r"dbg_trace|dbgTrace\w*|ofReduceBool|reduceBool|Kernel|Meta|Elab|Tactic)\b"
    r"|\w%|[#\"«»\\]")


def typed_tactic(t):
    if not isinstance(t, str) or not t.strip() or len(t) > 300 or any(c < " " for c in t):
        raise BadMove("one line of Lean, please")
    m = TYPED_BANNED.search(t)
    if m:
        raise BadMove(f"{m.group(0).strip()!r} isn't allowed here")
    return t.strip()


# Imported games: a move is a tactic the level has unlocked plus its
# arguments, as the player built or typed them. The arguments must be a plain
# expression: one line, no `by` (which would run arbitrary tactics), no Lean
# commands, no comments or strings.
# What a typed move may contain: one line of terms — no strings, commands,
# antiquotations or escapes. `by` and `;` are allowed (have h : x = 2 := by
# linarith), but each tactic they start must be one the level has unlocked.
SAFE_ARGS = re.compile(r"^[^\n\r#`$\\\"]{0,400}$")
FORBIDDEN = re.compile(r"(?<![\w.])(do|macro|elab|syntax|set_option|run_tac|native_decide|sorry|admit|unsafe|"
                       r"import|open|IO|termination_by|decreasing_by|where|calc|decide\s*:=\s*true)(?![\w'])")
_TACTIC_AFTER = re.compile(r"(?:(?<![\w.'])by|;|<;>|·)\s*([^\s()\[\]⟨⟩{},;]+)")


# Our own cards in imported games, and the Lean each plays.
OUR_CARDS = {"cancel": "simp only"}  # x + 1 = y + 1 → x = y (add_left_inj …)
# One step of a conv path: an argument number (@n for an implicit one), or the
# name a binder's variable takes inside it.
CONV_STEP = re.compile(r"^(?:@?\d{1,3}|[^\W\d][\w'₀-₉]*|_)$")


# Tactics that run another tactic (repeat constructor, try rfl, …).
COMBINATORS = {"repeat", "repeat'", "try", "all_goals", "any_goals", "iterate", "focus", "first", "next", "case", "case'", "on_goal"}


def imported_tactic(level, move):
    card, args = move.get("card"), move.get("args", "")
    if card not in level["cards"]:
        raise BadMove(f"tactic not unlocked here: {card!r}")
    if not isinstance(args, str) or not SAFE_ARGS.match(args) or FORBIDDEN.search(args):
        raise BadMove(f"not allowed as arguments: {args!r}")
    for t in _TACTIC_AFTER.findall(args):
        if t not in level["cards"]:
            raise BadMove(f"{t} isn't unlocked here")
    depth = 0
    for ch in args:
        depth += (ch in "([⟨{") - (ch in ")]⟩}")
        if depth < 0:
            raise BadMove("unbalanced brackets")
    if depth:
        raise BadMove("unbalanced brackets")
    # A combinator needs its tactic: played bare, `repeat` would take the next
    # line — the game_goals the board adds after every move — and run it
    # forever, until Lean has eaten the machine's memory.
    if card in COMBINATORS and (not args.strip() or args.strip().startswith("at ")):
        raise BadMove(f"{card} needs a tactic to play")
    if card in OUR_CARDS:
        return f"{OUR_CARDS[card]} {args}".strip()
    # A swap of exactly one piece inside a ∃ or ∀: conv goes to it (the path
    # Lean gave, see lean/GameGoals.lean), and rw changes just that.
    conv = move.get("conv")
    if conv is not None and card in ("rw", "rewrite"):
        if (not isinstance(conv, list) or len(conv) > 40
                or not all(isinstance(x, str) and CONV_STEP.match(x) for x in conv)):
            raise BadMove(f"not a conv path: {conv!r}")
        funs = move.get("funs", 0)
        if not isinstance(funs, int) or not 0 <= funs <= 8:
            raise BadMove(f"not a conv path: funs {funs!r}")
        rule, _, where = args.partition(" at ")
        steps = ([f"enter [{', '.join(conv)}]"] if conv else []) + ["fun"] * funs + [f"rw {rule.strip()}"]
        return f"conv{f' at {where.strip()}' if where else ''} => {'; '.join(steps)}"
    # A swap inside a ∃ or ∀ — of something that mentions its variable, as
    # 2 * k in ∃ k, x = 2 * k — is beyond rw: simp only does the same there.
    if move.get("deep") and card in ("rw", "rewrite"):
        return f"simp only {args}".strip()
    if move.get("deep") and card == "rwa":
        return f"simp only {args}; assumption".strip()
    return f"{card} {args}".strip()


def library(level):
    """Lean source of every theorem proved before `level` (in worlds built on
    the same foundations), using each level's reference solution as the proof."""
    out = []
    for lvl in LEVELS.values():
        if (not lvl.get("imported") and lvl["theorem"] and lvl["position"] < level["position"]
                and levels.base(lvl) == levels.base(level)):
            body = "\n".join(f"  {move_to_tactic(lvl, m)}" for m in lvl["solution"])
            out.append(f"theorem {lvl['theorem']} {lvl['binders']} : {lvl['statement']} := by\n{body}\n")
    return "\n".join(out)


def level_header(level):
    if level.get("imported"):
        return gameimport.level_header(GAMES[level["game"]]["_game"], level["_level"])
    if level.get("mathlib"):
        return f"{QUANTIFIERS}\n{ANALYSIS}\n{library(level)}"
    if levels.base(level) == "nat":
        return f"import Lean\n{QUANTIFIERS}\n{LAWS}\n{library(level)}"
    return f"import Lean\n{QUANTIFIERS}\n{PRELUDE}\n{library(level)}"


def level_body(level, tactics):
    if level.get("imported"):
        return gameimport.level_body(level["_level"], tactics)
    # (A level's opening runs first, unseen: e.g. splitting A ∧ B into two goals.)
    tactics = ([level["opening"]] if level.get("opening") else []) + list(tactics)
    body = "\n".join(f"  {t}" for t in tactics) or "  skip"
    return f"theorem level {level['binders']} : {level['statement']} := by\n{body}\n"


def lean_source(level, tactics):
    return f"{level_header(level)}\n{level_body(level, tactics)}"


def run_lean(level, tactics):
    """Lean's messages for this level after these tactics: [{severity, data}].
    Mathlib worlds go to the long-running REPL; the rest run a fresh `lean`."""
    if level.get("imported"):
        g = GAMES[level["game"]]["_game"]
        setup = gameimport.level_setup(g, level["_level"])
        setup = {"imports": setup["imports"] + [GOALS_IMPORT], "stages": [setup["stages"][0] + [GOALS], *setup["stages"][1:]]}
        return REPL.run_setup(setup, level_body(level, tactics) + "  game_goals\n")
    if level.get("mathlib"):
        return REPL.run(f"{GOALS}\n{level_header(level)}", level_body(level, tactics) + "  game_goals\n")
    # (game_goals too, on plain Lean: after the imports, which come first)
    head, _, rest = level_header(level).partition("\n")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(f"{head}\n{GOALS_CORE}\n{rest}\n{level_body(level, tactics)}  game_goals\n")
        path = f.name
    try:
        proc = subprocess.run(sandboxed(["lean", "--json", path]), capture_output=True, text=True, timeout=60)
    finally:
        os.unlink(path)
    messages = [json.loads(l) for l in proc.stdout.splitlines() if l.startswith("{")]
    if proc.returncode != 0 and not errors(messages):
        messages.append({"severity": "error", "data": proc.stderr or proc.stdout or "Lean failed"})
    return messages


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


# Starting positions (no moves yet) never change for a given level, so they
# are remembered on disk: opening a level doesn't need Lean — in particular
# it doesn't wake the Mathlib process. Keyed by the exact Lean source, so
# editing a level invalidates its entry.
START_CACHE_PATH = os.path.join(ROOT, ".cache", "starts.json")
_start_lock = threading.Lock()
START_CACHE = gameimport.read_json(START_CACHE_PATH)


# ---------- known routes (routes/<level>.json, in git) ----------
# Every level's correct route, and the moves one step off it, checked ahead of
# time by tools/build_routes.py. They answer instantly, with Lean asleep — or
# not installed at all. Each file names the exact Lean it was made from (the
# level's source, and the Lean/Mathlib versions); if that has changed, the
# file is ignored until rebuilt.
ROUTES_DIR = os.path.join(ROOT, "routes")
_TOOLCHAIN = "".join(open(os.path.join(ROOT, "mathlib", f), encoding="utf-8").read()
                     for f in ("lean-toolchain", "lake-manifest.json"))
_routes = {}


def routes_version(level):
    return hashlib.sha256((_TOOLCHAIN + lean_source(level, [])).encode()).hexdigest()[:16]


def known_routes(level):
    """The level's known positions. Stored compactly: a table of facts
    ([type, *names]), one of goals ([case, target, [fact, …], table?]), and a tree
    with a node per move, {"r": result, "n": {tactic: node}}, where a result
    is 0 (the move fails) or the list of goals left ([] = solved)."""
    lid = level["id"]
    if lid not in _routes:
        try:
            with open(os.path.join(ROUTES_DIR, f"{lid}.json"), encoding="utf-8") as f:
                data = json.load(f)
            _routes[lid] = data if data.get("version") == routes_version(level) else {}
        except (OSError, ValueError, KeyError):
            _routes[lid] = {}
    return _routes[lid]


def broken(level):
    """Why an imported level can't be played here, if it can't: its own
    solution didn't check on our Lean (see tools/build_routes.py)."""
    return known_routes(level).get("broken")


def known_result(level, tactics):
    data = known_routes(level)
    node = data.get("tree", {})
    for t in tactics:
        node = node.get("n", {}).get(t)
        if node is None:
            return None
    r = node.get("r")
    if r is None:
        return None
    if r == 0:
        return {"ok": False, "error": "That doesn't work here."}
    facts, goals = data["facts"], data["goals"]
    out = [{"case": goals[g][0], "target": goals[g][1],
            "hyps": [{"type": facts[h][0], "names": facts[h][1:]} for h in goals[g][2]],
            **({"table": stored_table(data, goals[g])} if len(goals[g]) > 3 else {})} for g in r]
    return {"ok": True, "solved": not out, "goals": out}


def stored_table(data, goal):
    """A goal's table of pieces, as Lean gave it (see attach_tables), from a
    routes file's compact form (see tools/build_routes.py: pack)."""
    types = data.get("types", [])

    def unpack(text, k):
        rows = data["pieces"][k]
        return {"text": text, "pieces": [{"s": r[0], "e": r[1], **({"path": r[2].split(",") if r[2] else []} if r[2] is not None else {}),
                                          **({"type": types[r[3]]} if r[3] is not None else {}),
                                          **({"funs": r[4]} if len(r) > 4 else {})} for r in rows]}
    hyps = {}
    for f in goal[2]:
        k = data.get("fact_pieces", {}).get(str(f))
        if k is not None:
            for n in data["facts"][f][1:]:
                hyps[n] = unpack(data["facts"][f][0], k)
    return {"target": unpack(goal[1], goal[3]), "hyps": hyps}


# ---------- is Lean here? ----------
# Without Lean (or without Mathlib, for the worlds that need it) the game
# still plays: the known routes answer, and anything else says it can't be
# checked. LEANCARDS_OFFLINE=1 pretends nothing is installed.
_OFFLINE = os.environ.get("LEANCARDS_OFFLINE") == "1"
_MATHLIB_BUILT = all(os.path.isfile(os.path.join(ROOT, "mathlib", ".lake", "packages", *p)) for p in (
    ("mathlib", ".lake", "build", "lib", "lean", "Mathlib.olean"), ("repl", ".lake", "build", "bin", "repl")))
OFFLINE_ERROR = ("Lean isn't installed here, so only moves the game already knows can be checked. "
                 "This one isn't one of them.")


def lean_available(level):
    if _OFFLINE or not shutil.which("lean" if not level.get("mathlib") else "lake"):
        return False
    return _MATHLIB_BUILT or not level.get("mathlib")


def check(level_id, moves):
    level = LEVELS[level_id]
    tactics = [move_to_tactic(level, m) for m in moves]
    key = hashlib.sha256(lean_source(level, []).encode()).hexdigest() if not moves else None
    known = known_result(level, tactics)
    if known:
        result = {**known, "tactics": tactics}
    elif key and key in START_CACHE:
        result = START_CACHE[key]
    elif not lean_available(level):
        result = {"ok": False, "offline": True, "error": OFFLINE_ERROR, "tactics": tactics}
    else:
        result = _check(level, tactics)
        if key and result["ok"]:
            with _start_lock:
                START_CACHE[key] = result
                os.makedirs(os.path.dirname(START_CACHE_PATH), exist_ok=True)
                with open(START_CACHE_PATH, "w", encoding="utf-8") as f:
                    json.dump(START_CACHE, f, ensure_ascii=False)
    # Whether Lean is ready to answer quickly: the client only checks moves
    # ahead of time when it is, so merely opening a level never wakes Mathlib.
    return {**result, "warm": REPL.running if level.get("mathlib") else True}


def warm(level_id):
    """Start Lean on this level in the background, so it's awake by the
    first play off the known routes."""
    level = LEVELS[level_id]
    if level.get("mathlib") and lean_available(level) and not REPL.running:
        threading.Thread(target=lambda: run_lean(level, []),
                         daemon=True).start()


def attach_tables(goals, messages):
    """Each goal's table from game_goals (see lean/GameGoals.lean), where its
    text is the goal's own: goal["table"] = {"target": {text, pieces}, "hyps":
    {name: {text, pieces}}}. (Text that differs — a goal printed otherwise —
    gets none: the board then works from the text alone.)"""
    for m in messages:
        data = m.get("data", "")
        # ("info" from the REPL, "information" from plain lean --json)
        if m.get("severity") not in ("info", "information") or not data.startswith("GAME_GOALS "):
            continue
        try:
            tables = json.loads(data[len("GAME_GOALS "):])
        except ValueError:
            return
        if len(tables) != len(goals):
            return
        for g, t in zip(goals, tables):
            if t["target"]["text"] != g["target"]:
                continue
            types = {h["type"] for h in g["hyps"]}
            g["table"] = {"target": t["target"],
                          "hyps": {h["name"]: h["type"] for h in t["hyps"] if h["type"]["text"] in types}}
        return


def _check(level, tactics):
    messages = run_lean(level, tactics)
    errs = errors(messages)
    unsolved = [m for m in errs if m["data"].startswith("unsolved goals")]
    other = [m for m in errs if m not in unsolved]
    if other:
        # The last move failed; report Lean's own message.
        return {"ok": False, "error": other[0]["data"], "tactics": tactics}
    goals = parse_goals(unsolved[0]["data"].partition("\n")[2]) if unsolved else []
    attach_tables(goals, messages)
    return {"ok": True, "solved": not goals, "goals": goals, "tactics": tactics}


# The order games are shown in: ours, then as adam.math.hhu.de lists them.
GAME_ORDER = ["leancards", "robo", "nng4", "realanalysisgame", "stg4", "lean4game-logic", "reintroductiontoproofs",
              "knightsandknaves-lean4game", "linearalgebragame", "numbertheorygame", "ProgramVerificationGame",
              "geometry", "LEAN-Server-Vector-Calculus-Game"]


class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *a, **kw):
        super().__init__(*a, directory=os.path.join(ROOT, "static"), **kw)

    def end_headers(self):
        # (nothing kept, so an edit shows on reload — except what says otherwise)
        if not getattr(self, "_cacheable", False):
            self.send_header("Cache-Control", "no-store")
        super().end_headers()

    def _send(self, data, ctype, status=200):
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def _json(self, obj, status=200):
        self._send(json.dumps(obj, ensure_ascii=False).encode(), "application/json; charset=utf-8", status)

    def do_GET(self):
        url = urlsplit(self.path)
        path, query = unquote(url.path), parse_qs(url.query)
        if path == "/api/games":
            # (with each game's level ids, so the page can show your progress)
            # (in the order the lean4game website lists them, ours first;
            # any others after)
            order = {gid: k for k, gid in enumerate(GAME_ORDER)}
            games = sorted(GAMES.values(), key=lambda g: (order.get(g["id"], len(order)), g["title"]))
            return self._json([{**{k: v for k, v in g.items() if not k.startswith("_")},
                                "levels": [lid for lid, l in LEVELS.items() if l.get("game", "leancards") == g["id"] and not l.get("bonus")],
                                "worlds": len(g["_game"]["worlds"]) if "_game" in g else len(world_map())}
                               for g in games])
        if path == "/api/levels":
            gid = query.get("game", ["leancards"])[0]
            if gid not in GAMES:
                return self._json({"error": "no such game"}, 404)
            gm = game_map(gid)
            for w in gm["worlds"]:
                for l in w["levels"]:
                    l["broken"] = broken(LEVELS[l["id"]])
            return self._json(gm)
        if path.startswith("/game-assets/"):
            return self._game_asset(path, query)
        if path.startswith("/api/level/"):
            lid = path.rsplit("/", 1)[1]
            if lid not in LEVELS:
                return self._json({"error": "no such level"}, 404)
            level = LEVELS[lid]
            # The client gets everything but the solution, plus what each
            # rule/theorem card says.
            lemmas, scripts = card_infos(level)
            # (its world's levels, in order: the dots along the top)
            # (a bonus level right after the level it branches off: see levels.py)
            world = sorted(({"id": k, "title": l["title"], "n": l.get("number", 0), "pos": l.get("position", 0),
                             **({"bonus": True} if l.get("bonus") else {})} for k, l in LEVELS.items()
                            if l.get("game", "leancards") == level.get("game", "leancards")
                            and l.get("world_id", l.get("world")) == level.get("world_id", level.get("world"))),
                           key=lambda x: (x["n"], x["pos"]))
            return self._json({"id": lid, **public_level(level), "lemmas": lemmas, "scripts": scripts,
                               "lean": lean_available(level), "broken": broken(level), "world_levels": world})
        return super().do_GET()

    def _game_asset(self, path, query=None):
        """A file from an imported game's images/ folder, and nothing else.
        With ?w=N (a cover on the front page), a copy no wider than that."""
        parts = path.split("/")[2:]  # game id, then path in the game
        gid, rel = parts[0], "/".join(parts[1:])
        if gid not in GAMES or gid == "leancards" or not rel.startswith("images/"):
            return self._json({"error": "not found"}, 404)
        base = os.path.realpath(os.path.join(gameimport.GAMES_DIR, gid, "images"))
        path = os.path.realpath(os.path.join(gameimport.GAMES_DIR, gid, rel))
        if not path.startswith(base + os.sep) or not os.path.isfile(path):
            return self._json({"error": "not found"}, 404)
        width = (query or {}).get("w", [""])[0]
        small = shrunk(path, int(width)) if width.isdigit() and 0 < int(width) <= 4000 else None
        if small:
            path = small
        with open(path, "rb") as f:
            data = f.read()
        self.send_response(200)
        self.send_header("Content-Type", self.guess_type(path))
        self.send_header("Content-Length", str(len(data)))
        # (a game's pictures don't change while it's imported)
        self.send_header("Cache-Control", "public, max-age=86400")
        self._cacheable = True
        self.end_headers()
        self._cacheable = False
        self.wfile.write(data)

    def do_POST(self):
        if self.path not in ("/api/check", "/api/warm"):
            return self._json({"error": "not found"}, 404)
        try:
            req = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))))
            if not isinstance(req, dict) or req.get("level") not in LEVELS:
                return self._json({"error": "no such level"}, 404)
            level = LEVELS[req["level"]]
            if self.path == "/api/warm":
                warm(req["level"])
                return self._json({"ok": True})
            # A look-ahead check is answered from the known routes, but never
            # wakes a sleeping Mathlib process itself.
            # (Nor does it queue behind Lean while it's busy: a real move
            # must never wait for a guess.)
            if req.get("prefetch") and level.get("mathlib") and (not REPL.running or REPL.lock.locked()):
                tactics = [move_to_tactic(level, m) for m in req.get("moves", [])]
                if known_result(level, tactics) is None:
                    return self._json({"skipped": True, "warm": False})
            return self._json(check(req["level"], req.get("moves", [])))
        except BadMove as e:
            return self._json({"ok": False, "error": str(e)}, 400)
        except Exception as e:  # (Lean crashed, timed out, …: say so, don't hang up)
            return self._json({"ok": False, "error": f"Lean failed: {type(e).__name__}: {e}"}, 500)


if __name__ == "__main__":
    import signal
    import sys
    # Exit normally on Ctrl-C / kill, so the Mathlib process is shut down too.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))
    print(f"Lean Cards on http://localhost:{PORT}")
    # The front page's covers made small now, not when someone's waiting.
    # (The size map.js asks for.)
    def warm_covers():
        for gid, g in GAMES.items():
            if gid != "leancards" and g.get("cover"):
                shrunk(os.path.join(gameimport.GAMES_DIR, gid, g["cover"]), 720)
    threading.Thread(target=warm_covers, daemon=True).start()
    # Threaded: the client prefetches several checks at once.
    ThreadingHTTPServer(("127.0.0.1", PORT), Handler).serve_forever()
