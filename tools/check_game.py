#!/usr/bin/env python3
"""Check an imported game: every level's own reference proof must go through
our pipeline (the game's definitions + earlier theorems + this level, in the
Mathlib REPL). Usage: python3 tools/check_game.py <game-id> [world ...]"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import gameimport as gi  # noqa: E402
from mathrepl import REPL  # noqa: E402

game = gi.load_game(sys.argv[1])
only = set(sys.argv[2:])
bad = 0
for w in game["worlds"]:
    if only and w["id"] not in only:
        continue
    for l in w["levels"]:
        lines = l["proof"].split("\n")
        if l.get("preamble"):  # (run first, at the proof's indentation)
            lines.insert(0, " " * min(len(x) - len(x.lstrip()) for x in gi.strip_comments_and_strings(l["proof"]).split("\n") if x.strip()) + l["preamble"])
        proof = "\n".join("  " + x for x in lines)
        opts = "".join(f"set_option {o} in " for o in l.get("options", []))
        body = f"{opts}example {l['binders']} : {l['statement']} := by\n{proof}\n"
        msgs = REPL.run_setup(gi.level_setup(game, l), body)
        errs = [m for m in msgs if m.get("severity") == "error"]
        tag = f"{w['id']} {l['number']}: {l['title']}"
        if errs:
            bad += 1
            print("FAIL", tag, "\n     ", errs[0]["data"][:300].replace("\n", "\n      "))
        else:
            print("ok  ", tag)
# What of the game's own Lean couldn't be used here.
shown = set()
for key, skipped in REPL.skipped.items():
    for cmd, err in skipped:
        if cmd in shown or cmd.startswith(gi.PRIVATE_MARK) or "has already been declared" in err:
            continue
        shown.add(cmd)
        print("skipped:", cmd.split("\n")[0][:90], "—", err.split("\n")[0][:110])
print(f"\n{bad} failing")
sys.exit(1 if bad else 0)
