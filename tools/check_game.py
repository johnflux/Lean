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
        proof = l["proof"]
        body = f"theorem level {l['binders']} : {l['statement']} := by\n{proof}\n"
        msgs = REPL.run(gi.level_header(game, l), body)
        errs = [m for m in msgs if m.get("severity") == "error"]
        tag = f"{w['id']} {l['number']}: {l['title']}"
        if errs:
            bad += 1
            print("FAIL", tag, "\n     ", errs[0]["data"][:300].replace("\n", "\n      "))
        else:
            print("ok  ", tag)
print(f"\n{bad} failing")
sys.exit(1 if bad else 0)
