#!/usr/bin/env python3
"""What the theorems a game unlocks from Mathlib (NewTheorem or_false…) say,
asked of Lean in the game's own setup (so its notation shows), saved to
theorem_statements.json: {game: {name: "(p : Prop) : (p or False) = p"}}.
The cards use them: a theorem stating an equation can Swap, and shows how.
Usage: python3 tools/theorem_statements.py [game-id ...]"""
import json
import re
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import gameimport as gi  # noqa: E402
from mathrepl import REPL  # noqa: E402

OUT = os.path.join(os.path.dirname(__file__), "..", "theorem_statements.json")
try:
    with open(OUT, encoding="utf-8") as f:
        known = json.load(f)
except (OSError, ValueError):
    known = {}

for gid in sys.argv[1:] or gi.available_games():
    game = gi.load_game(gid)
    levels = gi.flat_levels(game)
    proved = {l["theorem"] for l in levels if l["theorem"]}
    names = sorted({t for l in levels for t in l["NewTheorem"]} - proved)
    if not names:
        continue
    setup = gi.level_setup(game, levels[-1])
    found = {}
    for name in names:
        msgs = REPL.run_setup(setup, f"#check {name}")
        info = [m["data"] for m in msgs if m.get("severity") == "info"]
        # "or_false (p : Prop) : (p or False) = p" → after the name
        if info and info[0].startswith(name):
            # (without a universe list: `.{u_1} {α : Type u_1} …`)
            found[name] = re.sub(r"^\.\{[^}]*\}\s*", "", " ".join(info[0][len(name):].split()))
    known[gid] = found
    print(f"{gid}: {len(found)} of {len(names)}")
    with open(OUT, "w", encoding="utf-8") as f:
        json.dump(known, f, ensure_ascii=False, indent=1, sort_keys=True)
