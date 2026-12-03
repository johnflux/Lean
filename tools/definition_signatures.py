#!/usr/bin/env python3
"""What the definitions a game unlocks (NewDefinition squareCirculation…)
take and give, asked of Lean in the game's own setup (so its notation
shows), saved to definition_signatures.json:
  {game: {name: "(F : Field) : ℝ"}}
The board's left column shows it when a definition's name is hovered.
Usage: python3 tools/definition_signatures.py [game-id ...]"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import gameimport as gi  # noqa: E402
from mathrepl import REPL  # noqa: E402

OUT = os.path.join(os.path.dirname(__file__), "..", "definition_signatures.json")
try:
    with open(OUT, encoding="utf-8") as f:
        known = json.load(f)
except (OSError, ValueError):
    known = {}

for gid in sys.argv[1:] or gi.available_games():
    game = gi.load_game(gid)
    levels = gi.flat_levels(game)
    names = sorted({d for l in levels for d in l.get("NewDefinition", [])})
    if not names:
        continue
    setup = gi.level_setup(game, levels[-1])
    found = {}
    for name in names:
        # (#check with no @: its arguments named, as written — (F : Field) : ℝ)
        msgs = REPL.run_setup(setup, f"#check {name}")
        info = [m["data"] for m in msgs if m.get("severity") == "info"]
        if info and info[0].startswith(name):
            found[name] = re.sub(r"^\.\{[^}]*\}\s*", "", " ".join(info[0][len(name):].split()))
    known[gid] = found
    print(f"{gid}: {len(found)} of {len(names)}")
    with open(OUT, "w", encoding="utf-8") as f:
        json.dump(known, f, ensure_ascii=False, indent=1, sort_keys=True)
