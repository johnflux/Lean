#!/usr/bin/env python3
"""What the definitions a game unlocks (NewDefinition squareCirculation…)
take and give, asked of Lean in the game's own setup (so its notation
shows), saved to definition_signatures.json:
  {game: {name: "(F : Field) : ℝ"}}
— and what each unfolds to, its defining equation (Lean's name.eq_1), to
definition_unfolds.json:
  {game: {name: "patch u v = ![u, v, 0]"}}
The board's left column shows both when a definition's name is hovered.
Usage: python3 tools/definition_signatures.py [game-id ...]"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import gameimport as gi  # noqa: E402
from mathrepl import REPL  # noqa: E402

OUT = os.path.join(os.path.dirname(__file__), "..", "definition_signatures.json")
OUT_EQ = os.path.join(os.path.dirname(__file__), "..", "definition_unfolds.json")


def load(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


known, known_eq = load(OUT), load(OUT_EQ)


def after_binders(s):
    """What follows a declaration's arguments: (F : Field) {α} [inst] : stmt → stmt."""
    s = s.strip()
    while s and s[0] in "({[⦃":
        close = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}[s[0]]
        depth = 0
        for i, c in enumerate(s):
            if c == s[0]:
                depth += 1
            elif c == close:
                depth -= 1
                if depth == 0:
                    break
        s = s[i + 1:].strip()
    return s[1:].strip() if s.startswith(":") else None

for gid in sys.argv[1:] or gi.available_games():
    game = gi.load_game(gid)
    levels = gi.flat_levels(game)
    names = sorted({d for l in levels for d in l.get("NewDefinition", [])})
    if not names:
        continue
    setup = gi.level_setup(game, levels[-1])
    found, eqs = {}, {}
    for name in names:
        # (its defining equation: none for a structure — Continuous)
        msgs = REPL.run_setup(setup, f"#check {name}.eq_1")
        info = [m["data"] for m in msgs if m.get("severity") == "info"]
        if info and info[0].startswith(name):
            eq = after_binders(" ".join(info[0][len(name) + 5:].split()))
            if eq:
                eqs[name] = eq
        # (#check with no @: its arguments named, as written — (F : Field) : ℝ)
        msgs = REPL.run_setup(setup, f"#check {name}")
        info = [m["data"] for m in msgs if m.get("severity") == "info"]
        if info and info[0].startswith(name):
            found[name] = re.sub(r"^\.\{[^}]*\}\s*", "", " ".join(info[0][len(name):].split()))
    known[gid], known_eq[gid] = found, eqs
    print(f"{gid}: {len(found)} signatures, {len(eqs)} unfoldings, of {len(names)}")
    for path, data in ((OUT, known), (OUT_EQ, known_eq)):
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=1, sort_keys=True)
