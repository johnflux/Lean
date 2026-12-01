# Lean Cards

A card game for proving theorems, where every move is checked by the real Lean 4 compiler.

## Run

Needs Lean 4 (`brew install elan-init && elan default stable`) and Python 3.

    python3 server.py

Then open http://localhost:8765 (`?level=<id>` picks a level).

## Layout

- `server.py` — serves the game; turns card plays into whitelisted tactics (rfl is a strict `with_reducible rfl`, so `x + 0 = x` doesn't count), runs `lean --json`, parses the remaining goals.
- `levels.py` — level definitions, in play order (theorem, quest or steps, hint, hand of cards).
- `test_levels.py` — checks every level in Lean: its solution works, rfl alone doesn't, and its traps are dead ends. Run `python3 test_levels.py` after changing levels.
- `static/cards.js` — the cards: what each one says and what you can choose when you play it (algebra cards read the goal to find where they apply).
- `static/` — the rest of the card UI.

Controls: A/Enter play, ←/→ scroll hand, ↑/↓ choose option, B/Backspace undo.
