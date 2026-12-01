# Lean Cards

A card game for proving theorems, where every move is checked by the real Lean 4 compiler.

## Run

Needs Lean 4 (`brew install elan-init && elan default stable`) and Python 3.

    python3 server.py

Then open http://localhost:8765 (`?level=<id>` picks a level).

## Layout

- `server.py` — serves the game; turns card plays into whitelisted tactics, runs `lean --json`, parses the remaining goals.
- `levels.py` — level definitions (theorem, steps, hint, hand of cards).
- `static/` — the card UI.

Controls: A/Enter play, ←/→ scroll hand, ↑/↓ choose option, B/Backspace undo.
