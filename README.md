# Lean Cards

A card game for proving theorems, where every move is checked by the real Lean 4 compiler.

You build arithmetic from nothing: numbers are just `0` and `succ`, addition and
multiplication are defined by rule cards, and every theorem you prove becomes a
card for later levels. See [docs/curriculum.md](docs/curriculum.md) for the plan.

## Run

Needs Lean 4 (`brew install elan-init && elan default stable`), Python 3 and Node.
The Limits world also needs Mathlib (about 7 GB, downloaded pre-built):

    cd mathlib && lake update && lake exe cache get && lake build repl && cd ..

Then:

    python3 server.py

Then open http://localhost:8765 for the map of worlds and levels (progress is kept in your browser).
The game itself is `play.html?level=<id>`.

## Imported games

Games written for [lean4game](https://github.com/leanprover-community/lean4game) can be played
too. Clone one into `games/` (git-ignored) and restart the server; it shows up on the map:

    git clone https://github.com/k88-b/numbertheorygame games/numbertheorygame

The game's own files are read directly — worlds, levels, introductions, tactic and theorem docs,
images — and each level runs on Mathlib with the game's definitions and every earlier level's
theorem. Its tactics become cards: options are worked out from the board where possible
(`obtain` on a fact, `unfold` a definition somewhere, `rw` with an equation), and cards like
`use`, `have` and `exact` take typed input, checked and run by Lean like any other move.
`python3 tools/check_game.py <game>` runs every level's reference proof.

## Layout

- `lean/Prelude.lean` — the game's own numbers `N` and the rules (definitions).
- `levels.py` — the curriculum: worlds, levels, the cards each deals, and a reference solution for each.
- `server.py` — serves the game; turns card plays into whitelisted tactics, builds each level's Lean file (prelude + every theorem proved so far + this level), runs it, parses the goals.
- `lean/Analysis.lean`, `mathrepl.py`, `mathlib/` — the Limits world runs on Mathlib through one long-running Lean REPL: Mathlib loads once (a few seconds), each move then takes a few hundredths of a second. It shuts down after 5 idle minutes (`MATHLIB_IDLE_SECONDS`) and wakes on the next move.
- `gameimport.py` — reads a lean4game game: its worlds (in dependency order), levels, docs, prelude.
- `static/prose.js` — Markdown + LaTeX for imported games' text (marked and KaTeX from a CDN).
- `static/cards.js` — the cards: tactic cards, and rule/theorem cards built from their statements (they find every place they apply by pattern matching).
- `static/index.html`, `map.js` — the map: worlds, levels, progress, Continue. `progress.js` remembers solved levels.
- `static/play.html`, `game.js` — the card game itself.
- `test_levels.py` — every level's solution proves it in Lean (this also checks the whole theorem library).
- `tools/check_choices.py` — replays each solution and checks the game actually offers every move it needs.

Controls: A/Enter play, ←/→ choose card, ↑/↓ choose option, B/Backspace undo.
