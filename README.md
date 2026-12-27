# Lean Cards

A card game for proving theorems, where every move is checked by the real Lean 4 compiler.

![Playing the mul_add card on (a + b)·(a + b): the board shows where it applies and what the goal becomes](docs/screenshots/play.png)

You build arithmetic from nothing: numbers are just `0` and `succ`, addition and
multiplication are defined by rule cards, and every theorem you prove becomes a
card for later levels. See [docs/curriculum.md](docs/curriculum.md) for the plan.

## Screenshots

| | |
|---|---|
| ![The map: ten worlds joined by dotted paths, from Laws World to Limits World](docs/screenshots/map.png) | ![The level "The square": its story and picture, the goal to prove, and a hand of cards](docs/screenshots/level.png) |
| **The map.** Ten worlds, from the laws of numbers to limits. | **A level.** The story, the goal to prove, and your hand. |
| ![A quiz question, "Do you know what 1 + 1 equals?", with four answers](docs/screenshots/quiz.png) | ![The "Proved it!" screen: three stars, a new card, and the finished Lean proof](docs/screenshots/proved.png) |
| **A quiz.** Some levels open with a quick question. | **Proved it!** The Lean proof you built, and the theorem as a new card. |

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
`tools/get_games.sh` fetches all the games listed in lean4game's README.

The Lean project in `mathlib/` also includes [CSlib](https://github.com/leanprover/cslib), at the
release matching Mathlib's, for the Program Verification game. Only the modules a game imports need
building: `cd mathlib && lake build Cslib.Computability.Automata.DA.Basic …` (seconds, ~25 MB).

## Known routes, and playing without Lean

`routes/` holds every level's correct route and every move the game offers one step off
it, already checked by Lean (`python3 tools/build_routes.py`; `--depth 2` goes two steps off).
The server answers those instantly — even with Mathlib asleep, or with Lean not installed at
all, in which case the game still plays its known routes and says other moves can't be checked.
Each file records the exact Lean it came from, so after editing a level (or updating Mathlib)
rebuild it; `test_levels.py` says which are out of date. `LEANCARDS_OFFLINE=1` pretends Lean
isn't installed.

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
- `static/display.js` — the board's maths drawn from Lean's text (superscripts, ↦, vectors, lim, Σ, ∫, hover line-up), keeping every one of Lean's characters on the page.
- `test_levels.py` — every level's solution proves it in Lean (this also checks the whole theorem library).
- `tools/check_choices.py` — replays each solution and checks the game actually offers every move it needs.
- `tools/check_display.py` — draws every stored goal as the board does (in headless Chrome) and checks it still lines up with Lean's text; lists any failures by cause.

Controls: A/Enter play, ←/→ choose card, ↑/↓ choose option, B/Backspace undo.
