# A fresh start for Lean Cards (December 2026)

## What wasn't working

Playing the built-in game from the start:

- **No instructions on the board.** The level header's explanation lines were
  hidden, and our own levels had no story, so the left column was empty. A new
  player saw a title ("Use what you know") and some cards, and nothing saying
  what a goal is or what winning looks like.
- **No decisions early on.** Rules World 1–5 each deal one or two cards, and
  the pile at the right takes away every card that can't move, so each level is
  "click the only card". There's nothing to work out.
- **A steep first step.** Level 6 jumps to `succ 0`, and by level 8 the player
  chains Peano rules they've only just met. Numbers built from `succ` are
  abstract: a smart non-mathematician has no feel for them yet.
- **Long mechanical chains later on.** Multiplication levels run to 12 moves,
  mostly unfolding definitions. The "aha" is buried under bookkeeping.

## The new arc

The game now starts with maths a high-school student already trusts, and then
asks *why* it's true:

1. **Swap World** (new, ordinary whole numbers): substitution. "If x = 3,
   what's x + x?" Cards: `rfl`, `rw`, `exact`. Every level has one idea:
   substituting, the order of substitutions, replacing a whole chunk, using a
   fact backwards, making the goal *become* a fact. `rfl` works out plain
   arithmetic (3 + 3 = 6), never algebra.
2. **Laws World** (new, ordinary whole numbers): the laws from school as
   cards (`add_comm`, `add_assoc`, `mul_comm`, `mul_add`, `two_mul`, …).
   Levels are rearranging puzzles: flip a whole chunk, move brackets, expand,
   factor (a law used backwards), ending with
   (a + b)(a + b) = a·a + 2ab + b·b.
3. **Foundations**: the old Rules World 6–8 and Addition World. "You've used
   these laws all along. Where do they come from?" Numbers from 0 and succ,
   induction, and proving `add_comm` yourself.
4. Multiplication World and Limits World, as before.

## Design rules for each level

- One new idea per level, named in its story, and one "aha".
- Short: 2–5 moves in the first worlds, a longer boss at the end of each.
- Where possible, the first move is a real choice (a decoy that doesn't help,
  two directions), not the only card that can move.
- A story in the left column (stories/leancards.json): what to do, in plain
  words, with a folded hint.

## Verifying

- `python3 test_levels.py`: every solution proves its level in Lean, and
  `rfl` alone doesn't.
- `python3 tools/check_choices.py`: the game offers every move of every
  solution.
- `python3 tools/build_routes.py <ids>`: known routes, so moves answer
  instantly.
- Playing each level in the browser.
