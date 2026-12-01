# Curriculum

Every level proves one theorem. Every theorem you prove becomes a card you
can play in later levels. Each level teaches one new idea, stated up front.

The game builds its own natural numbers, `ℕ`, from just `0` and `succ`
("one more than"). Nothing about them is known at the start — not even
`0 + n = n`. Addition and multiplication are defined by **rules** (rule
cards), and everything else has to be proved.

Cards come in three kinds:

- **Tactic cards** — moves of reasoning: `rfl`, `rw`, `exact`, `symm`,
  `induction`, later `intro`, `apply`, `use`, …
- **Rule cards** — the definitions: `add_zero`, `add_succ`, `mul_zero`, …
- **Theorem cards** — things you proved yourself, unlocked as you go.

Cards are reusable within a level: the puzzle is the mathematics, not a
shortage of cards. A level only deals the cards that make sense for it.

## World 1 — Rules (how a proof moves)

| # | Prove | You learn | New card |
|---|---|---|---|
| 1 | `x + y = x + y` | `rfl` closes a goal whose sides are identical | rfl |
| 2 | `y + y = (x + 1) + (x + 1)` given `y = x + 1` | `rw` replaces a thing with what it equals | rw |
| 3 | `x + x = z` given `x = y`, `y + y = z` | `exact` finishes when the goal *is* a fact | exact |
| 4 | `x + 1 = z` given `y = x + 1`, `y = z` | `← h` rewrites right-to-left | — |
| 5 | `x + x = z` given `z = x + x` | `symm` turns a goal round | symm |
| 6 | `succ 0 + x = 1 + x` | numbers are built from 0 and succ; `1` is `succ 0` | rule one_eq_succ_zero |
| 7 | `(a + 0) + (b + 0) = a + b` | addition is defined by rules; adding 0 | rule add_zero |
| 8 | **add_one**: `a + 1 = succ a` | adding a successor; chaining rules | rule add_succ → **add_one** |

## World 2 — Addition (induction)

| # | Prove | You learn | Unlocks |
|---|---|---|---|
| 1 | **zero_add**: `0 + n = n` | induction: prove it for 0, then for one more using `ih` | zero_add |
| 2 | **succ_add**: `succ a + b = succ (a + b)` | which variable to do induction on | succ_add |
| 3 | **add_comm**: `a + b = b + a` | using your own theorems inside induction | add_comm |
| 4 | **add_assoc**: `(a + b) + c = a + (b + c)` | brackets are real; induction on the last one | add_assoc |
| 5 | **add_right_comm**: `(a + b) + c = (a + c) + b` | no induction needed — build on what you proved | add_right_comm |
| 6 | **add_left_comm**: `a + (b + c) = b + (a + c)` | aiming a rewrite at the right spot | add_left_comm |

## World 3 — Multiplication

Rules: `mul_zero : a * 0 = 0`, `mul_succ : a * succ b = a * b + a`.

| # | Prove | You learn | Unlocks |
|---|---|---|---|
| 1 | **mul_one**: `a * 1 = a` | the rules for ×, without induction | mul_one |
| 2 | **zero_mul**: `0 * n = 0` | induction with × | zero_mul |
| 3 | **one_mul**: `1 * n = n` | reusing add_one | one_mul |
| 4 | **mul_add**: `a * (b + c) = a * b + a * c` | a longer induction step | mul_add |
| 5 | **succ_mul**: `succ a * b = a * b + b` | needing add_right_comm | succ_mul |
| 6 | **mul_comm**: `a * b = b * a` | the payoff of succ_mul and zero_mul | mul_comm |
| 7 | **add_mul**: `(a + b) * c = a * c + b * c` | deriving instead of re-proving | add_mul |
| 8 | **mul_assoc**: `(a * b) * c = a * (b * c)` | the last law of arithmetic | mul_assoc |

## World 4 — Limits (real numbers, on Mathlib)

`TendsTo a t` means: for every ε > 0 there is an N such that every term from
the N-th on is within ε of t. Most cards here are written by the level (pick
which N, which ε to ask a known limit for), plus `intro`, `linarith`, `simp`.

| # | Prove | You learn | Unlocks |
|---|---|---|---|
| 1 | `x + y < 5` from `x < 3`, `y < 2` | linarith adds facts up | — |
| 2 | **tendsTo_const**: a constant sequence tends to itself | a limit is a game: they pick ε, you pick N | tendsTo_const |
| 3 | **tendsTo_add_const**: shifting a sequence shifts its limit | a known limit is a promise: give ε, get N | tendsTo_add_const |
| 4 | **tendsTo_one_div**: 1/(n+1) → 0 | Archimedes: choose N past 1/ε | tendsTo_one_div |
| 5 | **tendsTo_add**: limits add | the ε/2 trick, and N = max N₁ N₂ | tendsTo_add |

## Planned next (not built yet)

**Logic World.** New tactic cards `intro`, `apply`. Implications and
cancellation: `succ a = succ b → a = b`, `a + c = b + c → a = b`.

**Order World.** `a ≤ b` means "there is a `c` with `b = a + c`". New cards
`use`, `obtain`. Prove `a ≤ a`, `0 ≤ a`, `a ≤ b → b ≤ c → a ≤ c`, …

**More limits.** Limits are unique (two limits can't both be right — pick
ε = half the gap); scaling (c·aₙ → c·t); the squeeze theorem; products.
