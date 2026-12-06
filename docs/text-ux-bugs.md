# Text that needed more than two sentences

Stories, recaps and card help were cut to two sentences at most. These are the
places where something the player may need was lost. Each wants a UI fix rather
than more words.

## Facts and names on the board
Done: levels have `notes` (levels.py _WORLD_NOTES / _LEVEL_NOTES), a few words shown beside a fact or object.

- A card that adds a fact under a name (h2, h') should show that name on the board, not say it in help (Order: Multiply, Add or take away; Bridges: Follow the route).
- Named facts need labels or tips saying what they are: hf as the machine's rule (machine-1), h0/hs as start and step (stair-1), side/h_edge (bridges-2b), ins/outs/deg (bridges-6), all_even (bridges-8b), deg' (bridges-8c).

## Notation tips
Done: hover tips for G.Adj, .Reachable, .Walk, .degree, .edgeFinset, .neighborSet, .card, .ncard, SimpleGraph, Dart, Option, none, some, Sum.inl, Sum.inr, ⊕, Nat.pair, Nat.unpair, Matrix, Bool (cards.js TIPS). Still open: `f 3`, whole-number division.

- G.Adj u v as "a road joins u and v" (bridges-1); SimpleGraph means no loops or double roads (bridges-1c); G.Walk, Dart, neighborSet ncard as degree (bridges-3, -4, -5d); Trail, pairing (bridges-8).
- • is number times vector, giving a vector (vector-2, Stretch); ![x, y] notation (Add coordinates); !![a, b; c, d] as rows (vector-9c).
- f 3 is Lean's f(3) (Run the machine).
- Option (none / some n) and Sum (inl / inr) in Hotel World (hotel-3, hotel-4); Nat.pair / Nat.unpair (hotel-6).
- Whole-number division rounds down (stair-6b).
- Which land is which place number in Königsberg: could go on the figure (bridges-7).

## Rules of a world
- "rfl won't do sums here" (laws-start), "rfl still does plain sums" (laws-5), "these are real numbers" (lim-1): a per-world notice, or on the rfl card.
- A "new card" badge would free the story from introducing cards (laws-sq: Shuffle).

## Mechanics
- Multiply's choice: keep the order (prove ≥ 0) or flip it (prove ≤ 0) is still explained in prose (order-3).
- Add up / Compare / Work it out: what they can't do (multiply two unknowns). Better: the card says why it failed.
- Which variable to do induction on (stair-5).
- ε–N as a game against an opponent (lim-2): wants an interactive or animated explanation.

## Lost intuition (candidates for figures or a "read more" on the win screen)
- g ∘ f runs f first (machine-2: only the figure shows it now).
- Bijection as "pairs inputs and outputs perfectly" (machine-8); why bijective means "as many of each" (hotel-3).
- Hotel: map metaphor (hotel-1), why n ↦ n never reaches the basement (hotel-5), why walking round squares reaches everyone (hotel-6), rows of lights as subsets (hotel-7, -7b).
- Triangle inequality as walking a then b (order-5); a basis builds every vector one way (vector-4); 3-4-5 example for u · u (vector-8).
- Parity-7: why the direct route fails (nothing to unpack from n).
- laws-eps recap: cubes, fourth powers, automatic differentiation.
