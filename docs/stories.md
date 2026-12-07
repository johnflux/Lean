# Writing level stories

Each imported level has our own short **story** (the sidebar) and **recap**
(when the level is won), kept in `stories/<game>.json`. The game's original
text stays as flavour in the story popup.

These are rules of thumb. Where breaking one reads better, break it.

## Where things go

- **Popup:** flavour. The world's introduction, and optionally a level's own
  `popup` text: lore, pictures, graphs, jokes, meta-chat. Wordy is fine.
  Every world should have an introduction, kept readable. A level with no
  `popup` shows the game's original introduction there.
- **Sidebar (`story`):** what you need to play. Every level has one.
- **Win (`recap`):** what was proved, and how.

## The quiz (before the level)

Asked the first time a level is opened, in place of the popup: a question or
two, quiz-show style, four answers each. Nobody reads a wall of text before
playing, so keep it to a line.

```json
"quiz": [
  {"q": "Do you know what this is?", "show": "deriv (fun x => x^2) x",
   "a": ["$2 * x$", "$x^2$", "$2$", "$x^2$, but louder"],
   "gate": "This world assumes you can differentiate.",
   "right": "Good. Partial derivatives are the same trick."},
  {"q": "Hold $y$ still. What is this?", "show": "partialX (fun x y => x^2 + y^2) x y",
   "a": ["$2 * x$", "$2 * x + 2 * y$", "$2 * y$", "$y$, out of spite"],
   "then": "Then prove it!"}
],
"tour": true
```

- `a`: the right answer **first**, then two plausible wrong ones, then a
  silly one. They're shuffled when shown.
- `show`: a big expression above the question, in Lean as the board draws it
  (or `` `code` `` to show Lean's own spelling).
- `gate`: on a world's first level, a check of what the world assumes.
  Answered wrong, this line shows with "Back to the map" / "Play anyway".
- `right`: said when it's answered right (else a short cheer).
- `then`: the send-off on the last question ("Then prove it!").
- `tour`: the cat's paw shows how to play (goal, cards, the middle, Undo),
  once ever, on the first level that asks for it.
- Write maths as the board draws it: `2 * x`, not `2x`; `∫ (x : ℝ) in 0..2, x`.

## The story

1. **Opening (optional, one or two paragraphs):** the only place for lore or
   fun.
2. **The idea:** what the result *means*, in words, at a high level. Don't
   repeat the statement: the title, subtitle and Prove this box show it.
3. **The method:** named in bold, with its outline as one to three short
   steps.
4. **Collapsed blocks**, closed until clicked:
   - `:::hint`: the precise moves, in the board's notation (`succ d`, `hd`).
   - `:::example Title`: as many as help, covering different cases.
5. **Refresher:** the earlier facts this level leans on, each as
   `[[name]]` (or `[[name|level-id]]` when no level proves it by that
   name, such as an axiom first used in a tutorial), then its statement.
   Hovering it shows that level's recap, with a button to go there.

Assume only what the game's prerequisite line and the earlier levels cover.
A new idea gets a sentence or two in plain words; examples go in an
`:::example` block.

## The recap

"We proved … by …", then the proof's outline as bullets. It doubles as the
refresher tooltip on later levels, so it should make sense on its own.

## Formatting

- All maths in `$…$`. It's drawn by the board's own renderer, so write it in
  the board's notation (`succ d`, `ℕ`, `∀ x, P x`), not TeX.
- Plain notation for ideas (`$n + 1$`), the board's exact form in hints
  (`$0 + succ d = succ d$`).
- Theorem and card names in `code` (`add_zero`), or `[[ ]]` when they're a
  refresher.
- No em dashes (—): they read like minus signs. Use a colon or a new
  sentence.
- Second person ("you"), present tense. Speak of cards (play **induction**,
  rewrite with `add_zero`), not of typing tactics.

## Markup summary

```
Adding zero changes nothing, so $0$ is the **additive identity**.

:::hint
Play **induction** on $n$.
:::

:::example Why induction covers every number
…
:::

Refresher: [[add_zero|nng4.Tutorial.5]]: $a + 0 = a$
```
