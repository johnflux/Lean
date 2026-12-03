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
