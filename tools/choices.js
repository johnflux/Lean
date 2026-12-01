// Run the game's own card logic (static/cards.js) in node, so tools see
// exactly the choices a player is offered.
// stdin:  JSON array of { target, hyps, cards, lemmas: {id: info}, scripts: {id: info}, imported?: level }
//         (raw Lean text; `imported` is the level as /api/level serves it, for imported games)
// stdout: JSON array of { card id: [move, ...] }  (null = plays with no choice)
const fs = require("fs");
const path = require("path");
const src = fs.readFileSync(path.join(__dirname, "../static/cards.js"), "utf8");
const { CARDS, display, lemmaCard, scriptCard, importedCard } =
  new Function(`${src}; return { CARDS, display, lemmaCard, scriptCard, importedCard };`)();

const input = JSON.parse(fs.readFileSync(0, "utf8"));
const out = input.map(({ target, hyps, cards, lemmas, scripts, imported, moves = [] }) => {
  // As the game shows it (imported games: as Lean prints it, but for ×).
  const disp = imported ? (t) => t.replace(/ \* /g, " × ") : display;
  const goal = { target: disp(target), hyps: hyps.map((h) => ({ ...h, type: disp(h.type) })) };
  const res = {};
  for (const id of new Set(cards)) {
    const k = imported ? importedCard(id, imported)
      : CARDS[id] ?? (lemmas[id] ? lemmaCard(lemmas[id]) : scriptCard(id, scripts[id]));
    // A card you type for offers only its listed options (if any).
    // (A card with nothing left to do here has left the hand.)
    if (k.spent?.({ goal, moves })) continue;
    // (One whose typing is optional can also be played with nothing typed.)
    const bare = k.input?.optional ? [{ card: id }] : [];
    res[id] = k.choices ? [...k.choices(goal, moves).map((c) => c.move), ...bare]
      : k.input ? (bare.length ? null : []) : null;
  }
  return res;
});
process.stdout.write(JSON.stringify(out));
