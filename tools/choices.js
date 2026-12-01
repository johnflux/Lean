// Run the game's own card logic (static/cards.js) in node, so tools see
// exactly the choices a player is offered.
// stdin:  JSON array of { target, hyps, cards, lemmas: {id: info}, scripts: {id: info} }  (raw Lean text)
// stdout: JSON array of { card id: [move, ...] }  (null = plays with no choice)
const fs = require("fs");
const path = require("path");
const src = fs.readFileSync(path.join(__dirname, "../static/cards.js"), "utf8");
const { CARDS, display, lemmaCard, scriptCard } = new Function(`${src}; return { CARDS, display, lemmaCard, scriptCard };`)();

const input = JSON.parse(fs.readFileSync(0, "utf8"));
const out = input.map(({ target, hyps, cards, lemmas, scripts }) => {
  // As the game shows it.
  const goal = { target: display(target), hyps: hyps.map((h) => ({ ...h, type: display(h.type) })) };
  const res = {};
  for (const id of new Set(cards)) {
    const k = CARDS[id] ?? (lemmas[id] ? lemmaCard(lemmas[id]) : scriptCard(id, scripts[id]));
    res[id] = k.choices ? k.choices(goal).map((c) => c.move) : null;
  }
  return res;
});
process.stdout.write(JSON.stringify(out));
