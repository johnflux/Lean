// For the solver: run the game's own card logic (static/cards.js) in node, so
// the solver offers exactly the choices a player sees.
// stdin:  JSON array of { target, hyps, cards: [card ids] }   (raw Lean text)
// stdout: JSON array of { card id: [move, ...] }  (null = plays with no choice)
const fs = require("fs");
const path = require("path");
const src = fs.readFileSync(path.join(__dirname, "../static/cards.js"), "utf8");
const { CARDS } = new Function(`${src}; return { CARDS };`)();

const pretty = (s) => s.replace(/ \* /g, " × "); // as the game shows it
const input = JSON.parse(fs.readFileSync(0, "utf8"));
const out = input.map(({ target, hyps, cards }) => {
  const goal = { target: pretty(target), hyps: hyps.map((h) => ({ ...h, type: pretty(h.type) })) };
  const res = {};
  for (const id of new Set(cards)) {
    const k = CARDS[id];
    res[id] = k.choices ? k.choices(goal).map((c) => c.move) : null;
  }
  return res;
});
process.stdout.write(JSON.stringify(out));
