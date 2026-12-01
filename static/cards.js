// Card definitions. Each card is a real Lean tactic; `choices(goal)` lists
// what you can pick when you play it (none = it plays straight away).
//
// A choice is { label, move, ... } where `move` is what the server turns into
// Lean, plus optional extras for the board:
//   tag   — purple name tag shown on the option (h, ← h)
//   fact  — the fact it uses (that fact glows)
//   from  — text in the goal it replaces (highlighted, rw only)
//   span  — [start, end] of the exact part of the goal it acts on

const isEquality = (h) => h.type.includes(" = ");

// ---------- reading the goal ----------
// A tiny parser for the goals Lean prints here: names, numbers, + and ×
// (or *), brackets, and one "=". Every node remembers where it sits in the
// text (s..e, including its brackets), so a card can point at exactly the
// piece it acts on. Anything else (−, ^, …) parses as null: no choices.
function parseGoal(text) {
  const toks = [];
  const re = /\s*(\d+|[A-Za-z_][\w']*|[+*×()=])/y;
  while (re.lastIndex < text.length) {
    const m = re.exec(text);
    if (!m) return null;
    const s = m.index + m[0].length - m[1].length;
    toks.push({ v: m[1], s, e: s + m[1].length });
  }
  let i = 0;
  const peek = () => toks[i]?.v;
  const fail = () => { throw new Error("parse"); };
  function atom() {
    const t = toks[i++] ?? fail();
    if (t.v === "(") {
      const n = sum();
      const close = toks[i++];
      if (close?.v !== ")") fail();
      return { ...n, s: t.s, e: close.e };
    }
    if (/^\d/.test(t.v)) return { t: "num", v: t.v, s: t.s, e: t.e };
    if (/^[A-Za-z_]/.test(t.v)) return { t: "var", v: t.v, s: t.s, e: t.e };
    fail();
  }
  function prod() {
    let a = atom();
    while (peek() === "*" || peek() === "×") { i++; const b = atom(); a = { t: "mul", a, b, s: a.s, e: b.e }; }
    return a;
  }
  function sum() {
    let a = prod();
    while (peek() === "+") { i++; const b = prod(); a = { t: "add", a, b, s: a.s, e: b.e }; }
    return a;
  }
  try {
    const l = sum();
    if (peek() !== "=") return null;
    i++;
    const r = sum();
    return i === toks.length ? { l, r } : null;
  } catch {
    return null;
  }
}

// Print a node with every grouping shown: a sum inside a sum (or a product
// inside a product) always gets its brackets, so (a + b) + c and a + (b + c)
// look different — Lean itself hides the first pair as a + b + c. Usual
// precedence still applies between + and ×: a × b + c needs none.
function show(n, need = 0) {
  if (n.t === "num" || n.t === "var") return n.v;
  const [p, s] = n.t === "add"
    ? [1, `${show(n.a, 2)} + ${show(n.b, 2)}`]
    : [2, `${show(n.a, 3)} × ${show(n.b, 3)}`];
  return p < need ? `(${s})` : s;
}

// How the game shows a Lean statement: × for *, and all brackets visible.
// Equations are re-printed through the parser; anything else (ℕ) as is.
function display(text) {
  const t = text.replace(/ \* /g, " × ");
  const tree = t.includes(" = ") ? parseGoal(t) : null;
  return tree ? `${show(tree.l)} = ${show(tree.r)}` : t;
}
const leanArg = (n) => show(n).replace(/×/g, "*");
const add = (a, b) => ({ t: "add", a, b });
const mul = (a, b) => ({ t: "mul", a, b });
const isNum = (n, v) => n.t === "num" && n.v === v;

function* subterms(n) {
  yield n;
  if (n.a) { yield* subterms(n.a); yield* subterms(n.b); }
}

// Rewrite rules: a Lean lemma, and how it reshapes a matching piece of the goal.
// `match(n)` returns { args, out } — the lemma's arguments and the new piece.
const RULES = {
  add_comm: [{ lemma: "Nat.add_comm", match: (n) => n.t === "add" && { args: [n.a, n.b], out: add(n.b, n.a) } }],
  mul_comm: [{ lemma: "Nat.mul_comm", match: (n) => n.t === "mul" && { args: [n.a, n.b], out: mul(n.b, n.a) } }],
  add_assoc: [
    { lemma: "Nat.add_assoc", match: (n) => n.t === "add" && n.a.t === "add" &&
        { args: [n.a.a, n.a.b, n.b], out: add(n.a.a, add(n.a.b, n.b)) } },
    { lemma: "Nat.add_assoc", reverse: true, match: (n) => n.t === "add" && n.b.t === "add" &&
        { args: [n.a, n.b.a, n.b.b], out: add(add(n.a, n.b.a), n.b.b) } },
  ],
  mul_add: [
    { lemma: "Nat.left_distrib", match: (n) => n.t === "mul" && n.b.t === "add" &&
        { args: [n.a, n.b.a, n.b.b], out: add(mul(n.a, n.b.a), mul(n.a, n.b.b)) } },
    { lemma: "Nat.right_distrib", match: (n) => n.t === "mul" && n.a.t === "add" &&
        { args: [n.a.a, n.a.b, n.b], out: add(mul(n.a.a, n.b), mul(n.a.b, n.b)) } },
  ],
  // Gather: the reverse of Spread. Only works when the two products share a factor.
  factor: [
    { lemma: "Nat.left_distrib", reverse: true, match: (n) => n.t === "add" && n.a.t === "mul" && n.b.t === "mul" &&
        show(n.a.a) === show(n.b.a) && { args: [n.a.a, n.a.b, n.b.b], out: mul(n.a.a, add(n.a.b, n.b.b)) } },
    { lemma: "Nat.right_distrib", reverse: true, match: (n) => n.t === "add" && n.a.t === "mul" && n.b.t === "mul" &&
        show(n.a.b) === show(n.b.b) && { args: [n.a.a, n.b.a, n.a.b], out: mul(add(n.a.a, n.b.a), n.a.b) } },
  ],
  add_zero: [
    { lemma: "Nat.add_zero", match: (n) => n.t === "add" && isNum(n.b, "0") && { args: [n.a], out: n.a } },
    { lemma: "Nat.zero_add", match: (n) => n.t === "add" && isNum(n.a, "0") && { args: [n.b], out: n.b } },
  ],
  mul_one: [
    { lemma: "Nat.mul_one", match: (n) => n.t === "mul" && isNum(n.b, "1") && { args: [n.a], out: n.a } },
    { lemma: "Nat.one_mul", match: (n) => n.t === "mul" && isNum(n.a, "1") && { args: [n.b], out: n.b } },
  ],
};

// Every place in the goal a rule-based card can act on.
function ruleChoices(cardId, goal) {
  const tree = parseGoal(goal.target);
  if (!tree) return [];
  const seen = new Set(), out = [];
  for (const n of [...subterms(tree.l), ...subterms(tree.r)]) {
    for (const rule of RULES[cardId]) {
      const m = rule.match(n);
      if (!m || show(n) === show(m.out)) continue;
      const move = { card: cardId, lemma: rule.lemma, args: m.args.map(leanArg), reverse: !!rule.reverse };
      const key = JSON.stringify(move);
      if (seen.has(key)) continue;
      seen.add(key);
      out.push({ label: `${show(n)} → ${show(m.out)}`, span: [n.s, n.e], move });
    }
  }
  return out;
}

const algebra = (id, title, art, text) => ({
  name: id, title, art, text, kind: "algebra", small: true,
  pickTitle: "Where?",
  choices: (goal) => ruleChoices(id, goal),
});

const CARDS = {
  rw: {
    name: "rw", title: "Swap", art: "▲ ⇄ ●", kind: "swap",
    text: "Swap something for what it equals.",
    pickTitle: "Swap which way?", usesFacts: true,
    // Every equality fact, both ways round.
    choices: (goal) =>
      goal.hyps.filter(isEquality).flatMap((h) => {
        const [lhs, rhs] = h.type.split(" = ");
        return h.names.flatMap((n) => [
          { tag: n, fact: n, from: lhs, label: `${lhs} → ${rhs}`, move: { card: "rw", hyp: n } },
          { tag: `← ${n}`, fact: n, from: rhs, label: `${rhs} → ${lhs}`, move: { card: "rw", hyp: n, reverse: true } },
        ]);
      }),
  },
  rfl: {
    name: "rfl", title: "Finish", art: "■ = ■", kind: "finish", glowGoal: true,
    text: "Use when both sides are exactly the same.",
    choices: null,
  },
  exact: {
    name: "exact", title: "Match", art: "■ ≡ h", kind: "finish", usesFacts: true, glowGoal: true,
    text: "Finish if the goal is one of your facts.",
    pickTitle: "Which fact?",
    choices: (goal) =>
      goal.hyps.filter(isEquality).flatMap((h) =>
        h.names.map((n) => ({ tag: n, fact: n, label: h.type, move: { card: "exact", hyp: n } }))),
  },
  symm: {
    name: "symm", title: "Mirror", art: "▲=● ⇄ ●=▲", kind: "mirror", small: true, glowGoal: true,
    text: "Swap the left and right sides.",
    choices: null,
  },
  add_comm: algebra("add_comm", "Flip +", "▲+● → ●+▲", "Swap the two sides of a +."),
  mul_comm: algebra("mul_comm", "Flip ×", "▲×● → ●×▲", "Swap the two sides of a ×."),
  add_assoc: algebra("add_assoc", "Regroup", "(▲+●)+■\n⇄ ▲+(●+■)", "Slide the brackets over to the other pair."),
  mul_add: algebra("mul_add", "Spread", "▲×(●+■)\n→ ▲×●+▲×■", "Multiply out a bracket."),
  factor: { ...algebra("factor", "Gather", "▲×●+▲×■\n→ ▲×(●+■)", "Pull out a shared factor."), name: "← mul_add" },
  add_zero: algebra("add_zero", "Drop 0", "▲+0 → ▲", "Throw away a + 0."),
  mul_one: algebra("mul_one", "Drop 1", "▲×1 → ▲", "Throw away a × 1."),
};
