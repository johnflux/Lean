// Card definitions. Each card is a real Lean tactic; `choices(goal)` lists
// what you can pick when you play it (none = it plays straight away).
//
// A choice is { label, move, ... } where `move` is what the server turns into
// Lean, plus optional extras for the board:
//   tag   — purple name tag shown on the option (h, ← h)
//   fact  — the fact it uses (that fact glows)
//   from  — text in the goal it replaces (highlighted, rw only)
//   span  — [start, end] of the exact part of the goal it acts on
//
// Rule and theorem cards are built from their statements (see lemmaCard).

// (text to match as itself in a RegExp)
const reEsc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");

// A fact rw can use: one that says, at the top, that two things are equal.
const isEquality = (h) => !!rewriteSides(h.type);
// A hypothesis that is just a thing (a number, a sequence), not a fact about one.
// (R: Laws World's things that obey the laws — numbers or not)
const isThing = (h) => /^(ℕ|ℝ|ℤ|ℚ|R|ℕ → ℝ|Prop)$/.test(h.type.trim());

// ---------- reading the goal ----------
// A small parser for the terms here: names (ε too), numbers, succ x, + and × (or *), powers (a ^ 2),
// brackets, and one "=". Every node remembers where it sits in the text
// (s..e, including its brackets) so a card can point at exactly the piece it
// acts on. Anything else parses as null: no choices.
function parseTerm(text, { equation }) {
  const toks = [];
  const re = /\s*(\d+|[A-Za-z_α-ωΑ-Ω][\w'α-ω]*|[+*×()=^])/y;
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
    if (t.v === "succ") { const a = atom(); return { t: "succ", a, s: t.s, e: a.e }; }
    if (/^\d/.test(t.v)) return { t: "num", v: t.v, s: t.s, e: t.e };
    if (/^[A-Za-z_α-ωΑ-Ω]/.test(t.v)) return { t: "var", v: t.v, s: t.s, e: t.e };
    fail();
  }
  // (a ^ 2: tighter than ×; its operator marked, as + and × are)
  function power() {
    const a = atom();
    if (peek() !== "^") return a;
    const o = toks[i++].s, b = atom();
    return { t: "pow", a, b, o, s: a.s, e: b.e };
  }
  function prod() {
    let a = power();
    // (o: where its operator sits — a place in the goal is marked there)
    while (peek() === "*" || peek() === "×") { const o = toks[i++].s; const b = power(); a = { t: "mul", a, b, o, s: a.s, e: b.e }; }
    return a;
  }
  function sum() {
    let a = prod();
    while (peek() === "+") { const o = toks[i++].s; const b = prod(); a = { t: "add", a, b, o, s: a.s, e: b.e }; }
    return a;
  }
  try {
    const l = sum();
    if (!equation) return i === toks.length ? l : null;
    if (peek() !== "=") return null;
    i++;
    const r = sum();
    return i === toks.length ? { l, r } : null;
  } catch {
    return null;
  }
}
const parseGoal = (text) => parseTerm(text, { equation: true });

// Print a node with only the brackets it needs, as Lean does: + and ×
// group from the left, so (a + b) + c is a + b + c, and a + (b + c) keeps
// its brackets. Keep it that way: don't show every bracket. (The game once
// did, so add_assoc wouldn't seem to make brackets appear; the owner
// prefers ordinary maths writing, where they do.) × binds tighter than +,
// and succ tightest.
function show(n, need = 0) {
  if (n.t === "num" || n.t === "var") return n.v;
  const [p, s] = n.t === "add" ? [1, `${show(n.a, 1)} + ${show(n.b, 2)}`]
    : n.t === "mul" ? [2, `${show(n.a, 2)} × ${show(n.b, 3)}`]
    : n.t === "pow" ? [3, `${show(n.a, 4)} ^ ${show(n.b, 4)}`]
    : [4, `succ ${show(n.a, 5)}`];
  return p < need ? `(${s})` : s;
}

// How the game shows a Lean statement: × for *, only needed brackets, and
// the game's numbers N as ℕ.
// The board's text for what Lean prints: imported games as Lean writes it
// (but × for *), ours prettified (display). Either way, a ∀ over one group
// of variables loses its brackets, like ∃: ∀ (x y : ℕ), … → ∀ x y : ℕ, ….
const shortForall = (t) => t.replace(/∀ \(([^(){}:]+) : ([^(){}]+?)\),/g, (_, names, ty) => `∀ ${names} : ${ty},`);
function boardText(t, imported) {
  return shortForall(imported ? t.replace(/ \* /g, " × ") : display(t));
}

function display(text) {
  if (text.trim() === "N") return "ℕ";
  const t = text.replace(/ \* /g, " × ");
  const tree = t.includes(" = ") ? parseGoal(t) : null;
  return tree ? `${show(tree.l)} = ${show(tree.r)}` : t;
}

const leanArg = (n) => show(n).replace(/×/g, "*");

function* subterms(n) {
  yield n;
  if (n.a) yield* subterms(n.a);
  if (n.b) yield* subterms(n.b);
}

// ---------- rule and theorem cards ----------
// Match a statement's side (a pattern whose variables are `vars`) against a
// piece of the goal, binding each variable to a piece consistently.
function match(pat, node, vars, env) {
  if (pat.t === "var" && vars.includes(pat.v)) {
    if (env[pat.v]) return show(env[pat.v]) === show(node);
    env[pat.v] = node;
    return true;
  }
  if (pat.t !== node.t) return false;
  if (pat.t === "num" || pat.t === "var") return pat.v === node.v;
  return match(pat.a, node.a, vars, env) && (!pat.b || match(pat.b, node.b, vars, env));
}

function subst(pat, vars, env) {
  if (pat.t === "var" && vars.includes(pat.v)) return env[pat.v];
  if (pat.t === "num" || pat.t === "var") return pat;
  return { t: pat.t, a: subst(pat.a, vars, env), b: pat.b && subst(pat.b, vars, env) };
}

// Every place in the goal a rule/theorem can rewrite, in either direction.
// The move names every variable explicitly, so Lean rewrites exactly there.
function lemmaChoices(info, goal) {
  const stmt = parseGoal(display(info.statement));
  const tree = parseGoal(goal.target);
  if (!stmt || !tree) return [];
  const seen = new Set(), out = [];
  for (const n of [...subterms(tree.l), ...subterms(tree.r)]) {
    for (const [from, to, reverse] of [[stmt.l, stmt.r, false], [stmt.r, stmt.l, true]]) {
      // A side that is just a variable (like a in a + 0 = a) matches every
      // piece of the goal; rewriting that way only ever adds clutter.
      if (from.t === "var" && info.vars.includes(from.v)) continue;
      const env = {};
      if (!match(from, n, info.vars, env)) continue;
      if (!info.vars.every((v) => env[v])) continue; // that direction can't name every variable
      const out_ = subst(to, info.vars, env);
      if (show(n) === show(out_)) continue;
      const move = { card: info.id, lemma: info.id, args: info.vars.map((v) => leanArg(env[v])), reverse };
      // One option per distinct change: a + b = b + a used either way round
      // makes the same change, so it's listed once.
      const label = `${show(n)} → ${show(out_)}`;
      // (another copy of the same piece: Lean rewrites every copy at once,
      // so it's the same move — remembered, to light them all)
      // (a power's ^ isn't drawn — a² — so a power is underlined whole)
      const opOf = n.o != null && n.t !== "pow";
      const copy = { span: [n.s, n.e], ...(opOf ? { op: [n.o, n.o + 1], sides: [[n.a.s, n.a.e], [n.b.s, n.b.e]] } : {}) };
      if (seen.has(label)) { out.find((c) => c.label === label)?.copies.push(copy); continue; }
      seen.add(label);
      // Where it's marked (its operator: the + of a + b — of the two +s in
      // a + b + c, the second is (a + b) + c), its two sides, and what each
      // letter of the law stands for there — a side's colour when it's one.
      const side = (v) => (from.a?.t === "var" && from.a.v === v ? 0 : from.b?.t === "var" && from.b.v === v ? 1 : null);
      out.push({ label, span: [n.s, n.e], move, copies: [copy],
        ...(opOf ? { op: [n.o, n.o + 1], sides: [[n.a.s, n.a.e], [n.b.s, n.b.e]] } : {}),
        binds: info.vars.map((v) => ({ v, text: show(env[v]), side: opOf ? side(v) : null })) });
    }
  }
  return out;
}

function lemmaCard(info) {
  const stmt = display(info.statement);
  return {
    name: info.id,
    title: { rule: "Rule", law: "Law" }[info.kind] ?? "Theorem",
    art: stmt,
    text: info.text,
    // (its own line says what it means; how swapping works the cards show)
    help: info.text || (info.kind === "rule" ? "True by definition." : info.kind === "law" ? "A law of arithmetic." : "A theorem you proved."),
    kind: info.kind,
    source: { rule: "Definition", law: "Law" }[info.kind] ?? "Theorem",
    small: true,
    pickTitle: "Where?",
    choices: (goal) => lemmaChoices(info, goal),
  };
}

// ---------- tactic cards ----------
const CARDS = {
  rw: {
    name: "rw", title: "Rewrite", art: "▲ ⇄ ●", kind: "swap",
    text: "Replace something with what a fact says it equals.",
    help: "A fact like h : y = x + 1 says two things are equal, so wherever y appears in the goal you can write x + 1 instead (or the other way round: ← h). Every copy changes at once.",
    pickTitle: "Rewrite which way?", usesFacts: true,
    // Every equality fact, both ways round: in the goal, and in any other
    // fact the side it swaps out appears in (rw [h1] at h2).
    choices: (goal) =>
      goal.hyps.filter(isEquality).flatMap((h) => {
        const [lhs, rhs] = rewriteSides(h.type);
        const inFacts = (from) => goal.hyps.filter((o) => o !== h && !isThing(o) && inText(from, o.type)).flatMap((o) => o.names);
        return h.names.flatMap((n) => [[lhs, rhs, false], [rhs, lhs, true]].flatMap(([from, to, reverse]) => {
          const tag = reverse ? `← ${n}` : n;
          const move = { card: "rw", hyp: n, ...(reverse ? { reverse: true } : {}) };
          return [{ tag, fact: n, from, label: `${from} → ${to}`, move },
            ...inFacts(from).map((at) => ({ tag, fact: n, from, at, label: `${from} → ${to}`, move: { ...move, at } }))];
        }));
      }),
  },
  rfl: {
    name: "rfl", title: "Finish", art: "■ = ■", kind: "finish", glowGoal: true,
    text: "Use when both sides are exactly the same.",
    help: "Finishes the goal when its two sides are written exactly the same, like a + b = a + b. With ordinary numbers it usually does plain sums too, so 3 + 3 = 6 counts (unless the level says it won't). It never does algebra for you: a + 0 = a needs a law or rule first.",
    choices: null,
  },
  exact: {
    name: "exact", title: "Match", art: "■ ≡ h", kind: "finish", usesFacts: true, glowGoal: true,
    text: "Finish if the goal is one of your facts.",
    help: "If one of your facts says exactly what the goal says, you're done: point at it. It has to match as written, so a fact back to front (b = a for a goal a = b) needs symm first.",
    pickTitle: "Which fact?",
    choices: (goal) =>
      goal.hyps.filter((h) => !isThing(h)).flatMap((h) =>
        h.names.map((n) => ({ tag: n, fact: n, label: h.type, move: { card: "exact", hyp: n } }))),
  },
  intro: {
    name: "intro", title: "Take any", art: ["‹Take any› x ‹from› ∀ x", "‹Assume› P ‹in› P → Q"], kind: "power", small: true, glowGoal: true,
    // (hovering lights what it takes: the ∀ x : T, or the A →)
    preview: forallPreview, countArgs: countNames,
    text: "For a goal that says \"for every x…\" or \"if… then…\": take one and go on.",
    help: "When the goal says ∀ ε > 0, … (\"for every ε bigger than 0…\"), you have to deal with every possible ε at once. intro does it by taking one: \"let ε be any number bigger than 0\". That ε, and the fact that it's bigger than 0, move into You — and since you didn't choose it, the proof works for all of them.",
    // Only in the hand while there's a ∀ or → to take apart.
    spent: ({ goal }) => !goal || !introNames(goal),
    choices: (goal) => {
      const names = introNames(goal);
      return names ? [{ label: `intro ${names.join(" ")}`, move: { card: "intro", names } }] : [];
    },
  },
  symm: {
    name: "symm", title: "Mirror", art: "▲=● ⇄ ●=▲", kind: "mirror", small: true, glowGoal: true,
    text: "Swap the left and right sides.",
    help: "Turns the goal around: a = b becomes b = a. Useful when a fact says the same thing as the goal, but back to front.",
    choices: null,
  },
  induction: {
    name: "induction", title: "Induction", art: "0 … n ‹→› n+1", kind: "power", small: true, glowGoal: true,
    text: "Prove it for 0, then for one more.",
    help: "To prove something for every number n: prove it for 0, then prove that if it's true for n, it's true for succ n (the next number). You get two goals; in the second, the fact ih says it's true for n. Like dominoes: the first falls, and each one knocks over the next.",
    pickTitle: "Induction on which number?", usesVars: true,
    choices: (goal) =>
      goal.hyps.filter((h) => h.type === "ℕ").flatMap((h) =>
        // var: the number to light up (goal and Numbers); from: highlight it in the goal
        h.names.map((n) => ({ label: `induction on ${n}`, var: n, from: n, move: { card: "induction", var: n } }))),
  },
};

// Why a move didn't work, in plain words (see sayWhy in game.js): words and
// maths, alternating.
const inText = (piece, text) => new RegExp(`(^|[^\\w'])${reEsc(piece.trim())}($|[^\\w'])`, "u").test(text);
CARDS.rw.why = (g, move) => {
  const h = g.hyps.find((x) => x.names.includes(move.hyp));
  const sides = h && rewriteSides(h.type);
  if (!sides) return null;
  const [from, to] = move.reverse ? [sides[1], sides[0]] : sides;
  if (move.at) return null;
  if (inText(from, g.target)) return null;
  const back = inText(to, g.target) ? ["There's no", from, "in the goal to swap. There is a", to, ": click the fact again to use it the other way round."]
    : ["There's no", from, "in the goal to swap."];
  return back;
};
CARDS.rfl.why = (g) => {
  const sides = rewriteSides(g.target);
  return sides ? ["Not the same yet:", sides[0], "and", sides[1], "are written differently."] : null;
};
CARDS.exact.why = (g, move) => {
  const h = g.hyps.find((x) => x.names.includes(move.hyp));
  return h ? ["The goal isn't word for word", h.type, "."] : null;
};

// What `intro` should call the things it introduces, read off the goal:
//   ∀ ε > 0, …      → ε hε      (the number, and the fact about it)
//   ∀ x, …          → x
//   A → B           → h (or h2, h3… if h is taken)
// What intro can take from an imported game's goal, step by step:
// [["x"], ["hx"], ["p"]…], each step's names fresh.
function intros(goal) {
  const taken = new Set(goal.hyps.flatMap((h) => h.names));
  const fresh = (n) => { let k = n || "h", i = 1; while (taken.has(k)) k = (n || "h") + i++; taken.add(k); return k; };
  const idents = (x) => (x.match(/[A-Za-zα-ωΑ-Ω][\w']*(?:\.[\w']+)*/g) ?? [])
    .flatMap((w) => w.split(".")).map((w) => w.replace(/^is(?=[A-Z])/, ""));
  // a name for an assumption saying `a`
  const named = (a) => {
    a = unparen(a);
    if (/^[A-Za-z][\w']*$/.test(a)) return a.length === 1 ? a.toLowerCase() : `h${a}`;
    if (/^[A-Z¬()∧∨→↔×⊕\s]+$/.test(a) && /[A-Z]/.test(a)) return a.replace(/¬/g, "n").replace(/[^A-Zn]/g, "").toLowerCase();
    return "h";
  };
  const negName = (x) => {
    const ws = idents(x);
    const j = ws.join("");
    return !ws.length || j.length > 14 ? "h" : ws.every((w) => w.length === 1) ? `h${j}` : j;
  };
  const steps = [];
  let t = unparen(goal.target);
  for (let k = 0; k < 8; k++) {
    let m = t.match(/^∀\s*\(?([^,:()≥>≤<∈]+?)\s*(?::\s*[^,()]+)?\)?\s*(?:([≥>≤<∈∉⊆]|≠)\s*[^,]+?)?,\s*(.*)$/);
    if (m) {
      const xs = m[1].trim().split(/\s+/);
      steps.push(xs.map(fresh));
      if (m[2]) steps.push([fresh(`h${xs[xs.length - 1]}`)]);
      t = unparen(m[3]);
      continue;
    }
    m = t.match(/^\(([^():]+) : ([^()]+)\) → (.*)$/);  // (y : A) → B y
    if (m) { steps.push([fresh(m[1].trim())]); t = unparen(m[3]); continue; }
    const imp = splitTop(t, [" → "]);
    if (imp) { steps.push([fresh(named(imp[0]))]); t = unparen(imp[1]); continue; }
    // (¬P ∨ ¬Q is an "or", not a "not")
    if (splitTop(t, [" ∨ ", " or ", " ∧ ", " and ", " ↔ "])) break;
    if (t.startsWith("¬")) { steps.push([fresh(negName(t.slice(1)))]); break; }
    const ne = splitTop(t, [" ≠ ", " ∉ "]);
    if (ne) { steps.push([fresh(negName(`${ne[0]} ${ne[1]}`))]); break; }
    const sub = splitTop(t, [" ⊆ "]);
    if (sub) { const x = fresh("x"); steps.push([x], [fresh(`h${x}`)]); break; }
    break;
  }
  return steps;
}

function introNames(goal) {
  const t = goal.target;
  const taken = new Set(goal.hyps.flatMap((h) => h.names));
  const fresh = (n) => { let k = n, i = 2; while (taken.has(k)) k = n + i++; return k; };
  let m = t.match(/^∀ ([^\s,:]+) [>≥<≤] [^,]+,/);
  if (m) return [fresh(m[1]), fresh("h" + m[1])];
  m = t.match(/^∀ \(?([^\s,:()]+)( : [^,]+)?\)?,/);
  if (m) return [fresh(m[1])];
  if (topLevelArrow(t)) return [fresh("h")];
  return null;
}

// Is there a → outside all brackets (so the goal is an implication)?
function topLevelArrow(t) {
  let depth = 0;
  for (let i = 0; i < t.length; i++) {
    const c = t[i];
    if ("([{".includes(c)) depth++;
    else if (")]}".includes(c)) depth--;
    else if (c === "→" && depth === 0) return true;
    else if ((c === "∀" || c === "∃") && depth === 0) return false;
  }
  return false;
}

// Cards whose moves the level wrote (the server holds the Lean; we only see
// labels). One option plays at once; several ask which.
//
// Most of them only make sense once (ask a limit for its N, pick N…), so by
// default a scripted card leaves the hand after it's played — or, with
// once: "option", each option can be played once. `when` (a regex for the
// goal, or for the goal and facts together via `any`) keeps a card out of the
// hand while it has nothing to work on; `reuse` lets it be played again.
function scriptCard(id, info) {
  const used = (moves) => new Set(moves.filter((m) => m.card === id).map((m) => m.option ?? 0));
  const remaining = (moves) => info.options.map((label, option) => ({ label, option })).filter(
    (o) => info.reuse || info.once !== "option" || !used(moves).has(o.option));
  return {
    name: info.name ?? id, title: info.title, art: info.art ?? "", text: info.text, help: info.help,
    kind: info.kind ?? "power", small: true, glowGoal: true, usesFacts: !!info.usesFacts,
    source: info.kind === "theorem" ? "Theorem" : undefined,
    pickTitle: info.pickTitle ?? "Which?", options: info.options, flies: !!info.flies,
    spent: ({ goal, moves }) => {
      if (!info.reuse && info.once !== "option" && used(moves).size) return true;
      if (!remaining(moves).length) return true;
      if (!goal) return false;
      const all = [goal.target, ...goal.hyps.map((h) => h.type)].join("\n");
      if (info.when?.goal && !new RegExp(info.when.goal, "u").test(goal.target)) return true;
      if (info.when?.any && !new RegExp(info.when.any, "u").test(all)) return true;
      return false;
    },
    choices: info.options.length > 1
      ? (goal, moves = []) => remaining(moves).map(({ label, option }) => ({ label, move: { card: id, option } }))
      : null,
  };
}

// ---------- showing statements as mathematics ----------
// Lean's text → HTML that reads like maths:
//   (TendsTo, lim: drawn by display.js)
//   a n (a a sequence)             →  aₙ
//   ↑n (Lean's "treat as a real")  →  n
// `seqs` are the names of sequences (things of type ℕ → ℝ).
function mathHTML(text, seqs = [], { tips = true, prose = false } = {}) {
  // (a story writes a^2; the board's text, as Lean, a ^ 2 — which this leaves as it is)
  text = String(text).replace(/(\S) ?\^ ?(\w)/g, "$1 ^ $2");
  const html = blackboard(decorate(mathBody(timesDots(text, prose), seqs), tips, prose));
  return String(text).includes(" ^ ") ? ownPowers(html, String(text)) : html;
}
// Powers raised (a²) where Lean's table of pieces isn't to hand — a card, the
// header, a label, a story: the pieces found by parsing the text instead, and
// drawn as prettyPowers draws them. (Marked done, so the goal's own pass,
// with Lean's table, leaves them be.)
function ownPowers(html, text) {
  if (typeof prettyPowers !== "function") return html;
  // (each ^ with a plain exponent after it: the piece from the character
  // before it to the exponent's end — all prettyPowers needs. By code point.)
  const cp = (i) => [...text.slice(0, i)].length;
  const pieces = [...text.matchAll(/ \^ ([\w']+)/g)].map((m) => ({ s: cp(m.index) - 1, e: cp(m.index + m[0].length) }));
  return pieces.length ? `<span class="pw-done"></span>${prettyPowers(html, { text, pieces })}` : html;
}
// ℝ, ℕ, ℤ, ℚ, ℂ in KaTeX's blackboard bold, as the rest of the maths is in
// its fonts. KaTeX_AMS has them at the plain letters (\mathbb{R} is its R),
// not at ℝ's own code: the letter is drawn (a glyph) and the ℝ, Lean's
// character, kept but hidden, so Lean's text still lines up and copies.
const BLACKBOARD = { "ℝ": "R", "ℕ": "N", "ℤ": "Z", "ℚ": "Q", "ℂ": "C" };
function blackboard(html) {
  return html.split(/(<[^>]*>)/).map((part, i) => (i % 2 ? part
    : part.replace(/[ℝℕℤℚℂ]/g, (c) => `<span class="glyph bb" data-g="${BLACKBOARD[c]}"></span><span class="pw-hide">${c}</span>`))).join("");
}

// Times, as drawn: × between plain numbers (2 × 3, (1 + 2) × 4), · as soon
// as anything else is in it (2 · x, a · b). A product chain is drawn as one:
// 2 · 3 · x, not 2 × 3 · x. Lean's own × (a product of types, ℤ × ℤ,
// A × B, (x : A) × B) stays ×. Only the drawing changes: the board's text,
// which moves match against, keeps ×, and the length is the same, so
// ranges into it still hold. (In prose, a factor is just the word or
// bracket next to the sign: "multiply 2 × 3".)
const TIMES_STOP = new Set([..."+-−=≠<>≤≥,:→↔∧∨∣∈∉⊆≡↦|∀∃¬∑∏λ⊢;"]);
const OPEN_BR = "([{⟨", CLOSE_BR = ")]}⟩";
function timesDots(text, prose = false) {
  if (!text.includes(" × ")) return text;
  const t = String(text), n = t.length, out = [...t].length === n ? t.split("") : null;
  if (!out) return t;  // (characters beyond one code unit: leave it be)
  const done = new Set();
  // the other end of the bracket at k, stepping by dir (or -1 / n: unmatched)
  const match = (k, dir) => {
    let d = 0;
    for (; k >= 0 && k < n; k += dir) {
      if ((dir > 0 ? OPEN_BR : CLOSE_BR).includes(t[k])) d++;
      else if ((dir > 0 ? CLOSE_BR : OPEN_BR).includes(t[k]) && --d === 0) return k;
    }
    return k;
  };
  const stops = (c) => TIMES_STOP.has(c) || (prose && c === " ");
  const SEP = / [×/•%] /y;
  for (const m of t.matchAll(/ × /g)) {
    if (done.has(m.index)) continue;
    // the chain: left and right from this ×, over its factors and their × / • %
    let s = m.index - 1;
    for (; s >= 0; s--) {
      SEP.lastIndex = s - 2;
      if (s >= 2 && SEP.test(t)) { s -= 2; continue; }
      if (CLOSE_BR.includes(t[s])) { s = match(s, -1); continue; }
      if (OPEN_BR.includes(t[s]) || stops(t[s])) break;
    }
    s++;
    let e = m.index + 3;
    if (t[e] === "-" || t[e] === "−") e++;  // (2 × -3)
    for (; e < n; e++) {
      SEP.lastIndex = e;
      if (SEP.test(t)) { e += 2; if (t[e + 1] === "-" || t[e + 1] === "−") e++; continue; }
      if (OPEN_BR.includes(t[e])) { e = match(e, 1); continue; }
      if (CLOSE_BR.includes(t[e]) || stops(t[e])) break;
    }
    // its factors, and its own × (not those inside brackets)
    const factors = [], times = [];
    let from = s, d = 0;
    for (let k = s; k < e; k++) {
      if (OPEN_BR.includes(t[k])) d++;
      else if (CLOSE_BR.includes(t[k])) d--;
      else if (d === 0 && t[k] === " " && / [×/•%] /y.test(t.slice(k, k + 3))) {
        factors.push(t.slice(from, k));
        if (t[k + 1] === "×") times.push(k + 1);
        from = k + 3; k += 2;
      }
    }
    factors.push(t.slice(from, e));
    for (const k of times) done.add(k - 1);
    const plain = factors.map((f) => f.trim().replace(/\((\d+(?:\.\d+)?) : [ℕℤℚℝℂ]\)/gu, "$1").replace(/↑/g, ""));
    const typeish = plain.some((f) => /[ℕℤℚℝℂ→⊕]|(?<![\w.])(?:Prop|Type|Sort)(?![\w.])|^[A-Z][\w']*(?:\s|$)|^\([\p{L}_][\p{L}\p{N}_'₀-₉]* : /u.test(f));
    const numeric = plain.every((f) => /\d/.test(f) && /^[\d.\s()+\-−×*/^√%]+$/.test(f));
    if (!typeish && !numeric) for (const k of times) out[k] = "·";
  }
  return out.join("");
}

function mathBody(text, seqs) {
  const escH = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
  const unparen = (s) => (/^\(.*\)$/.test(s) && balanced(s.slice(1, -1)) ? s.slice(1, -1) : s);
  function inner(s) {
    // (↑ stays: display.js draws it faint — a cast, not maths)
    let h = escH(s.replace(/ - /g, " − "));
    // (not a sequence that is itself an argument — SeqLim c 0 is c's limit, 0, not c₀;
    // nor the end of another name — ?h.a 0 isn't a's)
    // (a bracketed index too: a (n + 1) is aₙ₊₁, its brackets gone)
    for (const a of seqs) h = h.replace(new RegExp(`(?<![\\p{L}\\p{N}_'.?])(?<!SeqLim )(?<!TendsTo )${a} (\\([^()]*\\)|[\\p{L}\\p{N}_]+)(?![\\p{L}\\p{N}_'])`, "gu"),
      (_, i) => `${a}<sub>${i.startsWith("(") ? i.slice(1, -1) : i}</sub>`);
    // a / b with simple top and bottom → stacked fraction
    // (letters of any alphabet: 1 / ε stacks too)
    // (spaces around / optional, so card labels like 1/ε stack too)
    // (either may be a cast: 1 / ↑n)
    // (a power is one piece, as Lean reads it: x ^ 2 / 8 is x² over 8, and
    // an exponent is never a top on its own)
    return h.replace(/(?<!\^ ?)((?:↑?[\p{L}\p{N}_]+|\([^()]*\))(?: \^ [\p{L}\p{N}_]+)?) ?\/ ?((?:↑?[\p{L}\p{N}_]+(?:<sub>[\p{L}\p{N}_]+<\/sub>)?|\([^()]*\))(?: \^ [\p{L}\p{N}_]+)?)/gu,
      (_, a, b) => `<span class="frac"><span>${unparen(a)}</span><span>${unparen(b)}</span></span>`);
  }
  // (TendsTo — lim — is drawn by display.js, keeping Lean's characters)
  return inner(text);
}

function balanced(s) {
  let d = 0;
  for (const c of s) {
    if (c === "(") d++;
    else if (c === ")" && --d < 0) return false;
  }
  return d === 0;
}

// ---------- hover help and variable colours ----------
// Plain-English help for the symbols, shown when you hover over them.
// Every tip has the same shape — what it means, then (at least) two examples:
//   what it means
//   Example: <an example, shown as maths>
//   the example read out in words (optional)
//   Example: <another>
//   …
// The examples sit together, indented, under one "Examples" heading.
// In the words, ⟦…⟧ marks maths, shown in yellow like the examples; in an
// example, ‹…› is narration, in white (a card's "becomes" arrow).
// Some of the games' definitions, said plainly (the game's own words, often
// just the formula, come after). `words` are how a story names it: those
// words in a story get the tip too.
const PLAIN_DEFS = {
  IsCauchy: {
    words: /\bCauchy\b/g,
    tip: "Cauchy: the terms bunch up. However small a gap you pick, from some point on any two terms are closer together than that gap. It's a limit without the destination: the terms close in on each other, with no need to say what they close in on. (In ℝ the two come to the same thing: a sequence is Cauchy exactly when it has a limit.)\nExample: aₙ = 1/n\nPast term ⟦N⟧, every term is between ⟦0⟧ and ⟦1/N⟧, so any two are less than ⟦1/N⟧ apart.\nExample: aₙ = (−1)ⁿ\nNot Cauchy: terms ⟦1⟧ and ⟦−1⟧ keep coming, always ⟦2⟧ apart.",
  },
  Monotone: {
    words: /\b[Mm]onoton(?:e|ic)\b/g,
    tip: "Monotone: never goes down. Each term is at least as big as the one before (whenever ⟦n ≤ m⟧, ⟦a_n ≤ a_m⟧). Also called increasing.\nExample: aₙ = 2n\n⟦0, 2, 4, 6, …⟧ only goes up.\nExample: aₙ = 1/n\nNot monotone: from ⟦a₁ = 1⟧ to ⟦a₂ = ½⟧ it goes down.",
  },
  Antitone: {
    words: /\b[Aa]ntitone\b/g,
    tip: "Antitone: never goes up. Each term is at most the one before (whenever ⟦n ≤ m⟧, ⟦a_m ≤ a_n⟧). Also called decreasing: monotone, flipped.\nExample: aₙ = −n\n⟦0, −1, −2, …⟧ only goes down.\nExample: aₙ = 1/n\nNot antitone: in Lean ⟦a₀ = 1/0 = 0⟧, then ⟦a₁ = 1⟧ goes up.",
  },
};
const TIPS = {
  lim: "lim: where a sequence ends up as n grows.\nExample: lim 1/n = 0\nThe terms ⟦1, 0.5, 0.33, 0.25, …⟧ get as close to ⟦0⟧ as you like.\nExample: lim (1 + 1/n) = 1\nThe terms ⟦2, 1.5, 1.33, …⟧ close in on ⟦1⟧.",
  "∀": "∀ means \"for every\".\nExample: ∀ n, n + 0 = n\nFor every ⟦n⟧, ⟦n + 0 = n⟧.\nExample: ∀ x y : ℝ, x + y = y + x\nFor all real numbers ⟦x⟧ and ⟦y⟧, ⟦x + y = y + x⟧.",
  "∃": "∃ means \"there is (at least one)\".\nExample: ∃ n, n + 2 = 5\nThere is at least one ⟦n⟧ such that ⟦n + 2 = 5⟧.\nExample: ∃ x : ℝ, x × x = 2\nThere is a real number whose square is ⟦2⟧ (it's ⟦√2⟧).",
  ":": ": means \"is a\": it says what kind of thing is on its left.\nExample: x : ℕ\n⟦x⟧ is a natural number.\nExample: h : x = 2\n⟦h⟧ is a proof that ⟦x = 2⟧.",
  "ε": "ε (epsilon): a small positive number — \"how close\".\nExample: ε = 0.01\nGet within ⟦0.01⟧.\nExample: ∀ ε > 0, …\nHowever close you're asked to get.",
  "ε in R": "ε here: think of it as infinitely small — so small that ε² counts as 0. It isn't a real number: there's no \"positive\" or \"how close\" here.\nExample: (a + ε)² = a² + 2aε + ε²\nThe ⟦ε²⟧ is dropped: what's left is ⟦a² + 2aε⟧.",
  "→": "→ means \"if … then …\".\nExample: x = 2 → x + 1 = 3\nIf ⟦x⟧ is ⟦2⟧, then ⟦x + 1⟧ is ⟦3⟧.\nExample: n > 5 → n > 3\nIf ⟦n⟧ is bigger than ⟦5⟧, it's bigger than ⟦3⟧.",
  "ℕ → ℝ": "A sequence: a real number for each whole number n.\nExample: aₙ = 1/n\n⟦a₁ = 1⟧, ⟦a₂ = 0.5⟧, ⟦a₃ = 0.33⟧, …\nExample: aₙ = 2n\n⟦a₁ = 2⟧, ⟦a₂ = 4⟧, ⟦a₃ = 6⟧, …",
  "≥": "≥ means \"greater than or equal to\".\nExample: 5 ≥ 3\nExample: 3 ≥ 3\nEqual counts too.\nExample: ∀ n ≥ N\nFor every ⟦n⟧ from ⟦N⟧ on.",
  "≤": "≤ means \"less than or equal to\".\nExample: 2 ≤ 7\nExample: 7 ≤ 7\nEqual counts too.",
  "<": "< means \"less than\".\nExample: 2 < 3\nExample: −1 < 0",
  ">": "> means \"greater than\".\nExample: 3 > 2\nExample: 0 > −1",
  "|": "|x| is the size of x, ignoring its sign.\nExample: |5 − 7| = 2\n⟦5⟧ and ⟦7⟧ are ⟦2⟧ apart.\nExample: |−3| = 3\nThe sign is dropped.",
  "∞": "∞ (infinity): n → ∞ means \"as n grows without end\".\nExample: n = 1, 10, 100, 1000, …\nAnd on forever.\nExample: 1/n → 0 as n → ∞\nAs ⟦n⟧ grows, ⟦1/n⟧ shrinks towards ⟦0⟧.",
  "ℕ": "ℕ: the whole numbers.\nExample: 0, 1, 2, 3, …\nExample: n : ℕ\n⟦n⟧ is a whole number: never negative, never a fraction.",
  "![": "![a, b, c] is a vector written out by its coordinates — Lean's way of writing one.\nExample: ![1, 2, 3] : ℝ³\nThe point ⟦1⟧ along, ⟦2⟧ across, ⟦3⟧ up.\nExample: ![x, y, z] 0 = x\nIts first coordinate: Lean counts from ⟦0⟧.",
  "[ ]": "These square brackets aren't Lean's: the board draws them, faintly, to mark off the function ∂₁, ∂₂, D, ∇·, ∇× or ∇ is given (they take a function, not a number): first the function is differentiated, then the result is taken at the point in round brackets.\nExample: ∂₁[f](x)(y)\nThe slope of ⟦f⟧ along its first input, at ⟦(x, y)⟧ — in Lean, partialX f x y.\nExample: ∇·[F](p)\nThe divergence of ⟦F⟧, at the point ⟦p⟧ — in Lean, divergence F p.",
  "ℝ²": "ℝ²: arrows (or points) in the plane — two real coordinates, x and y. Lean calls it Fin 2 → ℝ: a real number for each of the coordinates 0 and 1.\nExample: ![1, 2] : ℝ²\n⟦1⟧ along, ⟦2⟧ up.\nExample: u 0\nThe first coordinate of ⟦u⟧: Lean counts from ⟦0⟧.",
  "ℝ³": "ℝ³: points (or arrows) in 3D space — three real coordinates, x, y and z. In this game Lean calls it Vec.\nExample: ![1, 2, 3] : ℝ³\nThe point ⟦1⟧ along, ⟦2⟧ across, ⟦3⟧ up.\nExample: p₀\nThe first coordinate of ⟦p⟧: its ⟦x⟧.",
  "ℝ": "ℝ: the real numbers — any point on the number line.\nExample: 1/2, −3, π, √2\nExample: x : ℝ\n⟦x⟧ can be any point on the number line.",
  succ: "succ n: the number after n.\nExample: succ 2 = 3\nThe number after ⟦2⟧ is ⟦3⟧.\nExample: succ 0 = 1",
  mul: "· means times (written × between plain numbers: 2 × 3).\nExample: 2 · x\nTwice ⟦x⟧.\nExample: a · b = b · a\nThe order doesn't matter.",
  "×": "× means times.\nExample: 2 × 3 = 6\nExample: x × 1 = x\nTimes ⟦1⟧ changes nothing.",
  "≠": "≠ means \"is not equal to\".\nExample: 2 ≠ 3\nExample: x ≠ 0\n⟦x⟧ is anything but ⟦0⟧.",
  "∈": "x ∈ A means \"x is in the set A\".\nExample: 2 ∈ {1, 2, 3}\n⟦2⟧ is one of ⟦1, 2, 3⟧.\nExample: 3 ∈ {n | n > 2}\n⟦3⟧ is one of the numbers bigger than ⟦2⟧.",
  "⊆": "A ⊆ B means every element of A is also in B.\nExample: {1, 2} ⊆ {1, 2, 3}\nExample: A ⊆ A\nEvery set is inside itself.",
  "√": "√x is the number that, squared, gives x.\nExample: √9 = 3\nBecause ⟦3 × 3 = 9⟧.\nExample: √2 ≈ 1.414\n⟦1.414 × 1.414⟧ is about ⟦2⟧.",
  "π": "π is the ratio of a circle's circumference to its diameter.\nExample: π ≈ 3.14159\nExample: C = π × d\nA circle's circumference is ⟦π⟧ times its diameter.",
  "∑": "∑ means \"add them all up\".\nExample: ∑ i for i from 1 to 4 = 10\n⟦1 + 2 + 3 + 4 = 10⟧.\nExample: ∑ i² for i from 1 to 3 = 14\n⟦1 + 4 + 9 = 14⟧.",
  "∫": "∫ is an integral: the area under a curve, between the bounds beside it. Two or three together (∫∫, ∫∫∫) add up over an area or a volume.\nExample: ∫ 1 from 0 to 3 = 3\nThe area of a ⟦3⟧ by ⟦1⟧ rectangle.\nExample: ∫ x from 0 to 2 = 2\nThe triangle under ⟦y = x⟧: base ⟦2⟧, height ⟦2⟧.",
  "∂": "∂₁ f is f's partial derivative along its first input: how fast f changes as that input moves, the second held still (∂₂: along its second). It takes the function itself, so its inputs need no names — in Lean, partialX and partialY.\nExample: ∂₁[f](x)(y)\nThe slope of ⟦f⟧ along its first input, at ⟦(x, y)⟧ — in Lean, partialX f x y.",
  "∂/∂": "∂/∂s is a partial derivative: how fast what follows changes as s moves, every other input held still. In Lean, partialX takes the first input, whatever the function calls it, and partialY the second.\nExample: ∂/∂s (s² + t²) = 2s\n⟦t⟧ is held still, so ⟦t²⟧ doesn't change: only ⟦s²⟧ does.\nExample: ∂/∂t (s t) = s\nWith ⟦s⟧ held still, ⟦s t⟧ grows by ⟦s⟧ for each step in ⟦t⟧.",
  "d/dt": "d/dt is the derivative: how fast what follows changes as t moves — the slope of its graph.\nExample: d/dt (t²) = 2t\nAt ⟦t = 3⟧, ⟦t²⟧ is growing ⟦6⟧ times as fast as ⟦t⟧.\nExample: d/dt (sin t) = cos t",
  "|at": "The vertical bar tells us where to evaluate an expression: the values under it go in. In a derivative, we differentiate first and evaluate afterwards.\nExample: d/dt (t²) |ₜ₌₃ = 6\nThe derivative of ⟦t²⟧ is ⟦2t⟧; at ⟦t = 3⟧, that's ⟦6⟧.\nExample: ∂/∂s (s² + t²) |₍ₛ,ₜ₎₌₍ₓ,ₓ₎ = 2x\nDifferentiate first: ⟦2s⟧. Then ⟦s = x⟧ and ⟦t = x⟧ at once: ⟦2x⟧ — not the slope of ⟦x² + x²⟧.\nThe point can be numbers, expressions, or the same variable twice: (s,t)=(x², x+1) works too.",
  D: "D f is the derivative of f: the function giving its slope at each point.\nExample: D sin = cos\nExample: D (x ↦ x²) = x ↦ 2x",
  "↦": "↦ makes a function: x ↦ e is \"the function taking x to e\". With more letters before it, it takes each in turn.\nExample: (x ↦ x²) 3 = 9\nThe function squaring its input, given ⟦3⟧.\nExample: (a b ↦ a + b) 2 5 = 7\nGiven ⟦a = 2⟧ and ⟦b = 5⟧, it gives ⟦2 + 5⟧.",
  dx: "dx closes an integral: it says x is the variable that runs between the bounds. Nested integrals have one for each: dz dy dx.\nExample: ∫ x² dx from 0 to 1 = 1/3\nExample: ∫∫ 1 dy dx over a 2 by 3 rectangle = 6\nThe area of the rectangle.",
  "∇·": "∇·, or divergence, is an operator on functions: given a vector field ⟦F : ℝ³ → ℝ³⟧ (an arrow at every point), it gives back a function ⟦ℝ³ → ℝ⟧: how much ⟦F⟧ spreads out at each point (positive: a source; negative: a sink). ⟦∇·[F](p)⟧ is how much at ⟦p⟧.\nEquivalent to: ⟦∂_x F_0 + ∂_y F_1 + ∂_z F_2⟧\nExample: ∇·[p ↦ p](q) = 3\nPointing straight out everywhere: spreading out at the same rate all over.\nExample: ∇·[p ↦ ![−p₁, p₀, 0]](q) = 0\nA swirl: it turns, but doesn't spread.",
  "∇×": "∇×, or curl, is an operator on functions: given a vector field ⟦F : ℝ³ → ℝ³⟧, it gives back another, ⟦ℝ³ → ℝ³⟧: how ⟦F⟧ swirls round each point, as an axis (the direction) and a rate (the length). ⟦∇×[F](p)⟧ is the swirl at ⟦p⟧.\nExample: ∇×[p ↦ ![−p₁, p₀, 0]](q) = ![0, 0, 2]\nA swirl about the ⟦z⟧ axis, the same at every point ⟦q⟧.\nExample: ∇×[p ↦ p](q) = ![0, 0, 0]\nPointing straight out: no swirl.",
  "∇": "∇, or gradient, is an operator on functions: given ⟦f : ℝ³ → ℝ⟧ (a number at every point), it gives back a vector field, ⟦ℝ³ → ℝ³⟧: at each point, the direction in which ⟦f⟧ grows fastest, as long as its rate of growth. ⟦∇[f](p)⟧ is that arrow at ⟦p⟧.\nEquivalent to: ⟦![∂_x f, ∂_y f, ∂_z f]⟧\nExample: ∇[p ↦ p₀² + p₁² + p₂²](q) = 2 • q\nStraight out from the origin, where the square of the distance grows fastest.\nExample: ∇[p ↦ p₀](q) = ![1, 0, 0]",
  "·": "u · v is the dot product: multiply matching coordinates and add. It's 0 exactly when u and v are at right angles.\nExample: ![1, 2, 3] · ![4, 5, 6] = 32\n⟦4 + 10 + 18⟧.\nExample: ![1, 0, 0] · ![0, 1, 0] = 0\nAt right angles.",
  cross: "u × v is the cross product: a vector at right angles to both u and v (by the right-hand rule), as long as the area of the parallelogram they make.\nExample: ![1, 0, 0] × ![0, 1, 0] = ![0, 0, 1]\nExample: v × u = −(u × v)\nSwapping them turns it round.",
  "‖": "‖v‖ is the length of a vector: √(x² + y² + z²). ‖v‖² is that squared, with no square root.\nExample: ‖![3, 4, 0]‖ = 5\nExample: ‖![1, 1, 0]‖² = 2",
  "•": "c • v scales a vector v by a number c: every coordinate times c.\nExample: 2 • ![1, 0, 3] = ![2, 0, 6]\nExample: −1 • v\n⟦v⟧, turned round.",
  "∉": "x ∉ A means \"x is not in the set A\".\nExample: 4 ∉ {1, 2, 3}",
  "∘": "f ∘ g means \"do g, then f\".\nExample: (f ∘ g) 3 = 8\nWith ⟦g x = x + 1⟧ and ⟦f x = 2x⟧: ⟦g 3 = 4⟧, then ⟦f 4 = 8⟧.\nExample: (g ∘ f) 3 = 7\n⟦f 3 = 6⟧, then ⟦g 6 = 7⟧: the order matters.",
  "⇒": "⇒ means \"implies\": if the left is true, so is the right.\nExample: x = 2 ⇒ x + 1 = 3\nIf ⟦x⟧ is ⟦2⟧, then ⟦x + 1⟧ is ⟦3⟧.\nExample: n > 5 ⇒ n > 3\nIf ⟦n⟧ is bigger than ⟦5⟧, it's bigger than ⟦3⟧.",
  "⇔": "⇔ means \"if and only if\": each side gives the other.\nExample: x + 1 = 3 ⇔ x = 2\nExample: 2x = 6 ⇔ x = 3",
  "⊢": "⊢ separates what you have from what you must prove: facts ⊢ goal.\nExample: h : x = 2 ⊢ x + 1 = 3\nKnowing ⟦x = 2⟧, show ⟦x + 1 = 3⟧.\nExample: ⊢ 2 + 2 = 4\nNo facts needed: just show ⟦2 + 2 = 4⟧.",
  "↑": "↑ turns a number into another kind of number: a cast.\nExample: ↑3\nThe whole number ⟦3⟧, seen as the real number ⟦3.0⟧.\nExample: (↑n : ℝ)\nThe whole number ⟦n⟧, as a real number.",
  "⌊": "⌊x⌋ is the floor of x: round down to a whole number.\nExample: ⌊2.7⌋ = 2\nExample: ⌊−2.7⌋ = −3\nDown means towards ⟦−∞⟧.",
  "⌈": "⌈x⌉ is the ceiling of x: round up to a whole number.\nExample: ⌈2.1⌉ = 3\nExample: ⌈−2.1⌉ = −2\nUp means towards ⟦+∞⟧.",
  max: "max a b is the larger of a and b.\nExample: max 3 7 = 7\nExample: max 5 5 = 5",
  min: "min a b is the smaller of a and b.\nExample: min 3 7 = 3\nExample: min (−1) 4 = −1",
  "∣": "a ∣ b means \"a divides b\": b is a times some whole number k (b = a × k), which may be negative.\nExample: 3 ∣ 12\nBecause ⟦12 = 3 × 4⟧.\nExample: 5 ∣ −15\nBecause ⟦−15 = 5 × (−3)⟧.\nExample: 5 ∤ 12\nNo whole number times ⟦5⟧ is ⟦12⟧.",
  "≡": "≡ means \"is exactly the same as\".\nExample: ■ ≡ h\nOn a card: the goal is exactly the fact ⟦h⟧.\nExample: 17 ≡ 2 (mod 5)\n⟦17⟧ and ⟦2⟧ leave the same remainder on dividing by ⟦5⟧.",
  "ℚ": "ℚ: the rational numbers — fractions of whole numbers.\nExample: 1/2, −3/4, 5\nExample: q : ℚ\n⟦q⟧ is a fraction a/b of integers (b ≠ 0).",
  "ℂ": "ℂ: the complex numbers — a + bi, where i × i = −1.\nExample: 2 + 3i\nExample: z : ℂ\n⟦z⟧ has a real part and an imaginary part.",
  "ℤ": "ℤ: the integers — whole numbers, negative ones too.\nExample: …, −2, −1, 0, 1, 2, …\nExample: n : ℤ\n⟦n⟧ is a whole number, maybe negative.",
  "∧": "∧ means \"and\": both are true.\nExample: 2 < 3 ∧ 3 < 4\n⟦2 < 3⟧, and ⟦3 < 4⟧.\nExample: x > 0 ∧ x < 1\n⟦x⟧ is between ⟦0⟧ and ⟦1⟧.",
  "∨": "∨ means \"or\": at least one is true.\nExample: x = 2 ∨ x = 3\n⟦x⟧ is ⟦2⟧, or ⟦x⟧ is ⟦3⟧.\nExample: n < 0 ∨ n ≥ 0\nAlways true: one of them must be.",
  "¬": "¬ means \"not\".\nExample: ¬ (2 = 3)\n⟦2⟧ isn't ⟦3⟧.\nExample: ¬ (∃ n : ℕ, n < 0)\nThere is no natural number below ⟦0⟧.",
  "↔": "↔ means \"if and only if\": each one gives the other.\nExample: x + 1 = 3 ↔ x = 2\nIf ⟦x + 1 = 3⟧ then ⟦x = 2⟧, and if ⟦x = 2⟧ then ⟦x + 1 = 3⟧.\nExample: ¬¬P ↔ P\n\"Not not ⟦P⟧\" is the same as ⟦P⟧.",
  // (the white arrow on a card's picture: narration, not maths)
  becomes: "This white arrow means \"becomes\": what the card turns the left side into. (A coloured → is maths: \"if … then\".)\nExample: A ∧ B ‹→› A, B\nSplit turns the goal ⟦A ∧ B⟧ into two goals, ⟦A⟧ and ⟦B⟧.\nExample: a = b ‹→› b = a\nTurn around turns ⟦a = b⟧ into ⟦b = a⟧.",
  Nonempty: "Nonempty X means X has at least one element.\nEquivalent to: ⟦∃ x : X, True⟧\nExample: Nonempty ℕ\nThere's at least one natural number.\nExample: Nonempty {x : ℝ // 2 < x ∧ x < 5}\nThere's at least one real number between ⟦2⟧ and ⟦5⟧.",
  ".Nonempty": "S.Nonempty means the set S has at least one element.\nEquivalent to: ⟦∃ x, x ∈ S⟧\nExample: {1, 2}.Nonempty\n⟦1⟧ is in it.\nExample: {x : ℝ | x ^ 2 = 2}.Nonempty\nSome real number squares to ⟦2⟧ (⟦√2⟧ does).",
  Type: "Type means \"a kind of thing\": ℕ, ℝ and Bool are all types. Saying ⟦A : Type⟧ means ⟦A⟧ is some kind of thing — but not which.\nExample: ℕ : Type\nThe natural numbers are a type; ⟦5 : ℕ⟧ is one of its things.\nExample: Ω : Type\nSome kind of thing called ⟦Ω⟧ (points, say). The proof must work whatever it is.\nExample: Point : Type u_1\nThe same; ⟦u_1⟧ is a size level you can ignore.",
  Empty: "Empty: a type with no elements at all — you can never make one. So having one is like having False: from it, anything follows.\nExample: e : Empty ⊢ 0 = 1\nHaving ⟦e⟧ is impossible, so even this follows.\nExample: Nonempty Empty\nFalse: there's nothing in it.",
  // Lean's names for the later worlds' things, said in a line
  ".Adj": "G.Adj u v: a road joins u and v.",
  ".Reachable": "G.Reachable a b: you can get from a to b, one road after another.",
  ".Walk": "G.Walk a b: a route from a to b, as a list of roads.",
  ".degree": "G.degree v: how many roads meet at v.",
  ".edgeFinset": "G.edgeFinset: all the roads of the map. Its .card is how many.",
  ".neighborSet": "G.neighborSet v: the places one road away from v. Its .ncard is how many.",
  ".card": "S.card: how many things are in S.",
  ".ncard": "S.ncard: how many things are in S.",
  SimpleGraph: "SimpleGraph V: a map of places V and roads between them, with no road from a place to itself and at most one road between two places.",
  Dart: "A dart is a road with a direction: one end picked as its start.",
  Option: "Option X: everything in X, plus one extra thing, none.\nExample: some 3, none : Option ℕ",
  none: "none: the one extra thing in Option X.",
  some: "some x: x, seen as a thing in Option X.",
  "Sum.inl": "Sum.inl x: x, from the left-hand X in X ⊕ Y.",
  "Sum.inr": "Sum.inr y: y, from the right-hand Y in X ⊕ Y.",
  "⊕": "X ⊕ Y: a thing from X or a thing from Y, labelled with which (Sum.inl or Sum.inr).",
  "Nat.pair": "Nat.pair a b: one whole number standing for the pair (a, b), counting round the squares.",
  "Nat.unpair": "Nat.unpair n: the pair Nat.pair turned into n, got back.",
  Matrix: "Matrix: a grid of numbers. !![a, b; c, d] has rows a, b and c, d.",
  Bool: "Bool: true or false.",
};
// (the names above that are words: matched in the maths as words)
const NOTATION_WORDS = ["SimpleGraph", "Dart", "Option", "none", "some", "Sum.inl", "Sum.inr", "Nat.pair", "Nat.unpair", "Matrix", "Bool"];
const NOTATION_FIELDS = [".Adj", ".Reachable", ".Walk", ".degree", ".edgeFinset", ".neighborSet", ".card", ".ncard"];

// Every variable is one colour (--var in style.css), told apart by its
// letter as in printed maths: colour is kept for meaning (the goal, ∧, the
// card kinds). To follow ε from ∀ ε > 0 to the ε you introduced, hover it:
// each ε on the board lights up (see game.js). data-v names the variable.

// Add hover tips to symbols and colour to variables, in the text parts of
// some HTML (never inside tags). A variable is a single letter, perhaps
// with a subscript or prime: ε, N, N₁, n, a, x'.
const attr = (s) => s.replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
// In prose (card explanations), "a", "A" and "I" are words, not variables.
// While a goal or fact is drawn with Lean's table of its pieces (see
// lean/GameGoals.lean), each variable and number gets its type as a tip:
// a : A — and, when A is itself on the board (A : Type), that too. The nth
// time a name is drawn takes the nth piece with that text.
let typeOfToken = null;
function startTypes(table, hyps) {
  typeOfToken = null;
  if (!table?.pieces) return;
  // (one per place: the outermost — a ℝ numeral 2 also has a ℕ literal inside)
  const at = new Map();
  for (const p of table.pieces) if (p.type) at.set(`${p.s}:${p.e}`, p);
  const byToken = {};
  for (const p of [...at.values()].sort((a, b) => a.s - b.s)) {
    const t = table.text.slice(p.s, p.e);
    if (/^(?:\p{L}[₀-₉0-9']*|\d+(?:\.\d+)?)$/u.test(t)) (byToken[t] ??= []).push(p.type);
  }
  const known = Object.fromEntries((hyps ?? []).flatMap((h) => h.names.map((n) => [n, h.type])));
  const seen = {};
  typeOfToken = (tok) => {
    const list = byToken[tok];
    if (!list) return null;
    const ty = list[Math.min((seen[tok] = (seen[tok] ?? -1) + 1), list.length - 1)];
    return `⟦${tok} : ${niceType(ty)}⟧` + (known[ty] ? `\n⟦${ty} : ${known[ty]}⟧` : "");
  };
}
const stopTypes = () => { typeOfToken = null; };

// The names of the objects on the board (a : ℕ, xs : List ℕ): set as the
// board is drawn, so a longer name (xs) is styled as a variable like a is.
let objectNames = new Set();
// An italic letter's ink reaches past its box: f's tail out over the
// letter before, its top into the bracket after. CSS lays text out by the
// box (the advance), never the ink, so measure the ink once (canvas gives
// its true bounds) and give each variable just that much room, in em.
// Keyed on a name's first letter (room before) and last (room after).
async function fitInk() {
  const probe = document.createElement("span");
  probe.className = "var";
  probe.style.cssText = "position:absolute;visibility:hidden";
  probe.textContent = "f";
  document.body.append(probe);
  const cs = getComputedStyle(probe);
  const font = `${cs.fontStyle} ${cs.fontWeight} 100px ${cs.fontFamily}`;
  probe.remove();
  const letters = [..."abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZαβγδεζηθικλμνξπρστυφχψω"];
  // (the font itself, loaded first: measured too soon, a canvas measures a
  // stand-in instead — and fonts.ready waits only for fonts already asked for)
  await document.fonts?.load(font, letters.join("")).catch(() => {});
  const ctx = document.createElement("canvas").getContext("2d");
  ctx.font = font;
  // (plus a hairline, so ink that reaches over doesn't quite touch)
  const q = (c) => CSS.escape(c), em = (px) => ((px + 2) / 100).toFixed(3);
  const rules = letters.flatMap((c) => {
    const m = ctx.measureText(c);
    const after = m.actualBoundingBoxRight - m.width, before = m.actualBoundingBoxLeft;
    return [after > 1 ? `.var[data-v$="${q(c)}"] { padding-right: ${em(after)}em; }` : "",
      before > 1 ? `.var[data-v^="${q(c)}"] { padding-left: ${em(before)}em; }` : ""];
  }).filter(Boolean);
  const style = document.createElement("style");
  style.id = "inkFit";
  style.textContent = rules.join("\n");
  document.head.append(style);
}
// (the board's functions, f : ℕ → ℕ: drawn applied as f(3), not Lean's f 3)
let funNames = new Set();
// Vectors are bold, as in print (v, F): a name whose type is a vector —
// Vec, Fin 3 → ℝ, a field (Vec → Vec), a curve (ℝ → Vec) — or an element of
// a type with a VectorSpace / Module on it (v : V). Set by game.js as the
// board is drawn; a bound one (∀ p : Vec) is known from Lean's table.
let vecNames = new Set(), vecTypes = new Set();
const VEC_TYPE = /^(?:(?:VectorCalculus\.)?(?:Vec|Field)|ℝ³|Fin \d+ → ℝ|EuclideanSpace ℝ \(Fin \d+\)|.+ → (?:(?:VectorCalculus\.)?Vec|ℝ³))$/;
// (a type said in words — a tip, the brace's label — with Vec as ℝ³, as drawn)
// (Lean's Fin (Nat.succ 2) — how ![x, y, z] counts its entries, one more
// than 2 — is Fin 3; and Fin 3 → ℝ, three real coordinates, is ℝ³)
const SUP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
const niceType = (t) => t.replace(/Fin \(Nat\.succ (\d+)\)/g, (_, n) => `Fin ${+n + 1}`)
  .replace(/(?<![\w.'])(?:VectorCalculus\.)?Vec(?![\w'.])/g, "ℝ³")
  .replace(/^Fin (\d+) → ℝ$|\(Fin (\d+) → ℝ\)/g, (_, a, b) => "ℝ" + [...(a ?? b)].map((d) => SUP[d]).join(""));
const isVecType = (ty) => VEC_TYPE.test(ty.trim()) || vecTypes.has(ty.trim());
// The game's definitions, by the name the maths shows (dot, Real.cos):
// what each is, as a tip on its name. Set by game.js when a level loads.
const defDocs = new Map();
const CONN = { "↔": "c-iff", "→": "c-imp", "∨": "c-or", "∧": "c-and" };
function decorate(html, tips, prose = false) {
  // (the connectives are spaced by how loosely they bind: ↔ widest)
  const tip = (sym, key = sym) => tips ? `<span class="sym${CONN[sym] ? ` conn ${CONN[sym]}` : ""}" data-tip="${attr(TIPS[key])}">${sym}</span>` : sym;
  // One pass over each text part, so nothing already decorated is touched again.
  const base = new RegExp(`(?<![\\p{L}\\p{N}_'.])(?:${NOTATION_WORDS.map(reEsc).join("|")})(?![\\p{L}\\p{N}_'.])|(?:${NOTATION_FIELDS.map(reEsc).join("|")})(?![\\p{L}\\p{N}_'])|`
    + /(?<![\p{L}\p{N}_'.])Nonempty(?![\p{L}\p{N}_'])|\.Nonempty(?![\p{L}\p{N}_'])|(?<![\p{L}\p{N}_'.])Empty(?![\p{L}\p{N}_'])|(?<![\p{L}\p{N}_'.])Type(?![\p{L}\p{N}_'])|ℕ → ℝ|succ(?=\s)|\b(?:max|min)(?=\s)| → | · | : | = |&lt;|&gt;|(?<![\p{L}\p{N}_'.])\d+(?:\.\d+)?(?![\p{L}\p{N}_'])|[∀∃∞≥≤|∣≡∧∨¬↔≠∈∉⊆√π∑∫∘•⇒⇔⊢↑⌊⌋⌈⌉⊕]|(?<![\p{L}\p{N}_'⬝])\p{L}[₀-₉0-9']*(?![\p{L}\p{N}_'])/u.source, "gu"); // (not the ᵥ of ⬝ᵥ)
  // (and the board's objects with longer names, xs : List ℕ: variables too)
  const longer = [...objectNames].filter((n) => n.length > 1).map(reEsc).join("|");
  const defs = tips && !prose ? [...defDocs.keys()].sort((a, b) => b.length - a.length).map(reEsc).join("|") : "";
  const re = longer || defs ? new RegExp((defs ? `(?<![\\p{L}\\p{N}_'.])(?:${defs})(?![\\p{L}\\p{N}_'.])|` : "")
    + (longer ? `(?<![\\p{L}\\p{N}_'.])(?:${longer})(?![\\p{L}\\p{N}_'])|` : "") + base.source, "gu") : base;
  // (the text as a whole, to tell a bound variable — the x of ∀ x, …, ∑ k,
  // fun s t => — from one of the proof's own: each part's place in it, and
  // HTML's &gt; as long as it was, so the places hold)
  const parts = html.split(/(<[^>]*>)/), from = [];
  let flat = "";
  parts.forEach((p, i) => { from[i] = flat.length; if (!(i % 2)) flat += p; });
  flat = flat.replace(/&(gt|lt|amp);/g, (e, n) => ({ gt: ">", lt: "<", amp: "&" })[n].padEnd(e.length));
  const binds = /[∀∃∑∏]|fun |λ/.test(flat);
  return parts.map((part, i) => {
    if (i % 2) return part; // a tag
    return part.replace(re, (m, ...rest) => {
      const at = rest[rest.length - 2], whole = rest[rest.length - 1];
      // a definition of the game's (not a name on the board: that's a variable)
      const def = defDocs.get(m);
      if (def && !objectNames.has(m)) return `<span class="def sym" data-def="${attr(def.name)}" data-tip="${attr(def.doc)}">${m}</span>`;
      // a number: its type, when Lean's table says (2 : ℝ)
      if (/^\d/.test(m)) {
        const ty = tips && typeOfToken?.(m);
        return ty ? `<span class="sym" data-tip="${attr(ty)}">${m}</span>` : m;
      }
      // ("some" and "none" are words in prose)
      if (NOTATION_WORDS.includes(m) || NOTATION_FIELDS.includes(m)) return prose && /^[a-z]/.test(m) ? m : tip(m);
      if (m === "Nonempty" || m === ".Nonempty" || m === "Empty" || m === "Type") return tip(m);
      if (m === "ℕ → ℝ") return tip(m);
      if (m === "succ") return tip(m);
      if (m === " → ") return ` ${tip("→")} `;
      // (the space before it held to it: a line may break after a ·, not before)
      if (m === " · ") return `<span class="mul-glue"> ${tips ? tip("·", "mul").replace('class="sym', 'class="sym mul-dot') : '<span class="mul-dot">·</span>'}</span> `;
      if (m === " : ") return ` ${tip(":")} `;
      if (m === " = ") return ' <span class="eq">=</span> '; // so rfl & co. can light it up
      if (m === "&lt;") return tip(m, "<");
      if (m === "&gt;") return tip(m, ">");
      if ("∀∃∞≥≤|∣≡∧∨¬↔≠∈∉⊆√π∑∫∘•⇒⇔⊢↑⊕".includes(m)) return tip(m);
      if (m === "⌊" || m === "⌋") return tip(m, "⌊");
      if (m === "⌈" || m === "⌉") return tip(m, "⌈");
      if (m === "max" || m === "min") return tip(m);
      if ("ℕℝℤℚℂ".includes(m)) return tip(m);
      // ("a", "A" and "I" are words in prose — unless maths is right next
      // to them: the A in "goals of form A → B" is a variable. A ∀, ∃ or ¬
      // after it doesn't count: no variable comes just before one, but the
      // word does: "a ∀ fact".)
      const nextTo = /[→↔∧∨¬∀∃=≠<>≤≥∈∉⊆∣:]|&[lg]t;/u, after = /[→↔∧∨=≠<>≤≥∈∉⊆∣:]|&[lg]t;/u;
      if (prose && (m === "a" || m === "A" || m === "I")
        && !nextTo.test(whole.slice(Math.max(0, at - 5), at).trimEnd().slice(-4))
        && !after.test(whole.slice(at + m.length).trimStart().slice(0, 4))) return m;
      // a variable: the variable colour, and its type as a tip when Lean's table
      // says (for ε, what ε means too)
      const ty = tips ? typeOfToken?.(m) : null;
      const tyIs = ty?.match(/^⟦[^⟧]*? : ([^⟧]*)⟧/)?.[1];
      // (Laws World's ε, in R, has its own: infinitely small, not "how close")
      const say = [ty, m === "ε" && tips ? TIPS[tyIs === "R" ? "ε in R" : "ε"] : null].filter(Boolean).join("\n");
      const t = say ? ` data-tip="${attr(say)}"` : "";
      const vec = tyIs ? isVecType(tyIs) : vecNames.has(m);
      const bound = binds && !prose && boundAt(flat, from[i] + at).includes(m);
      return `<span class="var${vec ? " vec" : ""}${bound ? " bound" : ""}${t ? " sym" : ""}" data-v="${attr(m)}"${t}>${m}</span>`;
    });
  }).join("");
}

// ---------- cards for imported games (lean4game) ----------
// An imported level deals the tactics its game has unlocked. Each becomes a
// card here: friendly title and art, the game's own explanation, and its
// options worked out from the board. A move is { card: tactic, args }: the
// server runs `tactic args` (after checking args is a plain expression).
const IMPORTED = {
  // args: "none" (never takes any), "optional", or "required" (default optional)
  // text: what the card says, short (the game's own words are under Inspect)
  // plain: what it does, in plain words, at the top of Inspect (above the
  //   game's own words, which are Lean's): paragraphs, and examples as
  //   { head, rows } (see plainHTML)
  use: { title: "Witness", text: "Name the value that makes the ∃ true.", art: "‹Choose› k ‹for› ∃ k", kind: "power", args: "required" },
  refine: { title: "Fill in", text: "Fill in some parts now, the rest later.", art: "⟨?_, ?_⟩", kind: "power", args: "required" },
  // (our own card: cancel the same thing on both sides)
  cancel: { title: "Cancel", art: "x + 1 = y + 1 ‹→› x = y", kind: "mirror", args: "none", smaller: true },
  rw: { title: "Rewrite", text: "Replace something with what it equals.", art: "▲ ⇄ ●", kind: "swap", args: "required" },
  rewrite: { title: "Rewrite", text: "Replace something with what it equals.", art: "▲ ⇄ ●", kind: "swap", args: "required" },
  rwa: { title: "Rewrite & match", text: "Rewrite, then finish with a fact.", art: "▲ ⇄ ● ✓", kind: "swap", args: "required" },
  nth_rewrite: { title: "Rewrite one", text: "Rewrite just one occurrence.", art: "2 [h]", kind: "swap", args: "required" },
  exact: { title: "Match", text: "Finish with something that is exactly the goal.", art: "■ ≡ h", kind: "finish", args: "required" },
  exact_mod_cast: { title: "Match (casts)", text: "Finish exactly, looking past casts.", art: "↑a ≡ a", kind: "finish", args: "required" },
  apply: { title: "Work back", text: "Prove Q by proving P instead, using a fact P → Q.", art: "‹Prove› Q ‹by› P", kind: "split", args: "required",
    plain: [
      "Given a fact h : P → Q and a goal ⊢ Q, apply h changes the goal to ⊢ P.",
      "You can also apply it to another fact h₂ : P: apply h at h₂ changes that fact to h₂ : Q.",
      { head: ["apply", "to", "gives"], rows: [
        ["h : P → Q", "⊢ Q", "⊢ P"],
        ["h : P → Q → R", "⊢ R", ["⊢ P", "⊢ Q"]],
        ["h : P → Q", "h₂ : P", "h₂ : Q"],
        ["le_of_lt : a < b → a ≤ b", "⊢ x ≤ 5", "⊢ x < 5"],
      ] },
    ] },
  obtain: { title: "Unpack", text: "Unpack a fact into its parts.", art: "⟨k, hk⟩ := h", kind: "power", args: "required" },
  rcases: { title: "Unpack", text: "Unpack a fact into its parts or cases.", art: "⟨a, b⟩ | c", kind: "power", args: "required" },
  cases: { title: "Cases", text: "Split a fact into its cases.", art: "A ∨ B ‹→› A | B", kind: "power", args: "required" },
  "cases'": { title: "Cases", text: "Split a fact into its cases.", art: "A ∨ B ‹→› A | B", kind: "power", args: "required" },
  unfold: { title: "Look inside", text: "Replace a definition by what it means.", art: "≡ ‹→› ∣", kind: "mirror", args: "required" },
  have: { title: "Claim", text: "State a fact to prove on the way.", art: "have h : …", kind: "split", args: "required" },
  suffices: { title: "Enough to show", text: "Say what's enough to prove instead.", art: "B → A ⊢ B", kind: "split", args: "required" },
  show: { title: "Restate", text: "Restate the goal in an equal form.", art: "⊢ A ≡ A'", kind: "mirror", args: "required" },
  change: { title: "Restate", text: "Restate the goal in an equal form.", art: "⊢ A ≡ A'", kind: "mirror", args: "required" },
  let: { title: "Name it", text: "Give a value a name.", art: "x := …", kind: "split", args: "required" },
  set: { title: "Name it", text: "Give a value a name.", art: "x := …", kind: "split", args: "required" },
  specialize: { title: "Plug in", text: "Plug values into a ∀ fact.", art: "‹Plug› 3 ‹into› ∀ x", kind: "power", args: "required" },
  by_cases: { title: "Either way", text: "Split: either it's true, or it isn't.", art: "P ∨ ¬P", kind: "power", args: "required" },
  by_contra: { title: "Suppose not", text: "Assume the opposite, and reach False.", art: "¬P ⊢ False", kind: "power" },
  contrapose: { title: "Contrapose", text: "Prove ¬B → ¬A instead.", art: "¬B → ¬A", kind: "mirror" },
  push_neg: { title: "Push ¬ in", text: "Move ¬ inwards: ¬∀ becomes ∃¬.", art: "¬∀ ‹→› ∃¬", kind: "mirror" },
  // (push Not, as the Robo game has it: the same move)
  push: { title: "Push ¬ in", text: "Move ¬ inwards: ¬∀ becomes ∃¬.", art: "¬∀ ‹→› ∃¬", kind: "mirror" },
  choose: { title: "Choose", text: "Turn ∀ … ∃ into a function.", art: "∀ ∃ ‹→› f", kind: "power", args: "required" },
  subst: { title: "Substitute", text: "Replace a variable by what it equals.", art: "x = 3 ‹⟹› 3", kind: "swap", args: "required" },
  revert: { title: "Put back", text: "Put a fact back into the goal.", art: "h ⊢ ‹→› (h → ⊢)", kind: "mirror", args: "required" },
  trans: { title: "Via", text: "Go through a middle step.", art: "a = b = c", kind: "split", args: "required" },
  apply_fun: { title: "Apply to both", text: "Apply a function to both sides.", art: "f a = f b", kind: "mirror", args: "required" },
  constructor: { title: "Split", text: "Split the goal into its parts.", art: "A ∧ B ‹→› A, B", kind: "split", args: "none" },
  split_ands: { title: "Split all", text: "Split every ∧ in the goal.", art: "A ∧ B ∧ C", kind: "split", args: "none" },
  left: { title: "Left", text: "Prove the left side of an ∨.", art: "A ∨ B ‹→› A", kind: "split", args: "none" },
  right: { title: "Right", text: "Prove the right side of an ∨.", art: "A ∨ B ‹→› B", kind: "split", args: "none" },
  exfalso: { title: "Aim for False", text: "Aim to prove False instead.", art: "⊢ False", kind: "mirror", args: "none" },
  intro: { title: "Take any", text: "Take any x, or assume the if.", art: ["‹Take any› x ‹from› ∀ x", "‹Assume› P ‹in› P → Q"], kind: "power" },
  rintro: { title: "Take apart", text: "Take any, unpacking as you go.", art: "⟨x, hx⟩", kind: "power" },
  ext: { title: "Point by point", text: "Equal when equal at every point.", art: "∀ x, x ∈ A ↔ x ∈ B", kind: "mirror" },
  funext: { title: "Point by point", text: "Equal when equal at every point.", art: "∀ x, f x = g x", kind: "mirror" },
  induction: { title: "Induction", text: "Prove it for 0, then from n to n + 1.", art: "0 … n ‹→› n+1", kind: "power", args: "required" },
  "induction'": { title: "Induction", text: "Prove it for 0, then from n to n + 1.", art: "0 … n ‹→› n+1", kind: "power", args: "required" },
  symm: { title: "Turn around", text: "Swap the two sides.", art: "a = b ‹→› b = a", kind: "mirror" },
  ring: { title: "Algebra", text: "Prove an algebra identity.", art: "(a+b)² = …", kind: "finish", args: "none" },
  ring_nf: { title: "Tidy algebra", text: "Tidy algebra into a standard form.", art: "(a+b)² ‹→› …", kind: "mirror" },
  field_simp: { title: "Clear fractions", text: "Clear the fractions.", art: "a/b = c ‹→› a = bc", kind: "mirror" },
  rfl: { title: "Same", text: "Both sides are the same.", art: "■ = ■", kind: "finish", args: "none" },
  assumption: { title: "Already know", text: "The goal is already one of your facts.", art: "h ⊢ h", kind: "finish", args: "none" },
  contradiction: { title: "Contradiction", text: "Clashing facts finish anything.", art: "P, ¬P ⊢ …", kind: "finish", args: "none" },
  trivial: { title: "Trivial", text: "Finish something plainly true.", art: "⊢ True", kind: "finish", args: "none" },
  decide: { title: "Check it", text: "Works out if a concrete statement is true.", art: "2 + 2 = 4 ✓", kind: "finish", args: "none" },
  // (a few of the many things it knows, so it doesn't look like a one-trick card)
  tauto: { title: "Logic", text: "True by logic alone.", art: ["¬¬P ↔ P", "P ∨ ¬P ↔ True"], kind: "finish", args: "none" },
  simp: { title: "Simplify", text: "Simplify with rules Lean knows.", art: "x + 0 ‹→› x", kind: "mirror" },
  simp_all: { title: "Simplify all", text: "Simplify everything, facts too.", art: "x + 0 ‹→› x", kind: "mirror" },
  simpa: { title: "Simplify & match", text: "Simplify, then finish.", art: "x + 0 ≡ h", kind: "finish" },
  linarith: { title: "Add up", text: "Add up inequalities.", art: "a < b, b < c", kind: "finish" },
  norm_num: { title: "Calculate", text: "Does the arithmetic, on any kind of number.", art: "2 + 2 = 4", kind: "finish" },
  omega: { title: "Integers", text: "Whole-number arithmetic.", art: "x + 1 > x", kind: "finish", args: "none" },
  positivity: { title: "Positive", text: "Show something is positive.", art: "0 < x²+1", kind: "finish", args: "none" },
  bound: { title: "Bound", text: "Prove an inequality bound.", art: "a ≤ b", kind: "finish", args: "none" },
  grind: { title: "Grind", text: "Try lots of reasoning at once.", art: "⚙", kind: "finish" },
  norm_cast: { title: "Tidy casts", text: "Tidy away casts.", art: "↑a + ↑b", kind: "mirror" },
  push_cast: { title: "Push casts", text: "Push casts inwards.", art: "↑(a + b)", kind: "mirror" },
  split_ifs: { title: "Split ifs", text: "Split on each if.", art: "if c then …", kind: "power" },
};

// Fresh names that don't clash with anything on the board: k, k1, k2, ...
function freshNames(goal, bases) {
  const taken = new Set(goal.hyps.flatMap((h) => h.names));
  return bases.map((b) => {
    let n = b, i = 1;
    while (taken.has(n)) n = b + i++;
    taken.add(n);
    return n;
  });
}

// Knights and Knaves: the islanders the board talks about — A in A.isKnight,
// A ∈ Knave, A said …, {A, B, C} — or has (x : Inhabitant), in order met.
function islanders(goal) {
  const found = new Set();
  const words = (t) => {
    for (const m of t.matchAll(/([\p{L}][\w']*)\s*(?:\.isKn(?:ight|ave)\b|[∈∉]\s*Kn(?:ight|ave)\b|\bsaid\b)/gu)) found.add(m[1]);
    for (const m of t.matchAll(/Kn(?:ight|ave)\s*=\s*\{([^}]*)\}/gu)) m[1].split(",").forEach((p) => found.add(p.trim()));
  };
  const own = new Set(goal.hyps.flatMap((h) => h.names));
  goal.hyps.forEach((h) => /^(Inhabitant'?|Islander)$/.test(h.type.trim()) && h.names.forEach((n) => found.add(n)));
  // (not one bound inside a statement: the x of ∀ x, … or {x | …} isn't on the island)
  const bound = new Set();
  // (the facts first: A, B, C in the order they speak — then the goal)
  for (const t of [...goal.hyps.map((h) => h.type), goal.target]) {
    words(t);
    for (const m of t.matchAll(/[∀∃λ]\s*([^,:]+?)\s*[,:]|\{\s*([\w']+)\s*\||\bfun\s+([\w' ]+?)\s*(?:=>|↦)/gu))
      (m[1] ?? m[2] ?? m[3]).replace(/[()]/g, " ").split(/\s+/).filter(Boolean).forEach((v) => own.has(v) || bound.add(v));
  }
  return [...found].filter((p) => /^[\p{L}][\w']*$/u.test(p) && !["Knight", "Knave"].includes(p) && !bound.has(p));
}

// A statement's outermost connective, brackets respected: "(A ∧ B) ∨ A" is
// an or, not an and. One of "↔", "→", "∨", "∧", "∃", "∣", or null.
function topConnective(type) {
  const t = type.trim();
  if (/^∃/.test(t)) return "∃";
  let depth = 0;
  const found = new Set();
  for (const ch of t) {
    if ("([{⟨".includes(ch)) depth++;
    else if (")]}⟩".includes(ch)) depth--;
    else if (depth === 0 && "↔→∨∧∣".includes(ch)) found.add(ch);
  }
  // (loosest first: ↔ binds least tightly, then →, ∨, ∧)
  for (const c of ["↔", "→", "∨", "∧", "∣"]) if (found.has(c)) return c;
  return null;
}

// k and hk, or k1 and hk1, …: the first pair with both names free.
function freshPair(goal) {
  const taken = new Set(goal.hyps.flatMap((h) => h.names));
  for (let i = 0; ; i++) {
    const k = i ? `k${i}` : "k";
    if (!taken.has(k) && !taken.has(`h${k}`)) return [k, `h${k}`];
  }
}

// A theorem's variables: "{α : Type} (s t : Finset α) (h : …) : …" → α s t h.
function binderNames(statement) {
  const head = splitStatement(statement)[0];
  return [...head.matchAll(/[({[]\s*([^(){}[\]:]+?)\s*:/g)].flatMap((m) => m[1].split(/\s+/)).filter(Boolean);
}
// Does it take a proof as an explicit argument — (h : ¬p), (hab : a ≤ b)?
function needsProof(statement) {
  return explicitArgs(statement).some((a) => a.proof);
}
// A theorem's brackets are optional when matching (d ∣ (a * b) is shown
// d ∣ a * b) — except a function's argument: f (g x) is not f g x. Those
// are marked (\u0001 … \u0002) so they're kept.
function markApplied(s) {
  const out = [...s], stack = [];
  for (let i = 0; i < out.length; i++) {
    if (out[i] === "(") stack.push(/[\wα-ωₐ-ₜ'.)]\s*$/.test(out.slice(0, i).join("")) ? i : -1);
    else if (out[i] === ")") { const j = stack.pop(); if (j !== undefined && j >= 0) { out[j] = "\u0001"; out[i] = "\u0002"; } }
  }
  return out.join("");
}
const keepApplied = (re) => re.replace(/\u0001/g, "\\(").replace(/\u0002/g, "\\)");
// One term, for a variable to match: a word, or something in brackets (two
// deep: ↑(#({i ∈ I | Even i}))), perhaps with ↑ or ¬ in front.
const ONE_TERM = "([↑¬]*(?:\\((?:[^()]|\\([^()]*\\))*\\)|\\{[^{}]*\\}|[^\\s(){}]+))";
// What a variable can stand for: a whole term — not a bare symbol (¬, ∃),
// not half a bracket, and not a fragment of a binder ("f, Surjective",
// "∃ f", "x =>"). Whole ones are fine: ∃ f, Surjective f; ∏ a ∈ A, a.
function isTerm(v) {
  const t = v.trim();
  if (!/[\p{L}\p{N}]/u.test(t) || !balanced(t)) return false;
  let depth = 0, top = "";
  for (const c of t) {
    if ("([{⟨".includes(c)) { if (!depth) top += "□"; depth++; }
    else if (")]}⟩".includes(c)) depth--;
    else if (!depth) top += c;
  }
  // (| is fine: |x| is a term; ∣ is "divides")
  if (/^\s*(?:[,=<>≤≥≠+×*/^∧∨→↔∣∈∉⊆:;.]|=>)/u.test(top)) return false;
  if (/(?:[,=<>≤≥≠+\-×*/^∧∨→↔∣∈∉⊆:¬∃∀∑∏λ]|=>)\s*$/u.test(top)) return false;
  // each binder at the top has its comma (or =>) after it, and each comma a binder before it
  const binder = /∃!?|∀|∑|∏|λ|\bfun\b/gu;
  const firstBinder = top.search(binder), firstComma = top.search(/,|=>/);
  if (firstComma >= 0 && (firstBinder < 0 || firstBinder > firstComma)) return false;
  if (firstBinder >= 0 && firstComma < firstBinder) return false;
  return true;
}

// Where `side` (a theorem's side, its variables standing for anything)
// appears in `text`: { text: what it matched, fill(other side) }, or null.
function matchPattern(side, vars, text, full = false) {
  const s = markApplied(unparen(side));
  if (vars.includes(s)) return null;  // (a lone variable matches anything)
  const build = (any) => {
    const order = [];
    const re = s.split(/([\wα-ωₐ-ₜ'.]+)/).map((tok) => {
      // (a theorem's own brackets may not be on the board: d ∣ (a * b) is
      // shown d ∣ a * b — so they're optional)
      if (!vars.includes(tok)) return keepApplied(reEsc(tok).replace(/\s+/g, "\\s*").replace(/\\([()])/g, "\\$1?"));
      if (order.includes(tok)) return `\\${order.indexOf(tok) + 1}`;
      order.push(tok);
      return any;
    }).join("");
    return [re, order];
  };
  // First as a whole (sub)expression — between brackets or the ends, a
  // variable taking all it can (A ∈ Knight or False: p is A ∈ Knight) —
  // else anywhere, a variable taking one term.
  // (a variable is a whole term at its place: in 0 ≤ b, b isn't
  // "y ∧ y ≤ x" — ∧ binds less tightly than ≤)
  const op = topOp(s);
  // (what's inside a ∑ or ∃ — ∑ x ∈ Icc 0 d, ↑x — is the binder's own)
  const before = (v) => { let d = 0, i = 0; for (const c of v) { if ("([{⟨".includes(c)) d++; else if (")]}⟩".includes(c)) d--; else if (!d && /[∑∏∃∀λ]/u.test(c)) break; i += c.length; } return v.slice(0, i); };
  const whole = (vals) => !op || !vals.some((v) => { const o = unparen(v) === v.trim() ? topOp(before(v)) : null; return o && PREC[o] <= PREC[op]; });
  // Where a whole match may start and end: the ends, inside brackets, or
  // next to an operator that binds less tightly (succ (a + b) in
  // "succ (a + b) = c"; a + b in "a + b ≤ c").
  const looser = Object.keys(PREC).filter((o) => !op || PREC[o] < PREC[op]).map(reEsc).join("|");
  let m = null, order;
  try {
    // (a run of words and bracketed groups: surfaceNormal (fun s t => …) u v)
    // (a binder up to its comma is one piece: ∑ x ∈ Icc 0 d, — so a match
    // never stops halfway, at ∑ x)
    const [w, o1] = build("((?:\\((?:[^()]|\\([^()]*\\))*\\)|\\{[^{}]*\\}|[∑∏∃∀](?:[^,()]|\\([^()]*\\))*,|[^(){}∑∏∃∀])+?)");
    order = o1;
    // (the first place that's really it: in p ∣ p × q, a × b isn't
    // "p ∣ p" × q — so on to the next start; and never half a bracket:
    // 2 * (x + 1, h ∘ k) 3)
    // (a value with a ∃/∀ of its own runs to the end of its scope: so it
    // must end the match, and the match its bracket or the text — not
    // "∃ k : ℕ, x" taken from ∃ k : ℕ, x + 1 = …)
    const binds = (v) => { let d = 0; for (const c of v) { if ("([{⟨".includes(c)) d++; else if (")]}⟩".includes(c)) d--; else if (!d && /[∃∀∑∏λ]/u.test(c)) return true; } return /(?:^|\s)fun\s/.test(v); };
    const scoped = (x) => order.every((v, i) => !binds(x[i + 1]) || (x[0].trimEnd().endsWith(x[i + 1].trimEnd())
      && /^\s*(?:$|\))/.test(t.slice(x.index + x[0].length))));
    const ok = (x) => x && whole(order.map((v, i) => x[i + 1])) && balanced(x[0]) && order.every((v, i) => isTerm(x[i + 1])) && scoped(x);
    const t = text.trim();
    if (full) { m = new RegExp(`^${w}$`).exec(t); if (!ok(m)) m = null; }
    else {
      // (each start tried with the variables as short as they'll go, then
      // as long: a + b in x + y + z is x + y and z, as Lean groups it)
      // (or just after a ∃'s comma: the x + 1 = … of ∃ k, x + 1 = …)
      const at = (pat) => new RegExp(`(?:^|(?<=\\()|(?<=,\\s)|(?<=(?:^|\\s)(?:${looser})\\s))${pat}(?=$|\\)|\\s(?:${looser})(?:\\s|$))`, "y");
      const rxs = [at(w), at(w.replaceAll(")+?)", ")+)"))];
      for (let i = 0; i < t.length && !m; i++) for (const rx of rxs) { rx.lastIndex = i; const x = rx.exec(t); if (!m && ok(x)) m = x; }
    }
    if (!m && !full) {
      const [part, o2] = build(ONE_TERM);
      m = new RegExp(`(?<![\\w'])${part}(?![\\w'])`).exec(text);
      order = o2;
      if (m && !balanced(m[0])) m = null;
    }
  } catch { return null; }
  if (!m || !order.every((v, i) => isTerm(m[i + 1]))) return null;
  const val = Object.fromEntries(order.map((v, i) => [v, m[i + 1]]));
  return { text: m[0], val, fill: (other) => fillIn(other, val) };
}
// Every place `side` appears in `text` as a real sub-expression — not
// b + c inside a + b + c (that's (a + b) + c) — each with what its
// variables are there: [{ text, val }].
const PREC = { "^": 5, "*": 4, "×": 4, "/": 4, "•": 4, "+": 3, "-": 3, "=": 2, "≠": 2, "<": 2, ">": 2, "≤": 2,
  "≥": 2, "∈": 2, "∉": 2, "∣": 2, "≡": 2, "⊆": 2, "∧": 1, "and": 1, "∨": 0, "or": 0, "→": -1, "↔": -2 };
const RIGHT = new Set(["^", "∧", "and", "∨", "or", "→"]);
function topOp(t) {
  let depth = 0, best = null;
  for (const tok of t.split(/(\s+|[()[\]{}⟨⟩])/)) {
    if ("([{⟨".includes(tok) && tok) depth++;
    else if (")]}⟩".includes(tok) && tok) depth--;
    else if (depth === 0 && Object.hasOwn(PREC, tok) && (best === null || PREC[tok] < PREC[best])) best = tok;
  }
  return best;
}
function matchAll(side, vars, text) {
  let s = unparen(side);
  if (vars.includes(s)) return [];
  s = markApplied(s);
  const order = [];
  const re = s.split(/([\wα-ωₐ-ₜ'.]+)/).map((tok) => {
    if (!vars.includes(tok)) return keepApplied(reEsc(tok).replace(/\s+/g, "\\s*").replace(/\\([()])/g, "\\$1?"));
    if (order.includes(tok)) return `\\${order.indexOf(tok) + 1}`;
    order.push(tok);
    return ONE_TERM;
  }).join("");
  let rx;
  try { rx = new RegExp(re, "y"); } catch { return []; }
  const op = topOp(s);
  const out = [];
  for (let i = 0; i < text.length; i++) {
    if (i && /[\w'₀-₉]/.test(text[i - 1])) continue;
    rx.lastIndex = i;
    const m = rx.exec(text);
    if (!m || /[\w'₀-₉]/.test(text[i + m[0].length] ?? "")) continue;
    const before = text.slice(0, i).trimEnd().split(/\s+/).pop() ?? "";
    const after = text.slice(i + m[0].length).trimStart().split(/\s+/)[0] ?? "";
    if (op) {
      const lead = (t) => !t || /^[([{⟨,]$/.test(t.slice(-1));
      const tail = (t) => !t || /^[)\]}⟩,]/.test(t);
      const okBefore = lead(before) || (Object.hasOwn(PREC, before) && (PREC[before] < PREC[op] || (PREC[before] === PREC[op] && RIGHT.has(op))));
      const okAfter = tail(after) || (Object.hasOwn(PREC, after) && (PREC[after] < PREC[op] || (PREC[after] === PREC[op] && !RIGHT.has(op))));
      if (!okBefore || !okAfter) continue;
    }
    if (!balanced(m[0]) || !order.every((v, k) => isTerm(m[k + 1]))) continue;
    out.push({ text: m[0], val: Object.fromEntries(order.map((v, k) => [v, m[k + 1]])) });
  }
  return out;
}

// A theorem's text with its variables replaced (by what they matched).
const fillIn = (text, val) => unparen(text).replace(/[\wα-ωₐ-ₜ'.]+/g, (w) => val[w] ?? w);

// A theorem's explicit arguments, in order: [{ name, type, proof }] —
// (a b : ℤ) (h : a ∣ b) → a, b (terms) and h (a proof of a ∣ b).
function explicitArgs(statement) {
  const head = splitStatement(statement)[0];
  // (its own statements: {p q : Prop} — then (hp : p) is a proof too)
  const props = new Set([...head.matchAll(/[({[]\s*([^(){}[\]:]+?)\s*:\s*Prop\s*[)}\]]/g)].flatMap((m) => m[1].split(/\s+/)));
  // (and anything said about its terms — IsGCD(c, m) 1, with c m : ℤ)
  const terms = new Set([...head.matchAll(/[({]\s*([^(){}[\]:]+?)\s*:\s*(ℕ|ℤ|ℚ|ℝ|ℂ)\s*[)}]/g)].flatMap((m) => m[1].split(/\s+/)));
  const proof = (t) => PROPISH.test(t) || t.split(" → ").every((x) => props.has(unparen(x)))
    || (t.match(/[\wα-ω']+/g) ?? []).some((w) => terms.has(w));
  const out = [];
  for (const m of head.matchAll(/\(\s*([^():]+?)\s*:\s*([^()]*(?:\([^()]*\)[^()]*)*)\)/g)) {
    for (const name of m[1].split(/\s+/)) out.push({ name, type: m[2].trim(), proof: proof(m[2].trim()) });
  }
  return out;
}
// Text that reads as a statement (something you'd prove), not a type.
const PROPISH = /[=≠<>≤≥∈∉⊆⊂∣↔∧∨¬∀∃≡]| and | or |^False$|^True$/;
// Is this fact a statement? (A : Set U is a thing; A ∈ Knight, P (when
// P : Prop is on the board), ¬Q, P → Q are statements.)
function isStatement(h, goal) {
  if (h.names.some((n) => n.startsWith("inst"))) return false;
  const props = new Set(goal.hyps.filter((x) => x.type.trim() === "Prop").flatMap((x) => x.names));
  const types = new Set(goal.hyps.filter((x) => /^(Type|Sort)\b/.test(x.type.trim())).flatMap((x) => x.names));
  // a type: ℕ, Set U, Finset ℕ, a type on the board (A : Type), Vec, A → B, A ⊕ B…
  const isType = (t) => {
    t = unparen(t);
    if (props.has(t)) return false;
    if (t === "Prop" || /^(Type|Sort|Set|Finset|List|Multiset|Fin|Matrix|Bool|ℕ|ℤ|ℚ|ℝ|ℂ)(?![\w'])/.test(t) || types.has(t)) return true;
    if (/^[A-Z][\w']*$/.test(t)) return true;
    // (a type made from one on the board: Line Ω — not a property of it,
    // Nonempty Ω, Finite Ω)
    const words = t.split(/\s+/);
    if (words.length > 1 && /^[A-Z][\w'.]*$/.test(words[0]) && words.slice(1).every((w) => types.has(unparen(w)))
      && !/^(Nonempty|IsEmpty|Infinite|Finite|Subsingleton|Nontrivial|Countable|Uncountable)$/.test(words[0])) return true;
    const parts = t.split(/ → | ⊕ | × /);
    return parts.length > 1 && parts.every(isType);
  };
  return !isType(h.type);
}
// A theorem's two sides, split at its top-level ↔ (else =): not the one
// inside the brackets of ¬(a ↔ b) ↔ (¬a ↔ b).
const sidesOf = (says) => splitTop(says, [" ↔ "]) ?? splitTop(says, [" = "]);
// What a fact rewrites, as rw reads it: its two sides — when what it says at
// the top is an = or ↔, under any ∀s (whose variables rw fills in where it
// fits): not x = 2 → y = 3, nor a = b ∧ c = d (split at their first =,
// they'd offer to swap x for "2 → y").
function rewriteSides(type) {
  let t = unparen(type.trim());
  for (let b; t.startsWith("∀") && (b = existsBinder(t, "∀"));) t = unparen(t.slice(b.end).trim());
  // (↔ binds loosest of all: split at one, that's what it says)
  if (splitTop(t, [" ↔ "])) return sidesOf(t);
  const sides = splitTop(t, [" = "]);
  // (¬a = b is ¬(a = b); and the = must be the top: nothing looser beside
  // it — up to any ∀/∃ that takes the rest, whose → is its own)
  const loose = (s) => splitTop(s.slice(0, s.search(/(?:^|[\s(])(?:∀|∃|λ)|$/u)), [" → ", " ∧ ", " ∨ ", " and ", " or "]);
  return sides && !sides[0].startsWith("¬") && !sides.some(loose) ? sides : null;
}
// Split at the loosest top-level occurrence of one of `ops` (right-nested:
// A ∧ B ∧ C → A, B ∧ C). null if there's none.
function splitTop(t, ops) {
  let depth = 0;
  for (let i = 0; i < t.length; i++) {
    const c = t[i];
    if ("([{⟨".includes(c)) depth++;
    else if (")]}⟩".includes(c)) depth--;
    else if (depth === 0) {
      for (const op of ops) {
        if (t.startsWith(op, i)) return [t.slice(0, i).trim(), t.slice(i + op.length).trim()];
      }
    }
  }
  return null;
}
// Without brackets around the whole — balanced ones: not (a) ≡ (b).
function unparen(t) {
  t = t.trim();
  if (!t.startsWith("(") || !t.endsWith(")")) return t;
  let depth = 0;
  for (let i = 0; i < t.length; i++) {
    if (t[i] === "(") depth++;
    else if (t[i] === ")" && --depth === 0 && i < t.length - 1) return t;
  }
  return t.slice(1, -1).trim();
}
const arg = (t) => (/[\s]/.test(t.trim()) ? `(${t.trim()})` : t.trim());

// Every part of a fact you can take on its own: h : A ∧ B ∧ C gives h.1 : A,
// h.2.1 : B, h.2.2 : C (and ↔ its two directions).
function parts(name, type) {
  const out = [];
  const walk = (path, t) => {
    t = unfoldMem(unparen(t));
    // (A → B ∧ C is an implication: → binds less tightly)
    if (splitTop(t, [" → ", " ↔ "])) return;
    const s = splitTop(t, PROPISH.test(t) ? [" ∧ ", " and "] : [" ∧ ", " and ", " × "]);
    if (!s) return;
    for (const [k, side] of [[1, s[0]], [2, s[1]]]) {
      out.push({ term: `${path}.${k}`, type: unparen(side) });
      walk(`${path}.${k}`, side);
    }
  };
  walk(name, type);
  const iff = splitTop(unparen(type), [" ↔ "]);
  if (iff) out.push({ term: `${name}.mp`, type: `${iff[0]} → ${iff[1]}` }, { term: `${name}.mpr`, type: `${iff[1]} → ${iff[0]}` },
    { term: `${name}.symm`, type: `${iff[1]} ↔ ${iff[0]}` });
  const eq = !iff && !splitTop(unparen(type), [" → ", " ∧ ", " ∨ "]) && splitTop(unparen(type), [" = "]);
  if (eq) out.push({ term: `${name}.symm`, type: `${eq[1]} = ${eq[0]}` });
  return out;
}

// Ways to prove `type` from what's on the board, a few steps deep: a fact
// (or a thing: b : B for B); a part of one (h.2.1, p.1); one used on others
// (h ha, h₁ hx for h₁ : A ⊆ B); both halves (⟨a, b⟩); one side of an "or"
// (Or.inr hr, Sum.inl a). Terms, simplest first.
// x ∈ S ∩ T is x ∈ S ∧ x ∈ T underneath (and ∪ an "or"): read it so.
function unfoldMem(t) {
  const mem = splitTop(t, [" ∈ "]);
  if (!mem) return t;
  const set = unparen(mem[1]);
  const i = splitTop(set, [" ∩ "]) , u = !i && splitTop(set, [" ∪ "]);
  if (i) return `${mem[0]} ∈ ${i[0]} ∧ ${mem[0]} ∈ ${i[1]}`;
  if (u) return `${mem[0]} ∈ ${u[0]} ∨ ${mem[0]} ∈ ${u[1]}`;
  return t;
}
function proofs(type, hyps, depth = 2) {
  const want = unparen(type);
  const wantU = unfoldMem(want);
  const out = [];
  const add = (t) => { if (!out.includes(t)) out.push(t); };
  const have = hyps.flatMap((h) => h.names.filter((n) => !n.startsWith("inst"))
    .flatMap((n) => [{ term: n, type: unparen(h.type) }, ...parts(n, h.type)]));
  for (const h of have) if (h.type === want || h.type === wantU || unfoldMem(h.type) === wantU) add(h.term);
  if (depth > 0) {
    for (const h of have) {
      // h : A → B → want, or h : S ⊆ T with want x ∈ T (then x ∈ S)
      // (¬A is A → False; so are a ∉ s and a ≠ b)
      const imp = (x) => {
        x = unparen(x);
        if (x.startsWith("¬") && !splitTop(x, [" ∨ ", " or ", " ∧ ", " and ", " ↔ ", " → "])) return [unparen(x.slice(1)), "False"];
        const arrow = splitTop(x, [" → "]);
        if (arrow) return arrow;
        const ne = splitTop(x, [" ∉ ", " ≠ "]);
        return ne ? [`${ne[0]} ${x.includes(" ∉ ") ? "∈" : "="} ${ne[1]}`, "False"] : null;
      };
      // h : ∀ x ∈ S, P x (or ∀ x, P x) with want P v: h v (and its proof of v ∈ S)
      const all = h.type.match(/^∀\s*\(?([^\s,:()]+)\s*(?::\s*[^,()]+)?\)?\s*(?:([∈≥>≤<⊆])\s*([^,]+?))?,\s*(.*)$/);
      if (all) {
        const [, x, rel, bound, body] = all;
        const m = matchPattern(body, [x], want, true);
        if (m && m.val[x] !== undefined) {
          const v = m.val[x];
          if (!rel) add(`${h.term} ${arg(v)}`);
          else {
            const pf = proofs(`${v} ${rel} ${bound.trim()}`, hyps, depth - 1)[0];
            if (pf) add(`${h.term} ${arg(v)} ${arg(pf)}`);
          }
        }
      }
      const args = [];
      let t = h.type, ok = true;
      for (let sp = imp(t); sp && t !== want; sp = imp(t)) {
        const a = proofs(sp[0], hyps, depth - 1)[0];
        if (!a) { ok = false; break; }
        args.push(arg(a));
        t = unparen(sp[1]);
      }
      if (ok && args.length && t === want) add(`${h.term} ${args.join(" ")}`);
      // …or a part of what it gives: (h p).2
      if (ok && args.length && t !== want) {
        const p = parts("•", t).find((x) => unparen(x.type) === want);
        if (p) add(p.term.replace("•", `(${h.term} ${args.join(" ")})`));
      }
      const sub = splitTop(h.type, [" ⊆ "]);
      const mem = splitTop(want, [" ∈ "]);
      if (sub && mem && unparen(sub[1]) === unparen(mem[1])) {
        const a = proofs(`${mem[0]} ∈ ${sub[0]}`, hyps, depth - 1)[0];
        if (a) add(`${h.term} ${arg(a)}`);
      }
    }
    const both = splitTop(wantU, PROPISH.test(wantU) ? [" ∧ ", " and "] : [" ∧ ", " and ", " × "]);
    if (both) {
      const [a, b] = both.map((x) => proofs(x, hyps, depth - 1)[0]);
      if (a && b) add(`⟨${a}, ${b.startsWith("⟨") ? b.slice(1, -1) : b}⟩`);
    }
    // A → B (and ¬A, which is A → False): take an a : A, then prove B
    const toward = want.startsWith("¬") && !splitTop(want, [" ∨ ", " or ", " ∧ ", " and ", " ↔ "]) ? [unparen(want.slice(1)), "False"] : splitTop(want, [" → "]);
    if (toward) {
      const taken = new Set(hyps.flatMap((h) => h.names));
      let a = (/^[A-Z]$/.test(unparen(toward[0])) ? unparen(toward[0]).toLowerCase() : "h");
      for (let i = 1; taken.has(a); i++) a = `${a.replace(/\d+$/, "")}${i}`;
      const body = proofs(toward[1], [...hyps, { names: [a], type: toward[0] }], depth - 1)[0];
      if (body) add(`fun ${a} ↦ ${body}`);
    }
    // ∃ x, P x: something on the board that works — ⟨a, rfl⟩
    const ex = want.match(/^∃\s*\(?([^\s,:()]+)\s*(?::\s*[^,()]+)?\)?,\s*(.*)$/);
    if (ex) {
      const things = hyps.filter((h) => !h.names.some((n) => n.startsWith("inst"))).flatMap((h) => h.names);
      for (const v of things) {
        const body = ex[2].replace(new RegExp(`(?<![\\w'.])${reEsc(ex[1])}(?![\\w'])`, "g"), v);
        const pf = proofs(body, hyps, depth - 1)[0];
        if (pf) { add(`⟨${v}, ${pf.startsWith("⟨") ? pf.slice(1, -1) : pf}⟩`); break; }
      }
    }
    const either = splitTop(wantU, [" ∨ ", " or ", " ⊕ "]);
    if (either) {
      const sum = wantU.includes(" ⊕ ") && !splitTop(wantU, [" ∨ ", " or "]);
      const [l, r] = sum ? ["Sum.inl", "Sum.inr"] : ["Or.inl", "Or.inr"];
      const a = proofs(either[0], hyps, depth - 1)[0];
      if (a) add(`${l} ${arg(a)}`);
      const b = proofs(either[1], hyps, depth)[0];  // (A ∨ B ∨ C: further along)
      if (b) add(`${r} ${arg(b)}`);
    }
  }
  // nothing else: an equation Lean can see is so (rfl), True, Unit
  if (!out.length) {
    const eq = splitTop(want, [" = "]);
    if (eq && !splitTop(want, [" → ", " ∧ ", " ∨ ", " ↔ "])) out.push("rfl");
    else if (want === "True") out.push("⟨⟩");
    else if (want === "Unit") out.push("()");
  }
  return out.slice(0, 6);
}

// A theorem used with what's on the board: its conclusion matched against
// `target`, each explicit argument filled — a term from the match, a proof
// by a fact saying exactly that. The arguments (e.g. "d m (a - b) h2 h1"),
// or null if something's missing.
const proofs_ = (t, hyps) => proofs(t, hyps, 1);
function fillTheorem(th, target, facts) {
  if (!th.statement) return null;
  const vars = binderNames(th.statement);
  // (a number's type said, as Lean's statement may — (0 : ℕ) ≠ 1 — matches
  // the plain number the goal shows)
  const plainNums = (t) => t.replace(/\((\d+(?:\.\d+)?) : [ℕℤℚℝℂ]\)/gu, "$1");
  const m = matchPattern(plainNums(conclusion(th.statement)), vars, target, true) ?? matchPattern(conclusion(th.statement), vars, target, true);
  if (!m) return null;
  const val = { ...m.val };
  const given = explicitArgs(th.statement);
  // proofs first: a fact that says it — which may also say what a variable
  // the conclusion didn't mention is (dvd_trans's b, from h1 : a ∣ b)
  const proofs = {};
  for (const a of given.filter((x) => x.proof)) {
    const open = vars.filter((v) => val[v] === undefined);
    const want = fillIn(a.type, val);
    const direct = proofs_(want, facts)[0];
    // (or a fact — or a part of one, bounds.2.1 — that says it, which also
    // says what's still open)
    const have = facts.flatMap((h) => h.names.flatMap((n) => [{ term: n, type: h.type }, ...parts(n, h.type)]));
    const f = direct ? null : have.find((h) => open.length && matchPattern(unparen(want), open, unparen(h.type), true));
    if (!direct && !f) return null;
    if (f) Object.assign(val, matchPattern(unparen(want), open, unparen(f.type), true).val);
    proofs[a.name] = direct ? arg(direct) : f.term;
  }
  const args = [];
  for (const a of given) {
    if (a.proof) args.push(proofs[a.name]);
    else if (val[a.name] !== undefined) args.push(arg(val[a.name]));
    else return null;
  }
  return args.join(" ");
}

// What a theorem concludes: "(a b : ℤ) (h : …) : a ∣ a * b" → "a ∣ a * b".
// A theorem's statement, as Lean prints it: binders, then " : ", then what
// it says. The first ":" outside every bracket is that one.
function splitStatement(statement) {
  let depth = 0;
  for (let i = 0; i < statement.length; i++) {
    const c = statement[i];
    if ("([{⟨⦃".includes(c)) depth++;
    else if (")]}⟩⦄".includes(c)) depth--;
    else if (c === ":" && depth === 0 && statement[i + 1] !== "=") return [statement.slice(0, i).trim(), statement.slice(i + 1).trim()];
  }
  return ["", statement.trim()];
}
function conclusion(statement) {
  return splitStatement(statement)[1];
}

// The ∃ at the front of `text`: where its binder ends (just past its
// comma) and where each of its variables' names is — ∃ x y : ℤ, …,
// ∃ (n : ℕ) (b : Bool), …, ∃ ε > 0, ….
function existsBinder(text, sym = "∃") {
  if (!text.startsWith(sym)) return null;
  let d = 0, end = -1;
  for (let i = 0; i < text.length && end < 0; i++) {
    const c = text[i];
    if ("([{⟨".includes(c)) d++;
    else if (")]}⟩".includes(c)) d--;
    else if (c === "," && d === 0) end = i + 1;
  }
  if (end < 0) return null;
  const head = text.slice(1, end - 1);
  const names = [];
  const word = (from, part) => {
    for (const m of part.matchAll(/[^\s()]+/gu)) names.push({ name: m[0], start: 1 + from + m.index, end: 1 + from + m.index + m[0].length });
  };
  if (/^\s*[({⦃]/.test(head)) {
    // (n : ℕ) (b : Bool), ⦃x : ℕ⦄: the names before each group's colon
    for (const g of head.matchAll(/[({⦃]([^(){}⦃⦄:]+):/g)) word(g.index + 1, g[1]);
  } else {
    // x y : ℕ, or ε > 0: the names before the colon (or the bound)
    const stop = head.search(/[:∈∉<>≤≥≠⊆]/u);
    word(0, stop < 0 ? head : head.slice(0, stop));
  }
  return { end, head, names };
}

// What `use` with `n` values would take away (as text and ranges to light
// up): the ∃s at the front, in order — the whole ∃ a : A, when all its
// variables get one; just the names when only some do (use 4 on
// ∃ x y : ℤ, … fills x, and ∃ y : ℤ, … is left). Nonempty X and
// S.Nonempty are shown as the ∃ they secretly are.
function usePreview(target, n = 1) {
  let text = target;
  let m = target.match(/^Nonempty (.+)$/);
  if (m) text = `∃ x : ${m[1]}, True`;
  else if ((m = target.match(/^(\S+|\(.+\))\.Nonempty$/)) && balanced(m[1])) text = `∃ x, x ∈ ${m[1]}`;
  if (!existsBinder(text)) return null;
  const ranges = [];
  let off = 0, rest = text, left = Math.max(1, n);
  for (let b; left > 0 && (b = existsBinder(rest)); ) {
    if (left < b.names.length) {
      for (const nm of b.names.slice(0, left)) ranges.push([off + nm.start, off + nm.end]);
      break;
    }
    ranges.push([off, off + b.end]);
    left -= b.names.length;
    const skip = rest.slice(b.end).match(/^\s*/)[0].length;
    off += b.end + skip;
    rest = rest.slice(b.end + skip);
  }
  return { text, ranges };
}

// The variables bound around position `pos` of `text`: those of each ∃, ∀,
// ∑, ∏ or fun whose body `pos` is in (∃ k, x = 2 * k: at 2 * k, k).
function boundAt(text, pos) {
  const scopes = [];  // [{ names, depth }]
  let depth = 0;
  for (let i = 0; i < pos && i < text.length; i++) {
    const c = text[i];
    if ("([{⟨".includes(c)) depth++;
    else if (")]}⟩".includes(c)) { depth--; while (scopes.length && scopes.at(-1).depth > depth) scopes.pop(); }
    else if ("∃∀∑∏".includes(c)) {
      const b = existsBinder(text.slice(i), c);
      if (b) scopes.push({ names: b.names.map((n) => n.name), depth });
    } else if (/^(?:fun|λ)\s/.test(text.slice(i, i + 4)) && !/[\w']/.test(text[i - 1] ?? "")) {
      const m = text.slice(i).match(/^(?:fun|λ)\s+(.+?)\s*(?:=>|↦)/);
      if (m) scopes.push({ names: m[1].replace(/[():]/g, " ").split(/\s+/).filter((w) => /^[\p{L}_][\p{L}\p{N}_']*$/u.test(w)), depth });
    }
  }
  return scopes.flatMap((sc) => sc.names);
}
// Does `piece`, found in `text`, use a variable bound around it there? (rw
// can't rewrite it then — simp only can.)
function usesBound(text, piece) {
  const at = text.indexOf(piece);
  if (at < 0) return false;
  return boundAt(text, at).some((n) => new RegExp(`(?<![\\p{L}\\p{N}_'])${reEsc(n)}(?![\\p{L}\\p{N}_'])`, "u").test(piece));
}

// What intro with `n` names would take from the goal (ranges to light
// up): the ∀s and the "A →"s at the front, in order — a whole ∀ x : T, once
// every variable has a name, else just the names; ∀ ε > 0, takes two (ε
// and hε : ε > 0).
function forallPreview(target, n = 1) {
  const ranges = [];
  let off = 0, rest = target, left = Math.max(1, n);
  const step = (len) => {
    const skip = rest.slice(len).match(/^\s*/)[0].length;
    off += len + skip;
    rest = rest.slice(len + skip);
  };
  while (left > 0) {
    const b = existsBinder(rest, "∀");
    if (b) {
      const bounded = !b.head.includes(":") && /[∈∉<>≤≥≠⊆]/u.test(b.head);
      const slots = b.names.length * (bounded ? 2 : 1);
      if (left < slots) {
        for (const nm of b.names.slice(0, Math.min(left, b.names.length))) ranges.push([off + nm.start, off + nm.end]);
        break;
      }
      ranges.push([off, off + b.end]);
      left -= slots;
      step(b.end);
      continue;
    }
    const imp = splitTop(rest, [" → "]);
    if (!imp || rest.slice(0, imp[0].length) !== imp[0]) break;
    const len = imp[0].length + " →".length + 1;
    ranges.push([off, off + imp[0].length + " →".length]);
    left--;
    step(Math.min(len, rest.length));
  }
  return ranges.length ? { text: target, ranges } : null;
}
// How many names intro was given: "x hx" is two, "⟨x, hx⟩ y" (rintro) two.
function countNames(text) {
  let d = 0, n = 0, inWord = false;
  for (const c of text) {
    if ("([{⟨".includes(c)) { if (!d && !inWord) { n++; inWord = true; } d++; continue; }
    if (")]}⟩".includes(c)) { d--; continue; }
    if (/\s/.test(c)) { if (!d) inWord = false; continue; }
    if (!d && !inWord) { n++; inWord = true; }
  }
  return n;
}

// The things `use` can be given here: the variables of the ∃s at the front
// of the goal (∃ x y, … or ∃ x, ∃ y, …), each with its type if it says.
function useWitnesses(target) {
  const p = usePreview(target);
  if (!p) return [];
  let text = p.text;
  const out = [];
  for (let b; (b = existsBinder(text)); ) {
    const head = b.head.trim();  // "x y : ℕ", "(n : ℕ) (b : Bool)", "x ∈ S", "ε > 0"
    // (several groups, each in brackets: (n : ℕ) (i j : Fin n))
    const groups = [...head.matchAll(/\(([^():]+):((?:[^()]|\([^()]*\))+)\)/g)];
    if (head.startsWith("(") && groups.length) {
      for (const [, names, ty] of groups) for (const n of names.trim().split(/\s+/)) out.push({ name: n, type: ty.trim() });
    } else {
      const m = head.match(/^([^:∈<>≤≥≠]+?)\s*(?::\s*(.+))?(?:\s*[∈<>≤≥≠].*)?$/u);
      const names = (m?.[1] ?? head).trim().split(/\s+/);
      for (const n of names) out.push({ name: n.replace(/[()]/g, ""), type: m?.[2]?.trim() });
    }
    text = text.slice(b.end).trim();
  }
  return out;
}

// What use's box asks for: one witness per ∃ at the front of the goal —
// "a value for k, e.g. 4", or for ∃ x y, "values for x, y, e.g. 4, 1".
// (Nonempty X asks for any element of X. Number examples only for numbers.)
function usePlaceholder(target) {
  const ws = useWitnesses(target);
  const numeric = ws.every((w) => !w.type || /^[ℕℤℚℝ]$/u.test(w.type));
  const eg = numeric ? `, e.g. ${["4", "1", "2", "3"].slice(0, Math.max(1, ws.length)).join(", ")}` : "";
  const ne = target.match(/^Nonempty (.+)$/);
  if (ne) return `any element of ${ne[1]}${eg}`;
  const se = target.match(/^(\S+|\(.+\))\.Nonempty$/);
  if (se) return `any element of ${se[1]}`;
  // (each with its type, when the goal says: a value for a : A)
  const named = (w) => (w.type ? `${w.name} : ${w.type}` : w.name);
  if (!ws.length) return `the witness${eg}`;
  if (ws.length === 1) return `a value for ${named(ws[0])}${eg}`;
  return `values for ${ws.map(named).join(", ")}${eg}`;
}

// A game's "definitions" are just what it documents. These are built-in
// types (inductives and classes), not definitions: rw can't unfold them
// ("rw [Nonempty]" is an error), so no "→ what it means" option for them.
const NOT_UNFOLDABLE = new Set(["Nonempty", "Inhabited", "IsEmpty", "Subsingleton", "Decidable", "Prop", "Eq", "True", "False",
  "And", "Or", "Exists", "Iff", "Empty", "Unit", "PUnit", "Bool", "Nat", "Int", "Fin", "Option", "Sum", "Prod", "Subtype", "List",
  // (and what the Robo game lists: logic's own words, a constructor, notation)
  "Arrow", "Forall", "ExistsUnique", "Set", "Mem", "Nat.succ", "Set.empty", "MvPolynomial", "Symbol.function"]);

// Rules Rewrite knows in every Mathlib game, unlocked there or not.
const ALWAYS_RULES = [{ name: "two_mul", doc: "Twice a is a plus a.", statement: "(a : α) : 2 * a = a + a" }];

// Cards that plainly can't be played on a goal, from its shape alone: its
// top-level form (∀, ∃, ¬, ∧, ∨, =, …) and what's among its assumptions.
// Only where it's certain, or as near as makes no difference in the games —
// so intro is kept for anything that might unfold to a ∀ (SeqLim a L,
// s ⊆ t), constructor for ∨ and =, and nothing is guessed about finishers
// (simp, linarith, …). With 34 cards in a hand, this is what keeps it near 15.
function headOf(t) {
  t = unparen(t);
  // (a sum's or product's header — ∑ i ∈ s, — isn't the top: ∑ i ∈ s, f i = c
  // is (∑ …) = c, its ∈ the sum's own; blanked, keeping where things are)
  t = t.replace(/[∑∏]\s*[^,]*?,/gu, (h) => " ".repeat(h.length));
  if (t === "False" || t === "True") return t;
  const m = t.match(/^(∀|∃!?|¬)/u);
  if (m && m[1] !== "¬") return m[1].startsWith("∃") ? "∃" : "∀";
  // (what's at the top: up to the first binder outside brackets — ∀, ∃,
  // fun — which takes everything after it: the → in A ∧ ∀ x, P → Q is the ∀'s)
  let depth = 0, cut = t.length;
  for (let i = m ? 1 : 0; i < t.length; i++) {
    const c = t[i];
    if ("([{⟨".includes(c)) depth++;
    else if (")]}⟩".includes(c)) depth--;
    else if (depth === 0 && (i === 0 || /[\s(]/.test(t[i - 1])) && /^(∀|∃|fun\b|λ)/u.test(t.slice(i))) { cut = i; break; }
  }
  const op = topOp(t.slice(0, cut));
  const norm = { and: "∧", or: "∨" }[op] ?? op;
  // (¬ takes what binds tighter than ∧: ¬A ∧ B is (¬A) ∧ B, ¬a = b is ¬(a = b))
  if (m) return ["∧", "∨", "→", "↔"].includes(norm) ? norm : "¬";
  return norm ?? "atom";
}
const goalFacts = (goal) => goal.hyps.filter((h) => !isThing(h) && isStatement(h, goal));
const anywhere = (goal, re) => [goal.target, ...goalFacts(goal).map((h) => h.type)].some((x) => re.test(x));
const headIn = (goal, ops) => ops.includes(headOf(goal.target));
// What a goal-or-fact tactic can work on. symm turns round only what's
// outermost — a = b ∨ c = d becomes c = d ∨ a = b, its equations untouched —
// and only a relation that goes both ways: =, ≠, ↔, ∧, ∨ (not →, not <).
const SYMMETRIC = ["=", "≠", "↔", "∧", "∨"];
const WORKS_ON = {
  symm: (x) => SYMMETRIC.includes(headOf(x)),
  push_neg: (x) => /¬/.test(x),
  push: (x) => /¬/.test(x),
  norm_cast: (x) => /↑/.test(x),
  push_cast: (x) => /↑/.test(x),
  // (Knights: each says one word as the other — knight_interp turns a knave
  // into ¬knight, knave_interp a knight into ¬knave: only where it's said)
  // (…and each first turns ¬A ↔ ¬B round to A ↔ B, and drops a ¬¬)
  knight_interp: (x) => /isKnave|[∈∉] Knave\b|¬¬|↔\s*¬|^¬[^↔]*↔/.test(x),
  knave_interp: (x) => /isKnight|[∈∉] Knight\b|¬¬|↔\s*¬|^¬[^↔]*↔/.test(x),
};
// Cards whose choices are everything they could do here: with none, gone.
// (induction: a variable to induct on; apply: a fact or theorem that can
// end in it. Not exact: what it's given may be any term at all —
// Function.swap, true, ⟨rfl, rfl⟩ — not only what its choices build.)
const ONLY_CHOICES = ["induction", "apply"];
// Can a statement end in the goal: itself, or what's left of it after its
// ∀s and premises, of the goal's kind (its head: =, ≤, ∧, a predicate's
// name)? ≠ and ¬ are one kind, and end in False as well.
function endsIn(stmt, goal) {
  const kind = (t) => {
    const h = headOf(t);
    if (h === "≠" || h === "¬") return "¬";
    return h === "atom" ? unparen(t).split(/[\s(]/)[0] : h;
  };
  const want = kind(goal);
  for (let t = unparen(stmt), n = 0; t && n < 12; n++) {
    const k = kind(t);
    if (k === want || (want === "¬" && t === "False")) return true;
    if (k === "∀") { const c = forallBody(t); if (c == null) return false; t = unparen(c); continue; }
    if (k === "→") { t = unparen(splitTop(t, [" → "])[1]); continue; }
    return false;
  }
  return false;
}
// Could a theorem's conclusion be the goal? It matches the goal (its
// variables filled in) after its ∀s and premises — or, where its notation
// can't be matched as text (∑ x ∈ s, f x against s.sum f; congr_arg's f a₁),
// every symbol and constant it ends in is in the goal too. So two_mul
// (2 * a = a + a) isn't offered for b = c, but sum_subset is for ∑ … = ∑ ….
function theoremFits(stmt, goal, defined = "") {
  const vars = binderNames(stmt), g = unparen(goal);
  let t = unparen(conclusion(stmt)), end = t;
  for (let n = 0; n < 12 && t; n++) {
    if (t === g || matchPattern(t, vars, g, true)) return true;
    end = t;
    const all = t.match(/^∀\s*\(?([^,:]+?)(?::[^,]*)?\)?,\s*(.*)$/s);
    if (all) { vars.push(...all[1].trim().split(/\s+/)); t = unparen(all[2]); continue; }
    const sp = splitTop(t, [" → "]);
    if (!sp) break;
    t = unparen(sp[1]);
  }
  end = t || end;
  // (what the goal says includes what's defined on the board: StrictMono f,
  // with f := fun x ↦ x ^ 3 + x + 3, has a + in it for StrictMono.add)
  const need = symbolsOf(end, vars), have = symbolsOf(`${g} ${defined}`, []);
  return need.size > 0 && [...need].every((x) => have.has(x));
}
// (its symbols and constants: not its variables, nor names bound inside it —
// ∑ x, ∀ x, fun x — and a constant by its last name: Nat.Prime is Prime)
function symbolsOf(t, vars) {
  const out = new Set(), bound = new Set(vars);
  // (fun x ↦ … and fun x => … are the same, and not a symbol of what's said)
  // (its binders read first: blanked, fun n => τ n would bind the τ too)
  for (const m of t.matchAll(/(?:∑|∏|∀|∃|fun|λ)\s*\(?([\p{L}_][\p{L}\p{N}_'₀-₉]*(?:\s+[\p{L}_][\p{L}\p{N}_'₀-₉]*)*)/gu)) m[1].split(/\s+/).forEach((v) => bound.add(v));
  t = t.replace(/=>|↦/g, " ");
  for (const m of t.matchAll(/[\p{L}_][\p{L}\p{N}_'.₀-₉]*|\d+|[^\s\p{L}\p{N}()[\]{}⟨⟩,:_.]/gu)) {
    let x = m[0];
    if (/^[\p{L}_]/u.test(x)) {
      x = x.split(".").pop();
      if (bound.has(m[0]) || bound.has(x) || x === "fun" || x === "with") continue;
    }
    out.add(x);
  }
  return out;
}
// Can apply work back from this statement to the goal: after one or more of
// its ∀s and premises, what's left is the goal (its ∀'s variables filled in
// from the goal)? (Nothing to peel off — the goal itself — is exact's.)
function canWorkBack(stmt, goal) {
  const want = unparen(goal), vars = [];
  let t = unparen(stmt);
  for (let n = 0; t && n < 12; n++) {
    if (n && (t === want || (vars.length && matchPattern(t, vars, want, true)))) return true;
    if (t.startsWith("∀")) {
      const body = forallBody(t);
      if (body == null) return false;
      // (its names: ∀ x y : ℕ, ∀ (x : ℕ) (h : …), ∀ ε > 0)
      const head = t.slice(1, t.length - body.length).replace(/,\s*$/, "");
      vars.push(...head.split(/[()]/).flatMap((g) => g.split(/:|[≥>≤<∈∉⊆≠]/)[0].trim().split(/\s+/)).filter(Boolean));
      t = unparen(body);
      continue;
    }
    const s = splitTop(t, [" → "]);
    if (!s) return false;
    t = unparen(s[1]);
  }
  return false;
}
// Working back inside the goal: a fact n : P → B (or P → Q → B) where the
// goal isn't B but has a B on its proving side — either side of an ∧ or ∨,
// what an if or a ∀ concludes (not an if's premise, or under ¬: there it
// would need the fact the other way round). Each place: the goal with that
// B made P (P ∧ Q), and the term apply plays, which carries the fact out to
// the whole goal (core Lean's And.imp_left/right, Or.imp_left/right,
// forall_imp; And.elim for two premises): A ∧ B with n gives
// apply And.imp_right n, leaving A ∧ P. (Not the whole goal: that's plain
// apply n.)
function insideGoal(n, type, target) {
  let t = unparen(type);
  if (t.startsWith("∀") || t.startsWith("¬")) return [];
  const prem = [];
  for (let s; prem.length < 3 && (s = scopeSplit(t, " → "));) { prem.push(unparen(s[0])); t = unparen(s[1]); }
  if (!prem.length || prem.length > 2) return [];
  const end = t, leaf = prem.length === 1 ? n : `And.elim ${n}`;
  const put = prem.length === 1 ? prem[0] : `${wrapOp(prem[0])} ∧ ${wrapOp(prem[1])}`;
  const out = [];
  // (walk the goal: path of [how to carry, how to put it back])
  const walk = (g, bound, carry, rebuild, depth) => {
    g = unparen(g);
    if (depth && g === end && !bound.some((v) => new RegExp(`(?<![\\w'])${reEsc(v)}(?![\\w'₀-₉])`).test(g))) {
      out.push({ goal: rebuild(put), term: carry(leaf), piece: g });
      return;
    }
    if (depth > 8 || g.startsWith("¬") || g.startsWith("∃") || scopeSplit(g, " ↔ ")) return;
    const all = g.match(/^∀\s*([^,]*?),\s*(.*)$/s);
    if (g.startsWith("∀")) {
      // (plain names only, typed or not: ∀ x y : ℕ, … — not ∀ ε > 0, …)
      if (!all) return;
      const names = all[1].replace(/^\((.*)\)$/, "$1").split(":")[0].trim().split(/\s+/);
      if (/[<>≤≥∈∉⊆≠()]/.test(all[1]) || !names.every((v) => /^[^\W\d][\w'₀-₉]*$/u.test(v))) return;
      const wrap = (m) => names.reduce((x) => `forall_imp fun _ => ${x}`, m);
      return walk(all[2], [...bound, ...names], (m) => carry(wrap(m)), (x) => rebuild(`∀ ${all[1]}, ${x}`), depth + 1);
    }
    const imp = scopeSplit(g, " → ");
    if (imp) return walk(imp[1], bound, (m) => carry(`forall_imp fun _ => ${m}`), (x) => rebuild(`${imp[0]} → ${x}`), depth + 1);
    for (const [op, L, R] of [[" ∨ ", "Or.imp_left", "Or.imp_right"], [" ∧ ", "And.imp_left", "And.imp_right"]]) {
      const sp = scopeSplit(g, op);
      if (!sp) continue;
      walk(sp[0], bound, (m) => carry(`${L} ${arg(m)}`), (x) => rebuild(`${wrapOp(x)}${op}${sp[1]}`), depth + 1);
      walk(sp[1], bound, (m) => carry(`${R} ${arg(m)}`), (x) => rebuild(`${sp[0]}${op}${wrapOp(x)}`), depth + 1);
      return;
    }
  };
  walk(target, [], (m) => m, (x) => x, 0);
  return out;
}
// (split at an op outside brackets — and before any ∀ ∃ λ, whose bodies
// reach to the end: A ∧ ∀ x, B → C has no → of its own)
function scopeSplit(t, op) {
  let depth = 0;
  for (let i = 0; i < t.length; i++) {
    const c = t[i];
    if ("([{⟨".includes(c)) depth++;
    else if (")]}⟩".includes(c)) depth--;
    else if (depth === 0) {
      if ("∀∃λ".includes(c) || t.startsWith("fun ", i)) return null;
      if (t.startsWith(op, i)) return [t.slice(0, i).trim(), t.slice(i + op.length).trim()];
    }
  }
  return null;
}
// (in brackets when it has a connective of its own)
const wrapOp = (x) => (/[→↔∧∨]|^[∀∃¬]/.test(unparen(x)) && unparen(x) === x.trim() ? `(${x.trim()})` : x.trim());
// Do two statements say opposite things: P and ¬P, a = b and a ≠ b?
function opposite(a, b) {
  const neg = (s) => {
    s = unparen(s);
    if (s.startsWith("¬")) return unparen(s.slice(1).trim());
    const ne = splitTop(s, [" ≠ "]);
    return ne ? `${ne[0]} = ${ne[1]}` : null;
  };
  return neg(a) === unparen(b) || neg(b) === unparen(a);
}
// What a ∀ says of its variables: the text after its binder's comma.
function forallBody(t) {
  let d = 0;
  for (let i = 1; i < t.length; i++) {
    if ("([{⟨".includes(t[i])) d++;
    else if (")]}⟩".includes(t[i])) d--;
    else if (d === 0 && t[i] === ",") return t.slice(i + 1).trim();
  }
  return null;
}
// (the goal is just P, a statement on the board — P : Prop: nothing inside
// it to split, choose from or take)
const propVar = (g) => g.hyps.some((h) => h.type.trim() === "Prop" && h.names.includes(unparen(g.target.trim())));
const linarithBlind = (g) => {
  const fs = goalFacts(g).map((h) => unparen(h.type.trim())), t = unparen(g.target.trim());
  return (/\|/.test(t) && !fs.some((f) => /\|/.test(f)))
    || (t === "False" && !fs.some((f) => ["<", "≤", ">", "≥", "=", "≠"].includes(headOf(f))));
};
const CANT = {
  // (two choices: an or)
  left: (g) => propVar(g) || headIn(g, ["=", "≠", "∧", "↔", "∃", "∀", "→", "¬", "True", "False"]),
  right: (g) => propVar(g) || headIn(g, ["=", "≠", "∧", "↔", "∃", "∀", "→", "¬", "True", "False"]),
  constructor: (g) => propVar(g) || headIn(g, ["∀", "→", "¬", "False"]),
  split_ands: (g) => !headIn(g, ["∧"]),
  use: (g) => headIn(g, ["∀", "→", "¬", "∨", "=", "≠", "False"]),
  intro: (g) => propVar(g) || headIn(g, ["=", "∧", "∨", "↔", "∃", "True", "False"]),
  rintro: (g) => headIn(g, ["=", "∧", "∨", "↔", "∃", "True", "False"]),
  rfl: (g) => propVar(g) || headIn(g, ["∧", "∨", "∃", "∀", "→", "¬", "∉", "<", ">", "≠", "True", "False"]),
  funext: (g) => !headIn(g, ["="]),
  ext: (g) => !headIn(g, ["="]),
  // (linarith proves a comparison, or False from facts that clash — not a
  // statement of logic: an and, an if, a ∀, ⊆, ∣ or a predicate like Odd x)
  // (and |x| is just a block to it: a goal with |…| in it needs a fact with
  // |…| in it too; False needs a comparison among the facts)
  linarith: (g) => headIn(g, ["∧", "∨", "→", "↔", "∀", "∃", "¬", "∉", "∣", "⊆", "atom", "True"]) || linarithBlind(g),
  nlinarith: (g) => headIn(g, ["∧", "∨", "→", "↔", "∀", "∃", "¬", "∉", "∣", "⊆", "atom", "True"]) || linarithBlind(g),
  trans: (g) => headIn(g, ["∀", "∃", "∧", "∨", "¬", "True", "False"]),
  symm: (g) => ![g.target, ...goalFacts(g).map((h) => h.type)].some(WORKS_ON.symm),
  // (they need an assumption to work with)
  // (any assumption at all: h : False counts, and isn't a "fact" here)
  // (contradiction finds facts that clash: False, P with ¬P, a ≠ a, n < 0,
  // 0 = 1 — or, in Knights, a knight who's a knave. With nothing that could
  // clash — no False, ¬, ≠, ∉ — it can't)
  contradiction: (g) => !g.hyps.some((h) => { const t = unparen(h.type.trim());
    return t === "False" || /[¬≠∉]|Kn(?:ight|ave)\b| < 0$/.test(t) || (/^\d+ = \d+$/.test(t) && t.split(" = ")[0] !== t.split(" = ")[1]); }),
  assumption: (g) => !g.hyps.length,
  revert: (g) => !g.hyps.length,
  specialize: (g) => !goalFacts(g).some((h) => /∀|→/.test(h.type)),
  choose: (g) => !goalFacts(g).some((h) => /∃/.test(h.type)),
  // (they need something particular on the board)
  push_neg: (g) => !anywhere(g, /¬/),
  push: (g) => !anywhere(g, /¬/),
  push_cast: (g) => !anywhere(g, /↑/),
  norm_cast: (g) => !anywhere(g, /↑/),
  exact_mod_cast: (g) => !anywhere(g, /↑/),
  field_simp: (g) => !anywhere(g, /\/|⁻¹/),
  split_ifs: (g) => !anywhere(g, /\bif\b/),
  contrapose: (g) => !headIn(g, ["→"]) && !goalFacts(g).length,
  subst: (g) => !g.hyps.some((h) => / = /.test(h.type)),
  // (rewrite, then match a fact: with no fact, nothing to match)
  rwa: (g) => !goalFacts(g).length,
  knight_interp: (g) => ![g.target, ...goalFacts(g).map((h) => h.type)].some(WORKS_ON.knight_interp),
  knave_interp: (g) => ![g.target, ...goalFacts(g).map((h) => h.type)].some(WORKS_ON.knave_interp),
};

// Families: tactics with one purpose share one card in the hand — a pack,
// where three or more of them could be played — so a hand of 30 is nearer 15.
// Clicking the pack opens it: its cards fan out, and each plays as ever.
const FAMILIES = {
  // (its art: the level's own solvers, three of them)
  auto: { name: "solvers", title: "Solvers pack", art: null, kind: "finish", text: "Choose a goal solver.",
    members: ["decide", "tauto", "trivial", "omega", "grind", "norm_num", "linarith", "nlinarith", "positivity", "bound"] },
  knights: { name: "knights", title: "Knights & knaves", art: "♞ ‹or› ♟", text: "The island's rules: who's a knight, who's a knave.",
    members: ["knight_or_knave", "knight_interp", "knave_interp", "all_possibilities"] },
  have: { name: "have", title: "A new fact", art: "‹+› h : P", text: "Bring in something new: a fact to prove on the way, or a name for a value.",
    members: ["have", "let", "suffices"] },
  cases: { name: "cases", title: "Take apart", art: "h ‹→› h₁, h₂", text: "Take a fact apart into its pieces.",
    members: ["cases", "cases'", "rcases", "obtain"] },
  show: { name: "show", title: "Say it another way", art: "P ‹≡› P'", text: "Restate the goal in a form that means the same.",
    members: ["show", "change"] },
  ring: { name: "ring", title: "Algebra", art: "(a+b)² = …", text: "Let algebra do the working: expand, collect, clear fractions.",
    members: ["ring", "ring_nf", "field_simp"] },
  contra: { name: "by_contra", title: "Contradiction", art: "¬P ‹⟹› ⊥", text: "Argue by contradiction, or turn the goal around.",
    members: ["by_contra", "by_contra!", "contrapose", "contrapose!", "push_neg", "exfalso"] },
  simp: { name: "simp", title: "Simplify", art: "‹simplify›", text: "Simplify with the rules Lean knows.",
    members: ["simp", "simp_all", "simpa", "dsimp", "simp_arith"] },
  cast: { name: "cast", title: "Casts", art: "↑n", text: "Move ↑ casts out of the way.",
    members: ["push_cast", "norm_cast", "exact_mod_cast"] },
  rw: { name: "rw", title: "Rewrite", art: "▲ ⇄ ●", text: "Rewrite with an equation: rw, or a variant.",
    members: ["rw", "rwa", "rewrite", "nth_rewrite", "nth_rw"] },
  intro: { name: "intro", title: "Take any", art: "‹Take any› x", text: "Take one: for every x, or if … then.",
    members: ["intro", "rintro", "intros"] },
};
// The family card for `f` on this level: a pack of its members' cards.
function familyCard(f, level, cards) {
  const fam = FAMILIES[f];
  const here = fam.members.filter((m) => level.cards.includes(m));
  const first = cards[here[0]] ?? {};
  return {
    name: fam.name, title: fam.title, art: fam.art ?? `‹${here.slice(0, 3).join("\n")}${here.length > 3 ? "\n…" : ""}›`, kind: fam.kind ?? first.kind ?? "power", small: true, family: f,
    text: fam.text, markdown: false,
    help: fam.text,
    // (played by opening: its cards fan out into the hand — openPack in game.js)
    members: here,
  };
}

// Short texts for cards that are the games' own (or not in IMPORTED): what
// the card says, in a few words — the game's full doc is under Inspect.
// (Text only: their choices stay as for any tactic, see importedCard.)
const SHORT_TEXTS = {
  push: "Push ¬ past ∀, ∃ and ∧.",
  match: "Define something case by case.",
  simp_add: "Rearrange sums until both sides match.",
  Not: "¬P means P → False.",
  knight_or_knave: "Split: a knight, or a knave.",
  knight_interp: "Say it all in terms of knights.",
  knave_interp: "Say it all in terms of knaves.",
  ite: "If … then … else.",
  repeat: "Play a tactic again and again.",
  all_possibilities: "Try each islander in turn.",
  case: "Work on one named case.",
};

// How each tactic is written, by hand (the games' docs don't say it in any
// one way): shown in the sidebar where a function's type would be, and as
// the hint in its typing box. ‹h› is a thing you name, ⁅…⁆ can be left out,
// and a tactic written two ways has two lines. ([ ] are Lean's own: rw [h].)
const TACTIC_SYNTAX = {
  all_possibilities: "all_possibilities ‹x›",
  apply: "apply ‹e›",
  apply_fun: "apply_fun ‹f› at ‹h›",
  assumption: "assumption",
  bound: "bound",
  by_cases: "by_cases ‹h› : ‹P›",
  by_contra: "by_contra ⁅‹h›⁆",
  case: "case ‹tag› => ‹tactic›",
  cases: "cases ‹h›",
  "cases'": "cases' ‹h› with ‹a› ‹b›",
  change: "change ‹P› ⁅at ‹h›⁆",
  choose: "choose ‹f› ‹hf› using ‹h›",
  constructor: "constructor",
  contradiction: "contradiction",
  contrapose: "contrapose ⁅‹h›⁆",
  decide: "decide",
  exact: "exact ‹e›",
  exact_mod_cast: "exact_mod_cast ‹e›",
  exfalso: "exfalso",
  ext: "ext ⁅‹x›⁆",
  field_simp: "field_simp ⁅at ‹h›⁆",
  funext: "funext ‹x›",
  grind: "grind",
  have: "have ‹h› : ‹P›",
  induction: "induction ‹n› with ‹d› ‹hd›",
  "induction'": "induction' ‹n› with ‹d› ‹hd›",
  intro: "intro ⁅‹x› ‹y› …⁆",
  knave_interp: ["knave_interp ⁅at ‹h›⁆", "knave_interp at *"],
  knight_interp: ["knight_interp ⁅at ‹h›⁆", "knight_interp at *"],
  knight_or_knave: "knight_or_knave ‹A› ⁅with ‹hA› ‹hA'›⁆",
  left: "left",
  let: "let ‹x› := ‹e›",
  linarith: "linarith ⁅[‹h₁›, ‹h₂›, …]⁆",
  match: "match ‹x› with | ‹case› => ‹e› | …",
  nlinarith: "nlinarith ⁅[‹h₁›, ‹h₂›, …]⁆",
  norm_cast: "norm_cast ⁅at ‹h›⁆",
  norm_num: "norm_num ⁅[‹h₁›, …]⁆ ⁅at ‹h›⁆",
  obtain: "obtain ‹pattern› := ‹h›",
  omega: "omega",
  positivity: "positivity",
  push: "push Not ⁅at ‹h›⁆",
  push_cast: "push_cast ⁅at ‹h›⁆",
  push_neg: "push_neg ⁅at ‹h›⁆",
  rcases: "rcases ‹h› with ‹pattern›",
  refine: "refine ‹e›",
  repeat: "repeat ‹tactic›",
  revert: "revert ‹h›",
  rewrite: "rewrite [‹h₁›, ← ‹h₂›, …] ⁅at ‹h›⁆",
  rfl: "rfl",
  right: "right",
  ring: "ring",
  ring_nf: "ring_nf ⁅at ‹h›⁆",
  rintro: "rintro ‹pattern›",
  rw: "rw [‹h₁›, ← ‹h₂›, …] ⁅at ‹h›⁆",
  rwa: "rwa [‹h₁›, ← ‹h₂›, …] ⁅at ‹h›⁆",
  set: "set ‹x› := ‹e› ⁅with ‹h›⁆",
  show: "show ‹P›",
  simp: "simp ⁅[‹h₁›, …]⁆ ⁅at ‹h›⁆",
  simp_add: "simp_add",
  simp_all: "simp_all ⁅[‹h₁›, …]⁆",
  simpa: "simpa ⁅[‹h₁›, …]⁆ ⁅using ‹e›⁆",
  specialize: "specialize ‹h› ‹x› …",
  split_ands: "split_ands",
  split_ifs: "split_ifs ⁅with ‹h›⁆",
  subst: "subst ‹h›",
  suffices: "suffices ‹h› : ‹P›",
  symm: "symm ⁅at ‹h›⁆",
  tauto: "tauto",
  trans: "trans ‹B›",
  trivial: "trivial",
  unfold: "unfold ‹f› ⁅at ‹h›⁆",
  use: "use ‹x› ⁅, ‹y› …⁆",
};
// The syntax as HTML: the tactic's name, its fixed words, the things you
// name (italic), and what can be left out (faint, with a tip saying so).
function syntaxHTML(name) {
  const forms = [TACTIC_SYNTAX[name] ?? []].flat();
  if (!forms.length) return "";
  const escS = (x) => x.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
  const line = (f) => escS(f)
    .replace(/^(\S+)/, '<b class="syn-name">$1</b>')
    .replace(/‹([^›]*)›/g, '<i class="syn-hole">$1</i>')
    .replace(/⁅/g, '<span class="syn-opt sym" data-tip="Optional: it can be left out.">').replace(/⁆/g, "</span>");
  return `<div class="lore-sig syntax">${forms.map((f) => `<div>${line(f)}</div>`).join("")}</div>`;
}
// …and as a hint in the typing box: what follows the name (at h, optional).
function syntaxHint(name) {
  const f = [TACTIC_SYNTAX[name] ?? []].flat()[0];
  if (!f) return null;
  const rest = f.replace(/^\S+\s*/, "");
  if (!rest) return null;
  const optional = /^⁅[^⁆]*⁆(\s*⁅[^⁆]*⁆)*$/.test(rest);
  return optional ? rest.replace(/[‹›⁅⁆]/g, "") + " (optional)"
    : rest.replace(/⁅([^⁆]*)⁆/g, "(optional: $1)").replace(/[‹›]/g, "");
}

// Tactics that run another tactic: they need it typed (see importedCard).
const COMBINATORS = new Set(["repeat", "repeat'", "try", "all_goals", "any_goals", "iterate", "focus", "first", "next", "case", "case'", "on_goal"]);

// Faces for the games' own tactics (and a few others) that play as any
// unknown tactic does — on the goal or a fact, Lean says if it fits — so
// they're not in IMPORTED (that would give them its choices), only a name
// and a picture instead of their Lean name twice.
const FACES = {
  knight_or_knave: { title: "Knight or knave", art: "♞ ‹or› ♟", kind: "split", args: "required" },
  knight_interp: { title: "As knights", art: "‹say it with› ♞", kind: "mirror" },
  knave_interp: { title: "As knaves", art: "‹say it with› ♟", kind: "mirror" },
  all_possibilities: { title: "Every case", art: "♞♞ ♞♟ ♟♞ ♟♟", kind: "split", args: "required" },
  repeat: { title: "Again", art: "↻ ‹tactic›", kind: "power" },
  case: { title: "This case", art: "case ‹name› =>", kind: "power", args: "required" },
  simp_add: { title: "Sort sums", art: "a + b + c ‹→› c + a + b", kind: "finish" },
  match: { title: "Case by case", art: "| 0 => … | n + 1 => …", kind: "power", args: "required" },
};
function importedCard(t, level) {
  const meta = IMPORTED[t] ?? FACES[t] ?? { title: t, art: t, kind: "power" };
  const argMode = meta.args ?? "optional";
  const doc = level.tactic_docs?.[t] ?? "";
  const facts = goalFacts;
  const card = {
    name: t, title: meta.title, art: meta.art, kind: meta.kind, small: true, smaller: !!meta.smaller, markdown: true,
    text: meta.text ?? SHORT_TEXTS[t] ?? (firstSentence(doc) || `The ${t} tactic.`), help: doc, plain: meta.plain,
    glowGoal: meta.kind === "finish" || ["constructor", "use", "left", "right"].includes(t),
    usesFacts: ["rw", "rewrite", "rwa", "exact", "obtain", "apply", "cases", "rcases", "cases'", "subst", "specialize"].includes(t),
    choices: null,
  };
  // Whatever else it is, a card that takes arguments has a box to type them
  // in (more specific ones below say what goes there); "optional" ones
  // also play with nothing typed.
  if (argMode !== "none") card.input = { placeholder: syntaxHint(t) ?? (argMode === "optional" ? "arguments (optional)" : "arguments"), optional: argMode === "optional" };
  // (The board shows a * b as a × b: what a move copies from it goes back to
  // Lean as *. Theorems are shown the same way, so they match the board.)
  const mv = (args) => ({ card: t, args: args.replace(/ × /g, " * ") });
  // (plus a few basic rules Rewrite always knows in the Mathlib games — those
  // with our Cancel card — whether or not the game unlocked them: 2 × k is
  // k + k)
  const always = level.cards?.includes("cancel") ? ALWAYS_RULES.filter((r) => !(level.theorems ?? []).some((th) => th.name === r.name)) : [];
  const theorems = [...(level.theorems ?? []), ...always].map((th) => (th.statement ? { ...th, statement: th.statement.replace(/ \* /g, " × ") } : th));
  // The game's equation theorems whose left side appears on the board.
  const theoremsHere = (goal) => {
    const texts = [goal.target, ...goal.hyps.filter((h) => isStatement(h, goal)).map((h) => h.type)];
    return theorems.filter((th) => th.statement && !needsProof(th.statement)).filter((th) => {
      const says = conclusion(th.statement);
      if (!/ = | ↔ /.test(says)) return false;
      const l = sidesOf(says)?.[0];
      if (!l) return false;
      return texts.some((x) => matchPattern(l, binderNames(th.statement), x));
    }).map((th) => th.name);
  };
  if (t === "cancel") {
    // The same thing added on both sides of an equation, cancelled: in the
    // goal or a fact, inside a ∃ or ∀ too (x + 1 = 2 × k + 1 → x = 2 × k).
    card.pickTitle = "Cancel where?";
    const rules = [["b + a = c + a", "b = c", "add_left_inj"], ["a + b = a + c", "b = c", "add_right_inj"]];
    card.choices = (goal) => {
      const places = [{ at: null, text: goal.target },
        ...facts(goal).flatMap((h) => h.names.map((n) => ({ at: n, text: h.type })))];
      const seen = new Set();
      return places.flatMap((p) => rules.flatMap(([from, to, name]) => {
        const m = matchPattern(from, ["a", "b", "c"], p.text);
        if (!m) return [];
        const args = p.at ? `[${name}] at ${p.at}` : `[${name}]`;
        // (what goes: the "+ a" on each side, lit — not the whole equation)
        // (x + 1 = y + 1: the "+ 1" ending each side; 1 + x = 1 + y: the "1 +" starting each)
        const at0 = p.text.indexOf(m.text), [l] = splitTop(m.text, [" = "]) ?? [m.text];
        const lEnd = at0 + l.length, rStart = lEnd + " = ".length, end = at0 + m.text.length;
        const spans = name === "add_left_inj"
          ? [[lEnd - `+ ${m.val.a}`.length, lEnd], [end - `+ ${m.val.a}`.length, end]]
          : [[at0, at0 + `${m.val.a} +`.length], [rStart, rStart + `${m.val.a} +`.length]];
        return seen.has(args) ? [] : (seen.add(args), [{ at: p.at, spans, label: `${m.text} → ${m.fill(to)}`, move: mv(args) }]);
      }));
    };
    card.spent = ({ goal }) => !goal || !card.choices(goal).length;
    // (our own card: no game docs to borrow, so it says what it does)
    card.markdown = false;
    card.text = "Cancel the same thing added on both sides: x + 1 = y + 1 becomes x = y.";
    card.help = "When both sides of an equation have the same thing added — x + 1 = y + 1, or 1 + x = 1 + y — it can go: they're equal exactly when what's left is. Works in the goal or a fact, and inside ∃ or ∀ too.";
  } else if (t === "rw" || t === "rewrite" || t === "rwa") {
    card.pickTitle = "Rewrite with which fact or theorem?";
    // Each way to swap, in each place it can: the goal, or an assumption
    // (`at h`). A fact's swap goes only where its left side appears, so
    // the place usually follows from the fact; a theorem's can't be
    // matched by its text, so it's offered everywhere (the panel asks).
    card.choices = (goal) => {
      const seen = new Set();
      // (one inside a ∃/∀ that touches its variable is played with simp
      // only, which can rewrite there: move.deep)
      const textAt = (at) => (at ? goal.hyps.find((h) => h.names.includes(at))?.type ?? "" : goal.target);
      // (none that changes nothing — add_comm r r on r + r — and one of
      // each change in each place: add_comm 1 x, not also ← add_comm x 1,
      // add_comm and ← add_comm, which all turn 1 + x into x + 1)
      const same = new Set();
      // (Lean's table of the goal's pieces, when it sent one: see GameGoals)
      const tableAt = (at) => (at ? goal.table?.hyps?.[at] : goal.table?.target);
      return swaps(goal).filter((c) => c.label !== `${c.from} → ${c.from}`)
        .map((c) => (c.from && usesBound(textAt(c.at), c.from) ? (exactly(c, textAt(c.at), tableAt(c.at)) ?? deepen(c, textAt(c.at))) : c))
        .filter((c) => !seen.has(c.move.args) && seen.add(c.move.args))
        .filter((c) => { const k = `${c.at ?? ""}|${c.label}`; return !same.has(k) && same.add(k); });
    };
    // A swap inside a ∃/∀, of exactly the piece picked, when Lean's table
    // says how to reach it: conv => enter [1, k, 2]; rw [two_mul] changes
    // that 2 × k and no other. (The piece: the first in the table whose
    // text is what the option matched — the board's text, × for *.)
    const exactly = (c, text, table) => {
      if (!table?.pieces) return null;
      const at = text.indexOf(c.from);
      const piece = table.pieces.filter((p) => p.path && boardText(table.text.slice(p.s, p.e), true) === c.from)
        .sort((a, b) => a.s - b.s)[0];
      if (!piece || at < 0) return null;
      return { ...c, spans: [[at, at + c.from.length]], move: { ...c.move, conv: piece.path, ...(piece.funs ? { funs: piece.funs } : {}) } };
    };
    // A swap inside a ∃/∀ (deep): played with simp only, and with no
    // argument naming the binder's own variable — that name means nothing
    // outside it (mul_comm 2 k → mul_comm 2; one in the middle → _).
    const deepen = (c, text) => {
      const bound = boundAt(text, Math.max(0, text.indexOf(c.from)));
      const named = (a) => bound.some((n) => new RegExp(`(?<![\\p{L}\\p{N}_'])${reEsc(n)}(?![\\p{L}\\p{N}_'])`, "u").test(a));
      const args = c.move.args.replace(/^\[(←\s*)?([^\s\]]+)((?:\s+(?:\([^()]*\)|[^\s\]]+))*)\]/, (all, rev, th, rest) => {
        const parts = [...rest.matchAll(/\([^()]*\)|[^\s]+/g)].map((x) => (named(x[0]) ? "_" : x[0]));
        while (parts.at(-1) === "_") parts.pop();
        return `[${rev ?? ""}${[th, ...parts].join(" ")}]`;
      });
      // (simp only changes every place its rule fits, not just this one:
      // mul_comm 2 turns 2 × k and 2 × r — so all of them light up)
      let spans;
      if (c.rule) {
        const keep = Object.fromEntries(c.rule.given.filter((g) => !named(c.rule.val[g] ?? "")).map((g) => [g, c.rule.val[g]]));
        const side = fillIn(c.rule.side, keep), open = c.rule.vars.filter((v) => !(v in keep));
        const texts = [...new Set(matchAll(side, open, text).map((m) => m.text))];
        spans = texts.flatMap((t) => { const out = []; for (let i = text.indexOf(t); i >= 0; i = text.indexOf(t, i + 1)) out.push([i, i + t.length]); return out; });
      }
      return { ...c, ...(spans?.length ? { spans } : {}), move: { ...c.move, args, deep: true } };
    };
    const swaps = (goal) => {
      const places = [{ at: null, text: goal.target },
        ...facts(goal).flatMap((h) => h.names.map((n) => ({ at: n, text: h.type })))];
      const at = (p, args) => (p.at ? `${args} at ${p.at}` : args);
      const rules = facts(goal).flatMap((h) => h.names.flatMap((n) => {
        const sides = rewriteSides(h.type);
        if (sides) {
          const [l, r] = sides;
          return [{ tag: n, fact: n, from: l, to: r, args: `[${n}]` },
            { tag: `← ${n}`, fact: n, from: r, to: l, args: `[← ${n}]`, reverse: true }];
        }
        // ¬Q says Q is False (and any other statement says it's True): swap it in
        if (!isStatement(h, goal)) return [];
        const not = h.type.match(/^¬\s*(.*)$/);
        const what = not ? unparen(not[1]) : h.type;
        return [{ tag: n, fact: n, from: what, to: not ? "False" : "True", args: `[${not ? "eq_false" : "eq_true"} ${n}]` }];
      }));
      return [
        ...rules.flatMap((r) => places.filter((p) => p.at !== r.fact && mentions(p.text, r.from)).map((p) => ({
          tag: r.tag, fact: r.fact, from: r.from, at: p.at, label: `${r.from} → ${r.to}`,
          move: { ...mv(at(p, r.args)), ...(r.reverse ? { reverse: true } : {}) },
        }))),
        // a definition, where it appears: rw [dot] says what dot means
        ...(level.definitions ?? []).filter((d) => !d.opaque && !NOT_UNFOLDABLE.has(d.name.replace(/[«»]/g, ""))).flatMap((d) => {
          const short = d.name.split(".").pop();
          return places.filter((p) => mentions(p.text, short))
            .map((p) => ({ tag: d.name, at: p.at, from: short, label: `${short} → what it means`, move: mv(at(p, `[${d.name}]`)) }));
        }),
        // theorems that state an equation (or ↔) can swap too, either way
        // (split at ↔ before =: `s.card = 1 ↔ ∃ a, …`). Its variables are
        // a pattern: offered where it matches, labelled with what it finds
        // there (P or False → P). One that needs a proof first
        // (max_eq_right's h : a ≤ b) takes a fact that says it, which also
        // says what its variables are.
        ...theorems.filter((th) => th.statement).flatMap((th) => {
          const says = conclusion(th.statement);
          if (!/ = | ↔ /.test(says)) return [];
          const sides = sidesOf(says);
          if (!sides) return [];
          const [l, r] = sides;
          const vars = binderNames(th.statement);
          const given = explicitArgs(th.statement);
          const ways = [];  // [{ val, args }]: how to fill it in
          const proofs = given.filter((a) => a.proof);
          if (!proofs.length) ways.push({ val: {}, args: "" });
          else if (proofs.length === 1) {
            for (const f of facts(goal).filter((h) => isStatement(h, goal))) {
              const m = matchPattern(unparen(proofs[0].type), vars, unparen(f.type), true);
              if (!m) continue;
              ways.push({ val: m.val, args: given.map((a) => (a.proof ? f.names[0] : m.val[a.name] !== undefined ? arg(m.val[a.name]) : "_")).join(" ") });
            }
          }
          // (one that's told what to swap — add_comm a b — is offered at
          // each place it fits, by name: add_comm a b, add_comm (a + b) c…)
          // (and plain, add_comm: the first place it fits — below)
          const terms = given.filter((a) => !a.proof);
          const named = !proofs.length && terms.length ? places.flatMap((p) => [[l, r, ""], [r, l, "← "]].flatMap(([a, b, rev]) =>
            matchAll(a, vars, p.text).flatMap((m) => {
              if (!terms.every((x) => m.val[x.name] !== undefined)) return [];
              const name = `${th.name} ${terms.map((x) => arg(m.val[x.name])).join(" ")}`;
              return [{ tag: `${rev}${name}`, at: p.at, from: m.text, label: `${m.text} → ${fillIn(b, m.val)}`,
                rule: { side: a, vars, val: m.val, given: terms.map((x) => x.name) },
                move: { ...mv(at(p, `[${rev}${name}]`)), ...(rev ? { reverse: true } : {}) } }];
            }))) : [];
          return [...named, ...ways.flatMap(({ val, args }) => {
            const open = vars.filter((v) => val[v] === undefined);
            const name = args ? `${th.name} ${args}`.replace(/( _)+$/, "") : th.name;
            return places.flatMap((p) => [[l, r, ""], [r, l, "← "]].flatMap(([a, b, rev]) => {
              const m = matchPattern(fillIn(a, val), open, p.text);
              if (!m) return [];
              return [{ tag: `${rev}${name}`, at: p.at, from: m.text, label: `${m.text} → ${m.fill(fillIn(b, val))}`,
                rule: { side: fillIn(a, val), vars: open, val: {}, given: [] },
                move: { ...mv(at(p, `[${rev}${name}]`)), ...(rev ? { reverse: true } : {}) } }];
            }));
          })];
        }),
      ];
    };
    // (each also a place in the goal, where it rewrites: every whole
    // occurrence of what it replaces, so the arrow can point at Antitone
    // in the formula itself, not only at the bar)
    const listed = card.choices;
    card.choices = (goal, ms) => listed(goal, ms).map((c) => (c.at || !c.from || c.span || c.spans ? c
      : ((sp) => (sp.length ? { ...c, spans: sp } : c))(occurrences(goal.target, c.from))));
    card.input = { placeholder: "or type: h1, ← h2 at h3", toArgs: (v) => (v.startsWith("[") ? v : v.replace(/^(.*?)(\s+at\s+.*)?$/, "[$1]$2")),
      suggest: (goal) => [...facts(goal).flatMap((h) => h.names), ...theorems.map((th) => th.name)] };
  } else if (t === "exact") {
    card.pickTitle = "Which fact?";
    card.factTitle = "Click the fact that says exactly what the goal says — or type a term below.";
    // A fact; or a proof built from what's on the board (h.1, h ha, ⟨a, b⟩,
    // Or.inr hr — see proofs); or a theorem whose conclusion is the goal,
    // filled in from the board.
    card.choices = (goal) => {
      const fs = facts(goal);
      const target = unparen(goal.target);
      const names = new Set(goal.hyps.flatMap((h) => h.names));
      const built = proofs(target, goal.hyps, 3).map((term) => {
        const head = term.match(/^\(?([^\s.()⟨]+)/)?.[1];
        return { tag: term, ...(names.has(head) ? { fact: head } : {}), label: goal.target, move: mv(term) };
      });
      // (what gives exactly the goal first: clicking a fact picks that;
      // each move once)
      const seen = new Set();
      return [
        ...built,
        ...fs.flatMap((h) => h.names.filter((n) => !built.some((b) => b.tag === n))
          .map((n) => ({ tag: n, fact: n, label: h.type, move: mv(n) }))),
        ...theorems.flatMap((th) => {
          const a = fillTheorem(th, goal.target, goal.hyps);
          return a === null ? [] : [{ tag: a ? `${th.name} ${a}` : th.name, label: goal.target, move: mv(a ? `${th.name} ${a}` : th.name) }];
        }),
      ].filter((c) => !seen.has(c.move.args) && seen.add(c.move.args));
    };
    card.input = { placeholder: "or type a term, e.g. dvd_trans_int x y z h1 h2",
      suggest: (goal) => [...theorems.map((th) => th.name), ...goal.hyps.flatMap((h) => h.names)] };
  } else if (t === "obtain") {
    card.pickTitle = "Unpack which fact?";
    card.factTitle = "Click a fact above to unpack it.";
    // ∃ / ∣ (which means ∃ k, b = a * k): a witness and its equation; ∧: both halves.
    card.choices = (goal) => facts(goal).flatMap((h) => h.names.flatMap((n) => {
      // (by its outermost connective: see topConnective)
      const top = topConnective(h.type);
      // (x ∈ ⋃₀ F is ∃ t ∈ F, x ∈ t underneath)
      if (top === "∃" || top === "∣" || /^[^∀∃]*∈ ⋃/.test(h.type)) {
        // (named as it says: ∃ t ∈ F, … gives t and ht; x ∈ ⋃₀ F, t too)
        const bound = h.type.match(/^∃\s*\(?([^\s,:()]+)/)?.[1] ?? (top === "∣" ? null : "t");
        const [k, hk] = bound ? freshNames(goal, [bound, `h${bound}`]) : freshPair(goal);
        return [{ tag: n, fact: n, label: `${h.type}  ⟶  ${k}, ${hk}`, move: mv(`⟨${k}, ${hk}⟩ := ${n}`) }];
      }
      if (top === "∧" || top === "↔") {
        const [a, b] = freshNames(goal, [`${n}a`, `${n}b`]);
        return [{ tag: n, fact: n, label: `${h.type}  ⟶  ${a}, ${b}`, move: mv(`⟨${a}, ${b}⟩ := ${n}`) }];
      }
      if (top === "∨") {
        // two cases, the assumption keeping its name in each
        return [{ tag: n, fact: n, label: `${h.type}  ⟶  two cases`, move: mv(`${n} | ${n} := ${n}`) }];
      }
      // (an ∃ underneath its name: Nonempty X has some x : X in it; Even n is
      // ∃ r, n = r + r, Odd n ∃ k, n = 2 * k + 1; S.Nonempty, some x ∈ S)
      const u = unparen(h.type);
      const ne = u.match(/^Nonempty\s+\(?([^\s()]+)/);
      if (ne) {
        const [x] = freshNames(goal, [/^\p{L}/u.test(ne[1]) ? ne[1][0].toLowerCase() : "x"]);
        return [{ tag: n, fact: n, label: `${h.type}  ⟶  ${x}`, move: mv(`⟨${x}⟩ := ${n}`) }];
      }
      const named = /^(Even|Odd)\s/.test(u) ? (u.startsWith("Even") ? "r" : "k") : /\.Nonempty$/.test(u) ? "x" : null;
      if (named) {
        const [k, hk] = freshNames(goal, [named, `h${named}`]);
        return [{ tag: n, fact: n, label: `${h.type}  ⟶  ${k}, ${hk}`, move: mv(`⟨${k}, ${hk}⟩ := ${n}`) }];
      }
      return [];
    }));
    // …and all the way down at once: ∃ s ∈ A, ∃ f, P ∧ Q gives ⟨s, hs, f, h1, h2⟩
    const flat = (goal, type) => {
      const taken = new Set(goal.hyps.flatMap((h) => h.names));
      const fresh = (b) => { let k = b, i = 1; while (taken.has(k)) k = b + i++; taken.add(k); return k; };
      const walk = (t) => {
        t = unparen(t);
        const ex = t.match(/^∃\s*\(?([^\s,:()]+)\s*(?::\s*[^,()]+)?\)?\s*(?:([∈≥>≤<⊆])\s*[^,]+?)?,\s*(.*)$/);
        if (ex) return [fresh(ex[1]), ...(ex[2] ? [fresh(`h${ex[1]}`)] : []), ...walk(ex[3])];
        const both = splitTop(t, [" ∧ ", " and "]);
        if (both) return [...walk(both[0]), ...walk(both[1])];
        return [fresh("h")];
      };
      return walk(type);
    };
    const one = card.choices;
    card.choices = (goal) => [...one(goal), ...facts(goal).flatMap((h) => {
      const names = flat(goal, h.type);
      return names.length > 2 ? h.names.map((n) => ({ tag: `${n}, fully`, fact: n, label: `${h.type}  ⟶  ${names.join(", ")}`, move: mv(`⟨${names.join(", ")}⟩ := ${n}`) })) : [];
    })];
  } else if (t === "unfold") {
    card.pickTitle = "Look inside which definition, where?";
    // a definition appears where its name — or a piece of its notation — does
    // (not a type, logic's own words or a constructor — False, Fin,
    // Nonempty, Nat.succ, Set: there's no definition to look inside)
    const defs = (level.definitions ?? []).filter((d) => !d.opaque && !NOT_UNFOLDABLE.has(d.name.replace(/[«»]/g, ""))).map((d) => ({
      name: d.name, marks: [d.name.split(".").pop(), ...(level.notations?.[d.name] ?? []).filter((p) => p.length > 1 || /[^\w(),]/.test(p))],
    }));
    const shows = (text, d) => d.marks.some((m) => text.includes(m));
    card.choices = (goal) => defs.flatMap((d) => {
      const here = [
        ...(shows(goal.target, d) ? [{ label: `${d.name} in the goal`, move: mv(d.name) }] : []),
        ...facts(goal).filter((h) => shows(h.type, d)).flatMap((h) =>
          h.names.map((n) => ({ tag: n, fact: n, label: `${d.name} in ${n}`, move: mv(`${d.name} at ${n}`) }))),
      ];
      // in more than one place: all of them at once, too
      return here.length > 1 ? [...here, { label: `${d.name} everywhere`, move: mv(`${d.name} at *`) }] : here;
    });
  } else if (["simp", "simp_all", "norm_num", "field_simp", "dsimp", "simpa", "linarith", "nlinarith"].includes(t)) {
    // Bare, as before (just play it) — or told what to use: your facts, or
    // the definitions on the board (norm_num [dot, cross]); and (simp,
    // norm_num…) where: the goal or a fact.
    card.pickTitle = "";
    const defs = (level.definitions ?? []).filter((d) => !d.opaque && !NOT_UNFOLDABLE.has(d.name.replace(/[«»]/g, "")))
      .map((d) => ({ name: d.name, short: d.name.split(".").pop() }));
    const somewhere = !["simp_all", "linarith", "nlinarith", "simpa"].includes(t);
    card.choices = (goal) => {
      const fs = facts(goal).filter((h) => isStatement(h, goal));
      // (what's said, not what things are: p : Vec doesn't make Vec one)
      const board = [goal.target, ...fs.map((h) => h.type)].join(" ");
      // (and the ones made here, on the board: f : ℤ → ℤ := fun x ↦ x - 1)
      const local = goal.hyps.filter((h) => / := /.test(h.type)).flatMap((h) => h.names)
        .filter((n) => mentions(board, n)).map((n) => ({ name: n, short: n }));
      const here = [...defs.filter((d) => mentions(board, d.short)), ...local];
      // the game's theorems that fit somewhere here (norm_num [partial_xy])
      const fits = theoremsHere(goal);
      const places = [{ at: null }, ...(somewhere ? fs.flatMap((h) => h.names.map((n) => ({ at: n }))) : [])];
      const sets = [
        ...(fs.length ? [{ tag: "your facts", names: (at) => fs.flatMap((h) => h.names).filter((n) => n !== at) }] : []),
        ...(here.length ? [{ tag: "definitions here", names: () => here.map((d) => d.name) }] : []),
        ...(fits.length ? [{ tag: "theorems that fit", names: () => fits }] : []),
        ...(fits.length && here.length ? [{ tag: "definitions & theorems", names: () => [...here.map((d) => d.name), ...fits] }] : []),
        ...(somewhere ? [{ tag: t, names: () => [] }] : []),
      ];
      // One fact used on another (simp [AKnight] at stA): a simple fact —
      // A.isKnight, ¬A.isKnight, A ∈ Knave, no and/or/if in it — where
      // what it says appears. (Dropping the fact there plays it.)
      const said = (h) => unparen(h.type.trim().replace(/^¬\s*/, ""));
      const simple = somewhere ? fs.filter((h) => !topConnective(said(h)) && !/^[∀∃]/.test(said(h)) && said(h).length > 1) : [];
      const pairs = simple.flatMap((f) => f.names.flatMap((n) => [
        ...(goal.target.includes(said(f)) ? [{ at: null }] : []),
        ...fs.filter((h) => h !== f && h.type.includes(said(f))).flatMap((h) => h.names.map((m) => ({ at: m }))),
      ].map((p) => ({ tag: n, fact: n, at: p.at, label: `${n} used in ${p.at ?? "the goal"}`, move: mv(`[${n}]${p.at ? ` at ${p.at}` : ""}`) }))));
      return [...sets.flatMap((set) => places.flatMap((p) => {
        const ns = set.names(p.at);
        if (set.tag !== t && !ns.length) return [];
        if (set.tag === t && !p.at) return [];  // (bare in the goal: that's just playing it)
        const args = `${ns.length ? `[${ns.join(", ")}]` : ""}${p.at ? ` at ${p.at}` : ""}`.trim();
        return [{ tag: set.tag, at: p.at, label: ns.length ? ns.join(", ") : "", move: mv(args) }];
      })), ...pairs];
    };
    // linarith adds up your facts — all of them, unasked: linarith [h] is
    // just linarith, and definitions or rewrite rules mean nothing to it. So
    // it just plays (a hint, sq_nonneg x say, can be typed).
    if (t === "linarith" || t === "nlinarith") card.choices = null;
  } else if (t === "knight_or_knave") {
    // Knights and Knaves: split on one islander — a knight in one case, a
    // knave in the other. Who: anyone the board mentions (A.isKnight,
    // A ∈ Knave, A said …) or has (x : Inhabitant).
    card.pickTitle = "Split on whom?";
    card.choices = (goal) => islanders(goal).map((p) => {
      const [k, n] = freshNames(goal, [`${p}Knight`, `${p}Knave`]);
      return { tag: p, label: `${p}: knight or knave?`, move: mv(`${p} with ${k} ${n}`) };
    });
  } else if (t === "all_possibilities") {
    // every case for x: one goal for each islander x could be
    card.pickTitle = "Every case for whom?";
    card.choices = (goal) => goal.hyps.filter((h) => /^Inhabitant'?$|^Islander$/.test(h.type.trim()))
      .flatMap((h) => h.names.map((n) => ({ tag: n, label: `every islander ${n} could be`, move: mv(n) })));
  } else if (["push_neg", "push", "ring_nf", "norm_cast", "push_cast", "contrapose", "contrapose!", "symm"].includes(t) || !IMPORTED[t]) {
    // Where: the goal (just play it) or a fact — push_neg at hf. (A game's
    // own tactic, Knights' knave_interp say, too: Lean says if it fits.)
    // symm: only on an =, ≠ or ↔ — the goal by default, aimed at as a
    // whole, or a fact. (contrapose takes the fact's name, no "at".)
    // The goal (the default: aimed at as a whole) or a fact, each only
    // where the tactic has something to work on (WORKS_ON).
    card.pickTitle = "";
    const fits = WORKS_ON[t] ?? (() => true);
    const goalFits = t.startsWith("contrapose") ? (x) => headOf(x) === "→" : fits;
    // (Robo's push says what it pushes: push Not, push Not at h)
    const what = t === "push" ? "Not " : "";
    const at = (n) => (t.startsWith("contrapose") ? n : `${what}at ${n}`);
    card.choices = (goal) => [
      ...(goalFits(goal.target) ? [{ tag: "the goal", label: "", span: [0, goal.target.length], move: what ? mv(what.trim()) : { card: t } }] : []),
      ...facts(goal).filter((h) => fits(h.type)).flatMap((h) => h.names.map((n) => ({ tag: at(n), fact: n, label: h.type, move: mv(at(n)) }))),
    ];
    // (one that runs another tactic — repeat, try — needs it typed: repeat
    // constructor; bare, or at h, it means nothing — and the server won't play it)
    // (match and case: typed whole — match b with | false => … | true => …;
    // the goal or "at h" mean nothing to them)
    if (t === "match" || t === "case") card.choices = null;
    if (COMBINATORS.has(t)) {
      card.choices = null;
      card.input = { placeholder: `the tactic to ${t === "try" ? "try" : "run"}, e.g. constructor` };
    }
  } else if (t === "use") {
    card.pickTitle = "";
    // Hovering it shows what it takes away: the ∃ x at the front of the
    // goal. Nonempty X and S.Nonempty are shown as the ∃ they secretly are.
    card.preview = usePreview;
    // (a value, not a statement: the keyboard offers sums, not logic)
    card.input = { placeholder: (goal) => usePlaceholder(goal.target), term: true,
      // (chips: the values on the board — numbers, points, lines, functions —
      // of the ∃'s type when it says, else any; never facts or types)
      suggest: (goal) => {
        const values = goal.hyps.filter((h) => !isStatement(h, goal) && !/^(Type|Sort)\b/.test(h.type.trim())
          && !h.names.some((n) => n.startsWith("inst")));
        const ty = useWitnesses(goal.target).map((w) => w.type).find(Boolean)
          ?? goal.target.match(/^Nonempty (.+)$/)?.[1];
        const same = ty ? values.filter((h) => h.type.trim() === ty.trim()) : [];
        return (same.length ? same : values).flatMap((h) => h.names);
      } };
  } else if (t === "have") {
    card.pickTitle = "";
    card.input = { placeholder: "name : statement, e.g. h1 : 17 ≡ 2 (mod 5)" };
  } else if (t === "intro" || t === "rintro") {
    // (hovering lights what it takes: the ∀ x : T, or the A →, one per name)
    card.preview = forallPreview;
    card.countArgs = countNames;
    // One step — named the way the games name them (P gives p, W → Q gives
    // wq, ¬(A ∈ Knave) AKnave). (Not everything at once too: intro x h is
    // just two intros, and the box takes several names for that.)
    card.choices = (goal) => {
      const steps = intros(goal);
      if (!steps.length) return [];
      return [{ label: `${t} ${steps[0].join(" ")}`, move: mv(steps[0].join(" ")) }];
    };
    card.input = { placeholder: "names, e.g. x hx", optional: true };
  } else if (t === "apply") {
    // Work back from: a fact (click it in You), a function on the board, or
    // one of the game's theorems (listed). Not a number: `apply x` with
    // x : ℝ means nothing.
    const sort = (h) => /^(Prop|Type|Sort)\b/.test(h.type);
    // (a goal about something defined on the board whose value Lean doesn't
    // show — f : ℤ → ℤ := ⋯ — can't be matched against: any theorem of the
    // goal's shape might fit, StrictMono.add for StrictMono f)
    const hidden = (goal) => goal.hyps.some((h) => /:= ⋯/.test(h.type) && h.names.some((n) => mentions(goal.target, n)));
    // (inside the goal only where the level also deals refine: a harder
    // level, where that reach is fair — on easy ones it'd do too much)
    const deep = (level.cards ?? []).includes("refine");
    // (> is < read the other way, ≥ is ≤: x > 0 fits 0 < x)
    // (and as Lean writes its binders: the board's ∀ k : ℕ, … is ∀ (k : ℕ), …)
    const flipped = (t) => t.replace(/(?<![=-])>/g, "<").replace(/≥/g, "≤")
      .replace(/([∀∃])\s*([^\s(,:∈][^,:()∈]*?)\s*:\s*([^,]+?),/gu, "$1 ($2 : $3),")
      // ((x : A) → B x is ∀ (x : A), B x; (g ∘ f) x is g (f x); id x is x)
      .replace(/^\(([^():]+) : ([^()]+)\) → /u, "∀ ($1 : $2), ")
      .replace(/\(([\p{L}_][\p{L}\p{N}_'₀-₉]*) ∘ ([\p{L}_][\p{L}\p{N}_'₀-₉]*)\) ([\p{L}_][\p{L}\p{N}_'₀-₉]*)/gu, "$1 ($2 $3)")
      .replace(/\bid ([\p{L}_][\p{L}\p{N}_'₀-₉]*)/gu, "$1");
    // Can a fact end in the goal? (¬P, a ≠ b, x ∉ S are … → False: they
    // end in False; A ⊆ B is ∀ x, x ∈ A → x ∈ B: it ends in an x ∈ B)
    // (a definition applied — surjective_v K V W T, RegularPath c a b — may
    // unfold to anything; a goal with a ?hole in it may be anything)
    const unfolds = (type, goal) => {
      // (what it ends in: tr : P n.succ → P 0 ends in P 0, P a definition)
      let t = unparen(type.trim());
      for (let sp; (sp = splitTop(t, [" → "])); ) t = unparen(sp[1]);
      const f = t.match(/^([\p{L}_][\p{L}\p{N}_'.₀-₉]*)\s+\S/u);
      return headOf(t) === "atom" && !!f
        && !goal.hyps.some((h) => h.names.includes(f[1]) && !/ := /.test(h.type));
    };
    const factFits = (type, target, defs, goal) =>
      // (and a goal that's a ¬ — x ∉ t, t ∈ Gᶜ, P → False — is … → False:
      // anything that gets to False, or unfolds there, may fit it)
      /\?|[¬∉ᶜ]|→ False$/.test(target)
      || (unparen(target.trim()) === "False" && /[¬≠∉⊆ᶜ]/.test(type))
      || (/[⊆⋂∩]/.test(type) && /∈/.test(target))
      || unfolds(type, goal)
      || theoremFits(flipped(type), flipped(target), defs);
    // (what the board's own definitions say: f := fun x ↦ …)
    const defined = (goal) => goal.hyps.filter((h) => / := /.test(h.type)).map((h) => h.type.split(" := ").slice(1).join(" := ")).join(" ");
    card.choices = (goal) => [
      // (a fact on the whole goal — or, when it doesn't end in the goal but
      // in a piece of it, on that piece: P → B on the B of A ∧ B, apply
      // And.imp_right h)
      // (a fact, or a function — not a point, a line, a number, an instance)
      // (a value — a sequence a : ℕ → ℝ, a function f — only where the goal
      // is a value too, Bool say: it gives a number, never a proof)
      ...goal.hyps.filter((h) => !sort(h) && !h.names.some((n) => n.startsWith("inst"))
          && (isStatement(h, goal) && !isThing(h) ? true
            : /→/.test(h.type) && !isStatement({ names: [], type: goal.target }, goal)))
        .flatMap((h) => h.names.flatMap((n) => {
          const ins = (deep ? insideGoal(n, h.type, goal.target) : [])
            .map((w) => ({ tag: `${n} inside`, fact: n, inside: true, piece: w.piece, label: w.goal, move: mv(w.term) }));
          const whole = { tag: n, fact: n, label: h.type, move: mv(n) };
          // (a fact whole only where what it ends in can be the goal — as
          // for theorems: hε : ε > 0 never gives |a n| < ε)
          const fits = !isStatement(h, goal) || hidden(goal) || factFits(h.type.split(" := ")[0], goal.target, defined(goal), goal);
          return ins.length && !canWorkBack(h.type, goal.target) ? ins : fits ? [whole, ...ins] : ins;
        })),
      // the goal's own shape: an "or" from one side, a pair from both…
      ...(() => {
        const t = unparen(goal.target);
        const out = [];
        const or = splitTop(t, [" ∨ ", " or "]), sum = !or && splitTop(t, [" ⊕ "]);
        if (or) out.push(["Or.inl", or[0]], ["Or.inr", or[1]]);
        if (sum) out.push(["Sum.inl", sum[0]], ["Sum.inr", sum[1]]);
        if (splitTop(t, [" ∧ ", " and "])) out.push(["And.intro", "both"]);
        if (splitTop(t, [" ↔ "])) out.push(["Iff.intro", "both ways"]);
        return out.map(([n, what]) => ({ tag: n, label: what, move: mv(n) }));
      })(),
      // …a part of a fact that ends in the goal (apply h.1, for h : (A → B) ∧ C)
      ...facts(goal).flatMap((h) => h.names.flatMap((n) => parts(n, h.type)
        .filter((p) => { const sp = splitTop(unparen(p.type), [" → "]); return sp && unparen(sp[1]).endsWith(unparen(goal.target)); })
        .map((p) => ({ tag: p.term, fact: n, label: p.type, move: mv(p.term) })))),
      // …a theorem, forwards: one whose premise a fact says (apply succ_inj at hd)
      ...theorems.filter((th) => th.statement).flatMap((th) => {
        const ps = explicitArgs(th.statement).filter((a) => a.proof);
        if (ps.length !== 1) return [];
        const vars = binderNames(th.statement);
        return facts(goal).flatMap((f) => {
          const m = matchPattern(unparen(ps[0].type), vars, unparen(f.type), true);
          return m ? f.names.map((n) => ({ tag: `${th.name} at ${n}`, at: n, label: `${n} becomes ${fillIn(conclusion(th.statement), m.val)}`,
            move: mv(`${th.name} at ${n}`) })) : [];
        });
      }),
      // forwards: h : A → B used on a fact saying A (apply h at ha)
      ...facts(goal).flatMap((h) => {
        const s = splitTop(unparen(h.type), [" → "]);
        if (!s) return [];
        return facts(goal).filter((f) => f !== h && unparen(f.type) === unparen(s[0])).flatMap((f) =>
          h.names.map((n) => ({ tag: `${n} at ${f.names[0]}`, at: f.names[0], label: `${f.names[0]} becomes ${s[1]}`, move: mv(`${n} at ${f.names[0]}`) })));
      }),
      // …a theorem that can end in the goal (what it says, or what's left after
      // its ∀s and premises: apply leaves those as goals)
      ...theorems.filter((th) => !th.statement || (endsIn(conclusion(th.statement), goal.target) && (hidden(goal)
        || theoremFits(th.statement, goal.target, goal.hyps.filter((h) => / := /.test(h.type)).map((h) => h.type.split(" := ").slice(1).join(" := ")).join(" ")))))
        .map((th) => ({ tag: th.name, label: conclusion(th.statement ?? "") || th.doc || "", move: mv(th.name) })),
    ];
    card.factTitle = "Click a fact above to work back from it.";
    card.factOrTitle = "Click a fact above to work back from it, or a theorem:";
    // Why working back from a fact didn't work, in plain words, when its
    // shape says so: it doesn't end in the goal (and with an if to prove,
    // intro comes first). Parts: [words, maths, words…]. (Nothing when it
    // looks as if it should fit: then only Lean knows why.)
    card.why = (goal, move) => {
      const h = goal.hyps.find((x) => x.names.includes(move.args?.trim()));
      if (!h || /^(Prop|Type|Sort)\b/.test(h.type)) return null;
      const u = unparen(h.type), asIf = u.startsWith("¬") ? `${u.slice(1).trim()} → False` : h.type;
      if (u === unparen(goal.target) || canWorkBack(asIf, goal.target)) return null;
      let end = unparen(asIf);
      for (let n = 0; n < 12; n++) {
        if (end.startsWith("∀")) { const b = forallBody(end); if (b == null) break; end = unparen(b); continue; }
        const sp = splitTop(end, [" → "]);
        if (!sp) break;
        end = unparen(sp[1]);
      }
      const parts = end === u
        ? [`${move.args.trim()} says`, h.type, ", which isn't what you're proving,", goal.target, ". Apply works back from a fact that ends in what you're proving."]
        : [`${move.args.trim()} ends in`, end, ", but you're proving", goal.target, ". Apply works back from a fact that ends in what you're proving."];
      const imp = !unparen(goal.target).startsWith("∀") && splitTop(unparen(goal.target), [" → "]);
      const ins = deep && insideGoal(move.args.trim(), h.type, goal.target)[0];
      if (ins) { parts[parts.length - 1] += " But the goal has"; parts.push(ins.piece, "inside it: drop the fact on that part."); return parts; }
      if (imp) { parts[parts.length - 1] += " Here, play intro first: take"; parts.push(imp[0], "as given, and then prove", imp[1], "."); }
      return parts;
    };
    card.input = { placeholder: "e.g. h1 at h2, or a theorem with arguments",
      suggest: (goal) => [...goal.hyps.filter((h) => !sort(h) && (!isThing(h) || h.type.includes("→"))).flatMap((h) => h.names),
        ...theorems.map((th) => th.name)] };
  } else if (t === "specialize") {
    card.pickTitle = "Plug what into which fact?";
    // h : ∀ n ≥ N, P n with something on the board: h m (and, given a fact
    // m ≥ N, h m hm); h : A → B with a fact saying A: h ha.
    card.choices = (goal) => {
      const fs = facts(goal);
      return fs.flatMap((h) => h.names.flatMap((n) => {
        const t = unparen(h.type);
        const imp = !t.startsWith("∀") && splitTop(t, [" → "]);
        if (imp) {
          const pf = proofs(imp[0], goal.hyps, 1)[0];
          return pf ? [{ tag: `${n} ${arg(pf)}`, fact: n, label: imp[1], move: mv(`${n} ${arg(pf)}`) }] : [];
        }
        // ∀ x, … / ∀ x y, … / ∀ x ≥ N, … / ∀ (x : T), …
        const m = t.match(/^∀\s*\(?([^\s,:()]+)((?:\s+[^\s,:()≥>≤<∈]+)*)\s*(?::\s*([^,()]+))?\)?\s*(?:([≥>≤<∈∉⊆]|≠)\s*([^,]+?))?,\s*(.*)$/);
        if (!m) return [];
        const [, x, more, ty, rel, bound, body] = m;
        // what fits: things of its type (when it says), and the numbers about
        const numeric = !ty || /^(ℕ|ℤ|ℚ|ℝ|ℂ)$/.test(ty.trim());
        const numbers = numeric ? [...new Set([goal.target, ...goal.hyps.map((g) => g.type)].join(" ").match(/(?<![\w.'])\d+(?![\w.])/g) ?? [])].sort((a, b) => a - b) : [];
        const things = [...goal.hyps.filter((g) => !isStatement(g, goal) && (ty ? g.type.trim() === ty.trim() : !g.type.includes("→")))
          .flatMap((g) => g.names), ...numbers];
        const rest = more.trim() ? `∀ ${more.trim()}, ${body}` : body;
        return things.flatMap((v) => {
          const sub = (s) => s.replace(new RegExp(`(?<![\\w'])${reEsc(x)}(?![\\w'])`, "g"), v);
          if (!rel) return [{ tag: `${n} ${v}`, fact: n, label: sub(rest), move: mv(`${n} ${v}`) }];
          const guard = `${v} ${rel} ${bound.trim()}`;
          // (n ≥ N is also written N ≤ n)
          const flip = { "≥": "≤", ">": "<", "≤": "≥", "<": ">" }[rel];
          const pf = proofs(guard, goal.hyps, 1)[0] ?? (flip && proofs(`${bound.trim()} ${flip} ${v}`, goal.hyps, 1)[0]);
          return pf ? [{ tag: `${n} ${v} ${arg(pf)}`, fact: n, label: sub(rest), move: mv(`${n} ${v} ${arg(pf)}`) }]
            : [{ tag: `${n} ${v}`, fact: n, label: `${guard} → ${sub(rest)}`, move: mv(`${n} ${v}`) }];
        });
      }));
    };
    card.input = { placeholder: "e.g. h 3", suggest: (goal) => goal.hyps.flatMap((h) => h.names) };
  } else if (t === "cases" || t === "rcases" || t === "cases'") {
    card.pickTitle = "Split which fact?";
    card.factTitle = "Click a fact to split it into its cases — or type below.";
    card.choices = (goal) => facts(goal).filter((h) => /∧|∨|∃|↔|∣/.test(h.type)).flatMap((h) => h.names.map((n) => {
      const [a, b] = freshNames(goal, [`${n}a`, `${n}b`]);
      const pat = topConnective(h.type) === "∨" ? `${a} | ${b}` : `⟨${a}, ${b}⟩`;
      // (Lean 4's cases takes no names — cases h; Lean names the parts,
      // left and right, or a case each. A game's own cases, nng4's, does.)
      if (t === "cases" && !level.cases_with) return { tag: n, fact: n, label: `${h.type}  ⟶  its parts`, move: mv(n) };
      const args = t === "rcases" ? `${n} with ${pat}` : `${n} with ${a} ${b}`;
      return { tag: n, fact: n, label: `${h.type}  ⟶  ${a}, ${b}`, move: mv(args) };
    }));
    // …or a thing that comes in kinds (a Bool, a number, A ⊕ B): one case each
    const split = card.choices;
    // (not a point of a plane Ω on the board, nor a Line Ω: an arbitrary
    // type has no kinds — but a List Ω does; nor an instance)
    const free = (goal) => new Set(goal.hyps.filter((h) => /^(Type|Sort)\b/.test(h.type.trim())).flatMap((h) => h.names));
    card.choices = (goal) => [...split(goal), ...goal.hyps
      .filter((h) => !isStatement(h, goal) && !/^(Prop|Type|Sort|ℝ|ℚ|ℂ)\b/.test(h.type.trim()) && !h.type.includes("→") && !/^(Set|Finset)\b/.test(h.type))
      .filter((h) => !h.names.some((n) => n.startsWith("inst"))
        && !(h.type.trim().split(/[\s()]+/).some((w) => free(goal).has(w)) && !/^(List|Option|Sum|Prod)\b|⊕|×/.test(h.type.trim())))
      .flatMap((h) => h.names.map((n) => ({ label: `${n} : ${h.type}, case by case`, var: n, from: n, move: mv(n) })))];
  } else if (t === "revert") {
    // (any fact can go back: click it. A variable can too — typed.)
    card.pickTitle = "Put which fact back?";
    card.factTitle = "Click a fact above to put it back into the goal.";
    card.choices = (goal) => facts(goal).flatMap((h) => h.names.map((n) => ({ tag: n, fact: n, label: `${h.type} → …`, move: mv(n) })));
  } else if (t === "subst") {
    card.choices = (goal) => facts(goal).filter((h) => / = /.test(h.type)).flatMap((h) => h.names.map((n) => ({ tag: n, fact: n, label: h.type, move: mv(n) })));
  } else if (t === "induction") {
    card.pickTitle = "Induction on which number?";
    card.usesVars = true;
    card.choices = (goal) => goal.hyps.filter((h) => h.type === "ℕ").flatMap((h) => h.names.map((n) => {
      const [d, hd] = freshNames(goal, ["d", "hd"]);
      return { label: `induction on ${n}`, var: n, from: n, move: mv(`${n} with ${d} ${hd}`) };
    }));
    card.input = { placeholder: "or type, e.g. n with d hd" };
  } else if (t === "induction'") {
    card.pickTitle = "Induction on which number?";
    card.usesVars = true;
    card.choices = (goal) => goal.hyps.filter((h) => h.type === "ℕ").flatMap((h) => h.names.map((n) => {
      const [ih] = freshNames(goal, ["ih"]);
      return { label: `induction on ${n}`, var: n, from: n, move: mv(`${n} with ${n} ${ih}`) };
    }));
  }
  // A card that can't do anything here leaves the hand (and comes back when
  // it can) — judged from the goal's shape: see CANT.
  const cant = CANT[t];
  if (cant && !card.spent) card.spent = ({ goal }) => !!goal && cant(goal);
  // (and one whose list of what it can act on is all it can do, empty)
  else if (ONLY_CHOICES.includes(t) && !card.spent) card.spent = ({ goal }) => !!goal && !card.choices(goal, []).length;
  return card;
}

// A card's text: the first sentence of the tactic's doc, as plain text.
const TEX = { "\\exists": "∃", "\\forall": "∀", "\\mid": "∣", "\\equiv": "≡", "\\land": "∧", "\\wedge": "∧",
  "\\lor": "∨", "\\neg": "¬", "\\to": "→", "\\cdot": "·", "\\le": "≤", "\\ge": "≥", "\\ne": "≠" };
function firstSentence(md) {
  const plain = md.replace(/^\s*#+ .*$/gm, "").replace(/\\[a-zA-Z]+/g, (c) => TEX[c] ?? "").replace(/\*\*|`|\$|#+ /g, "").replace(/\s+/g, " ").trim();
  const m = plain.match(/^.{10,120}?[.!?](\s|$)/);
  return m ? m[0].trim() : plain.slice(0, 100).replace(/\s\S*$/, "") + "…";
}

// Does `text` mention `part` as a whole (so y isn't found inside y')?
// Where part appears whole in text: [start, end) of each.
function occurrences(text, part) {
  const out = [], edge = (ch) => !ch || !/[\w'₀-₉]/.test(ch);
  if (!part) return out;
  for (let j = text.indexOf(part); j >= 0; j = text.indexOf(part, j + 1)) {
    if (edge(text[j - 1]) && edge(text[j + part.length])) out.push([j, j + part.length]);
  }
  return out;
}
function mentions(text, part) {
  const i = text.indexOf(part);
  if (i < 0 || !part) return false;
  const edge = (ch) => !ch || !/[\w'₀-₉]/.test(ch);
  for (let j = i; j >= 0; j = text.indexOf(part, j + 1)) {
    if (edge(text[j - 1]) && edge(text[j + part.length])) return true;
  }
  return false;
}
