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

const isEquality = (h) => h.type.includes(" = ");
// A hypothesis that is just a thing (a number, a sequence), not a fact about one.
const isThing = (h) => /^(ℕ|ℝ|ℤ|ℚ|ℕ → ℝ|Prop)$/.test(h.type.trim());

// ---------- reading the goal ----------
// A small parser for the terms here: names, numbers, succ x, + and × (or *),
// brackets, and one "=". Every node remembers where it sits in the text
// (s..e, including its brackets) so a card can point at exactly the piece it
// acts on. Anything else parses as null: no choices.
function parseTerm(text, { equation }) {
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
    if (t.v === "succ") { const a = atom(); return { t: "succ", a, s: t.s, e: a.e }; }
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

// Print a node with every grouping shown: a sum inside a sum (or a product
// inside a product) always gets its brackets, so (a + b) + c and a + (b + c)
// look different — Lean itself hides the first pair as a + b + c. Usual
// precedence still applies between + and ×, and succ binds tightest.
function show(n, need = 0) {
  if (n.t === "num" || n.t === "var") return n.v;
  const [p, s] = n.t === "add" ? [1, `${show(n.a, 2)} + ${show(n.b, 2)}`]
    : n.t === "mul" ? [2, `${show(n.a, 3)} × ${show(n.b, 3)}`]
    : [4, `succ ${show(n.a, 5)}`];
  return p < need ? `(${s})` : s;
}

// How the game shows a Lean statement: × for *, all brackets visible, and
// the game's numbers N as ℕ.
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
      const key = JSON.stringify(move);
      if (seen.has(key)) continue;
      seen.add(key);
      out.push({ label: `${show(n)} → ${show(out_)}`, span: [n.s, n.e], move });
    }
  }
  return out;
}

function lemmaCard(info) {
  return {
    name: info.id,
    title: info.kind === "rule" ? "Rule" : "Theorem",
    art: display(info.statement),
    text: info.text,
    kind: info.kind,
    small: true,
    pickTitle: "Where?",
    choices: (goal) => lemmaChoices(info, goal),
  };
}

// ---------- tactic cards ----------
const CARDS = {
  rw: {
    name: "rw", title: "Swap", art: "▲ ⇄ ●", kind: "swap",
    text: "Swap something for what a fact says it equals.",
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
      goal.hyps.filter((h) => !isThing(h)).flatMap((h) =>
        h.names.map((n) => ({ tag: n, fact: n, label: h.type, move: { card: "exact", hyp: n } }))),
  },
  intro: {
    name: "intro", title: "Take one", art: "∀ x → x", kind: "power", small: true, glowGoal: true,
    text: "For a goal that says \"for every x…\" or \"if… then…\": take one and go on.",
    choices: (goal) => {
      const names = introNames(goal);
      return names ? [{ label: `intro ${names.join(" ")}`, move: { card: "intro", names } }] : [];
    },
  },
  symm: {
    name: "symm", title: "Mirror", art: "▲=● ⇄ ●=▲", kind: "mirror", small: true, glowGoal: true,
    text: "Swap the left and right sides.",
    choices: null,
  },
  induction: {
    name: "induction", title: "Induction", art: "0 … n → n+1", kind: "power", small: true, glowGoal: true,
    text: "Prove it for 0, then for one more.",
    pickTitle: "Induction on which number?",
    choices: (goal) =>
      goal.hyps.filter((h) => h.type === "ℕ").flatMap((h) =>
        h.names.map((n) => ({ label: `induction on ${n}`, move: { card: "induction", var: n } }))),
  },
};

// What `intro` should call the things it introduces, read off the goal:
//   ∀ ε > 0, …      → ε hε      (the number, and the fact about it)
//   ∀ x, …          → x
//   A → B           → h (or h2, h3… if h is taken)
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
function scriptCard(id, info) {
  const many = info.options.length > 1;
  return {
    name: info.name ?? id, title: info.title, art: info.art ?? "", text: info.text,
    kind: info.kind ?? "power", small: true, glowGoal: true, usesFacts: !!info.usesFacts,
    pickTitle: info.pickTitle ?? "Which?",
    choices: many ? () => info.options.map((label, option) => ({ label, move: { card: id, option } })) : null,
  };
}

// ---------- showing statements as mathematics ----------
// Lean's text → HTML that reads like maths:
//   TendsTo (fun n => 1 / ↑n) 0   →  lim (n→∞ underneath) 1/n = 0, fraction stacked
//   TendsTo a s                    →  lim aₙ = s
//   a n (a a sequence)             →  aₙ
//   ↑n (Lean's "treat as a real")  →  n
// `seqs` are the names of sequences (things of type ℕ → ℝ).
function mathHTML(text, seqs = []) {
  const escH = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
  const unparen = (s) => (/^\(.*\)$/.test(s) && balanced(s.slice(1, -1)) ? s.slice(1, -1) : s);
  // A sum under the lim gets brackets: lim (aₙ + bₙ), not lim aₙ + bₙ.
  const wrap = (b) => (/ [+-] /.test(b.replace(/\([^()]*\)/g, "")) ? `(${inner(b)})` : inner(b));
  const lim = (v, body, to) =>
    `<span class="lim"><span>lim</span><span class="lim-sub">${escH(v)}→∞</span></span> ${wrap(body)} = ${inner(unparen(to))}`;
  function inner(s) {
    let h = escH(s.replace(/↑/g, "").replace(/ - /g, " − "));
    for (const a of seqs) h = h.replace(new RegExp(`(?<![\\p{L}\\p{N}_'])${a} ([\\p{L}\\p{N}_]+)(?![\\p{L}\\p{N}_'])`, "gu"), `${a}<sub>$1</sub>`);
    // a / b with simple top and bottom → stacked fraction
    // (letters of any alphabet: 1 / ε stacks too)
    // (spaces around / optional, so card labels like 1/ε stack too)
    return h.replace(/([\p{L}\p{N}_]+|\([^()]*\)) ?\/ ?([\p{L}\p{N}_]+(?:<sub>[\p{L}\p{N}_]+<\/sub>)?|\([^()]*\))/gu,
      (_, a, b) => `<span class="frac"><span>${unparen(a)}</span><span>${unparen(b)}</span></span>`);
  }
  let m = text.match(/^TendsTo \(fun (\w+) => (.+)\) (\S+|\(.+\))$/);
  if (m) return lim(m[1], m[2], m[3]);
  m = text.match(/^TendsTo (\w+) (\S+|\(.+\))$/);
  if (m) return lim("n", `${m[1]} n`, m[2]);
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
