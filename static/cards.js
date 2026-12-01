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
      // One option per distinct change: a + b = b + a used either way round
      // makes the same change, so it's listed once.
      const label = `${show(n)} → ${show(out_)}`;
      if (seen.has(label)) continue;
      seen.add(label);
      out.push({ label, span: [n.s, n.e], move });
    }
  }
  return out;
}

function lemmaCard(info) {
  const stmt = display(info.statement);
  return {
    name: info.id,
    title: info.kind === "rule" ? "Rule" : "Theorem",
    art: stmt,
    text: info.text,
    help: info.kind === "rule"
      ? `A rule: true by definition. It says ${stmt}. Wherever one side appears in the goal, you can swap it for the other side.`
      : `A theorem you proved yourself: ${stmt}. It works just like a rule: wherever one side appears in the goal, swap it for the other.`,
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
    help: "A fact like h : y = x + 1 says two things are equal, so wherever y appears in the goal you can write x + 1 instead (or the other way round: ← h). Every copy changes at once.",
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
    help: "Finishes the goal when its two sides are written exactly the same, like a + b = a + b. It won't do any working out for you: a + 0 = a needs the add_zero rule first.",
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
    name: "intro", title: "Take one", art: "∀ x → x", kind: "power", small: true, glowGoal: true,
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
    name: "induction", title: "Induction", art: "0 … n → n+1", kind: "power", small: true, glowGoal: true,
    text: "Prove it for 0, then for one more.",
    help: "To prove something for every number n: prove it for 0, then prove that if it's true for n, it's true for succ n (the next number). You get two goals; in the second, the fact ih says it's true for n. Like dominoes: the first falls, and each one knocks over the next.",
    pickTitle: "Induction on which number?", usesVars: true,
    choices: (goal) =>
      goal.hyps.filter((h) => h.type === "ℕ").flatMap((h) =>
        // var: the number to light up (goal and Numbers); from: highlight it in the goal
        h.names.map((n) => ({ label: `induction on ${n}`, var: n, from: n, move: { card: "induction", var: n } }))),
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
//   TendsTo (fun n => 1 / ↑n) 0   →  lim (n→∞ underneath) 1/n = 0, fraction stacked
//   TendsTo a s                    →  lim aₙ = s
//   a n (a a sequence)             →  aₙ
//   ↑n (Lean's "treat as a real")  →  n
// `seqs` are the names of sequences (things of type ℕ → ℝ).
function mathHTML(text, seqs = [], { tips = true, prose = false } = {}) {
  return decorate(mathBody(text, seqs), tips, prose);
}

function mathBody(text, seqs) {
  const escH = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
  const unparen = (s) => (/^\(.*\)$/.test(s) && balanced(s.slice(1, -1)) ? s.slice(1, -1) : s);
  // A sum under the lim gets brackets: lim (aₙ + bₙ), not lim aₙ + bₙ.
  const wrap = (b) => (/ [+-] /.test(b.replace(/\([^()]*\)/g, "")) ? `(${inner(b)})` : inner(b));
  const lim = (v, body, to) =>
    `<span class="lim" data-tip="${attr(TIPS.lim)}"><span>lim</span><span class="lim-sub">${escH(v)}→∞</span></span> ${wrap(body)} = ${inner(unparen(to))}`;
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

// ---------- hover help and variable colours ----------
// Plain-English help for the symbols, shown when you hover over them.
const TIPS = {
  lim: "lim: where a sequence ends up as n grows.\nExample: lim 1/n = 0 — the terms 1, 0.5, 0.33, 0.25, 0.2, … get as close to 0 as you like.",
  "∀": "∀ means \"for every\".\nExample: ∀ n, n + 0 = n — every number plus 0 is itself.",
  "∃": "∃ means \"there is (at least one)\".\nExample: ∃ n, n + 2 = 5 — true: n = 3 works.",
  "ε": "ε (epsilon): a small positive number — \"how close\".\nExample: ε = 0.01 means \"get within 0.01\".",
  "→": "→ means \"if … then …\".\nExample: x = 2 → x + 1 = 3 — if x is 2, then x + 1 is 3.",
  "ℕ → ℝ": "A sequence: a real number for each whole number n.\nExample: aₙ = 1/n gives a₁ = 1, a₂ = 0.5, a₃ = 0.33, …",
  "≥": "≥ means \"greater than or equal to\".\nExample: 5 ≥ 3 and 3 ≥ 3. ∀ n ≥ N reads \"for every n from N on\".",
  "≤": "≤ means \"less than or equal to\".\nExample: 2 ≤ 7 and 7 ≤ 7.",
  "<": "< means \"less than\".\nExample: 2 < 3.",
  ">": "> means \"greater than\".\nExample: 3 > 2.",
  "|": "|x| is the size of x, ignoring its sign.\nExample: |−3| = 3 and |3| = 3. |5 − 7| = 2: 5 and 7 are 2 apart.",
  "∞": "∞ (infinity): n → ∞ means \"as n grows without end\".\nExample: n = 1, 10, 100, 1000, … and on forever.",
  "ℕ": "ℕ: the whole numbers.\nExample: 0, 1, 2, 3, …",
  "ℝ": "ℝ: the real numbers — any point on the number line.\nExample: 1/2, −3, π, √2.",
  succ: "succ n: the number after n.\nExample: succ 2 = 3, and succ 0 = 1.",
  "×": "× means times.\nExample: 2 × 3 = 6.",
};

// Each variable keeps one colour everywhere — in the goal, the facts, and
// in You — so you can follow ε from ∀ ε > 0 to the ε you introduced.
const VAR_COLOURS = { "ε": "#ffcf5c", "δ": "#ffcf5c", N: "#7be08b", n: "#6cc7ff", m: "#6cc7ff",
  a: "#ff9ecf", b: "#c9a3ff", c: "#f6a5a5", s: "#ffb38a", t: "#8ae6d8",
  x: "#9fd3ff", y: "#ffd59e", z: "#b6f09c", d: "#e0b0ff", w: "#f0c0a0" };
const PALETTE = ["#ff9ecf", "#c9a3ff", "#ffb38a", "#8ae6d8", "#9fd3ff", "#ffd59e", "#b6f09c"];
function varColour(name) {
  const base = name[0];
  if (VAR_COLOURS[base]) return VAR_COLOURS[base];
  let h = 0;
  for (const ch of base) h = (h * 31 + ch.codePointAt(0)) >>> 0;
  return PALETTE[h % PALETTE.length];
}

// Add hover tips to symbols and colour to variables, in the text parts of
// some HTML (never inside tags). A variable is a single letter, perhaps
// with a subscript or prime: ε, N, N₁, n, a, x'.
const attr = (s) => s.replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
// In prose (card explanations), "a", "A" and "I" are words, not variables.
function decorate(html, tips, prose = false) {
  const tip = (sym, key = sym) => tips ? `<span class="sym" data-tip="${attr(TIPS[key])}">${sym}</span>` : sym;
  // One pass over each text part, so nothing already decorated is touched again.
  const re = /ℕ → ℝ|succ(?=\s)| → | = |&lt;|&gt;|[∀∃∞≥≤×|]|(?<![\p{L}\p{N}_'])\p{L}[₀-₉0-9']*(?![\p{L}\p{N}_'])/gu;
  return html.split(/(<[^>]*>)/).map((part, i) => {
    if (i % 2) return part; // a tag
    return part.replace(re, (m) => {
      if (m === "ℕ → ℝ") return tip(m);
      if (m === "succ") return tip(m);
      if (m === " → ") return ` ${tip("→")} `;
      if (m === " = ") return ' <span class="eq">=</span> '; // so rfl & co. can light it up
      if (m === "&lt;") return tip(m, "<");
      if (m === "&gt;") return tip(m, ">");
      if ("∀∃∞≥≤×|".includes(m)) return tip(m);
      if (m === "ℕ" || m === "ℝ") return tip(m);
      if (prose && (m === "a" || m === "A" || m === "I")) return m;
      // a variable: its own colour (and, for ε, a tip)
      const t = m === "ε" && tips ? ` data-tip="${attr(TIPS["ε"])}"` : "";
      return `<span class="var${t ? " sym" : ""}" style="color:${varColour(m)}"${t}>${m}</span>`;
    });
  }).join("");
}
