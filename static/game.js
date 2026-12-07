// Lean Cards client. All proof checking happens on the server, in real Lean.
const LEVEL_ID = new URLSearchParams(location.search).get("level");
if (!LEVEL_ID) location.replace("/"); // no level: go to the map
const goToLevel = (id) => id && leaveTo(`?level=${encodeURIComponent(id)}`);

// Cards (CARDS, isEquality) are defined in cards.js.

const S = {
  level: null,
  played: [],     // [{slot, move}] — slot is the index into level.cards (null: not a card)
  origins: {},    // case name -> what that case set out to prove
  rank: {},       // case name -> its place in the goal list (order first seen)
  done: [],       // goals finished so far: [{target, case, at}] — at = index of the move that finished it
  result: null,   // server result for the moves played so far
  sel: -1,        // focused card: index into the current hand, -1 for none
  mouse: false,   // last input was the mouse (vs keyboard)
  picking: null,  // {slot, choices, idx}: the card picked up and waiting to be played
                  // (choices is null for a card with nothing to choose)
  active: null,   // slot of the card being played: it sits in the centre
  openFamily: null, // slot of a pack opened into its cards (FAMILIES in cards.js)
  failed: { key: "", slots: new Set() }, // cards Lean says can't play here (see unplayable)
  busy: false,
};

const $ = (id) => document.getElementById(id);
// Replace an element's contents only if they changed. Rebuilding them while
// the mouse is pressed on them would lose the click (the button you pressed
// is gone by the time you let go), and hovering re-renders the board often.
function setHTML(el, html) {
  if (el._html !== html) { el.innerHTML = html; el._html = html; }
}
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));


// Lean takes ~0.5s per check, so results are cached by move list, and every
// move you could make next is checked in the background (see prefetch) so a
// play usually has its answer ready before the card finishes moving.
const checks = new Map();
// (the answers already in, by the same key: the board can show what a move
// would do without waiting — see afterHTML)
const checked = new Map();
function check(moves, { prefetch = false } = {}) {
  // (the debug screen can make the next real move slow — even one already
  // looked ahead at — with the waiting note, to see it)
  if (!prefetch && debug.slowNext) {
    const ms = debug.slowNext;
    debug.slowNext = 0;
    const answer = check(moves);
    return sleep(ms).then(() => answer).finally(slowNote());
  }
  const key = JSON.stringify(moves);
  if (!checks.has(key)) {
    const p = fetchCheck(moves, prefetch);
    checks.set(key, p);
    // A skipped look-ahead (Lean asleep or busy) isn't an answer: forget
    // it — after a while, so it isn't asked again on every redraw.
    p.then((r) => { if (r.skipped) setTimeout(() => checks.delete(key), 3000); else checked.set(key, r); });
  }
  // A real play never takes a skipped look-ahead for its answer.
  if (!prefetch) {
    return checks.get(key).then((r) => {
      if (!r.skipped) return r;
      const again = fetchCheck(moves, false);
      checks.set(key, again);
      return again;
    });
  }
  return checks.get(key);
}

// Cards with no choices are checked straight away; for the rest, only the
// focused (or being-played) card's choices, to keep Lean's load sensible.
// A pack's moves to look ahead at: its cards that could be played here and
// just play (decide, omega…) — so the Solvers pack lights when one would finish.
function packMoves(k) {
  const st = playState();
  return k.members.filter((m) => !CARDS[m].spent?.(st) && !CARDS[m].choices && !CARDS[m].input).map((m) => ({ card: m }));
}
function prefetch() {
  const g = goal();
  if (!g || S.result?.solved) return;
  // Mathlib's Lean sleeps when idle. Don't wake it just to look ahead: wait
  // until a real play has woken it.
  if (!S.warm) return;
  const focused = S.picking ? S.picking.slot : hand()[S.sel]?.slot;
  for (const c of hand()) {
    const k = CARDS[c.id];
    // (a pack isn't a move: its cards that just play are)
    if (k.family) { for (const m of packMoves(k)) check([...moves(), m], { prefetch: true }); continue; }
    if (!k.choices) { if (!k.input) check([...moves(), { card: c.id }], { prefetch: true }); }
    else if (c.slot === focused) for (const opt of k.choices(g, moves()).slice(0, 12)) check([...moves(), opt.move], { prefetch: true });
  }
}

// Finishing cards (rfl, exact, ring, …) say whether they'd close the goal
// right now: lit if one of their moves would, dimmed if none would, left
// alone while that's not known yet (Lean still waking up). Uses the same
// look-ahead checks as above, so it's usually instant.
function finishHints() {
  const g = goal();
  const key = JSON.stringify(moves());
  const open = S.result?.goals?.length ?? 0;
  for (const c of hand()) {
    const k = CARDS[c.id];
    const el = $("hand").querySelector(`[data-slot="${c.slot}"]`);
    if (!el) continue;
    if (!g || S.result?.solved) { el.classList.remove("ready", "idle"); continue; }
    // (any other card with options, none of them here — obtain with nothing
    // to unpack — is dimmed the same way; it can still be typed for)
    if (k.kind !== "finish") {
      el.classList.toggle("idle", !k.family && !!k.choices && !k.choices(g, moves()).length);
      continue;
    }
    const tries = k.family ? packMoves(k) : k.choices ? k.choices(g, moves()).slice(0, 12).map((o) => o.move)
      : k.input && !k.input.optional ? [] : [{ card: c.id }];
    if (!tries.length) { el.classList.remove("ready"); el.classList.add("idle"); continue; }
    Promise.all(tries.map((m) => check([...moves(), m], { prefetch: true }))).then((rs) => {
      if (JSON.stringify(moves()) !== key) return; // (the board has moved on)
      const closes = rs.some((r) => r.ok && (r.solved || (r.goals?.length ?? open) < open));
      const known = rs.every((r) => !r.skipped);
      el.classList.toggle("ready", closes);
      el.classList.toggle("idle", !closes && known);
    });
  }
}

// Mathlib worlds share a Lean process that sleeps when idle; waking it takes
// a few seconds, so say so if a check is slow.
let slowChecks = 0;
// The note, should what's asked take a while: returns its taking-down. (Each
// request only takes down a note it put up itself.)
function slowNote(on = true) {
  let shown = false;
  const t = on ? setTimeout(() => { shown = true; slowChecks++; $("status").classList.remove("hidden"); }, 900) : null;
  return () => {
    clearTimeout(t);
    if (shown && --slowChecks === 0) $("status").classList.add("hidden");
  };
}
async function fetchCheck(moves, prefetch) {
  // Only a real play shows the waking-up note; look-aheads are silent.
  // (The server unreachable, or failing: no answer — a look-ahead forgets
  // it, a play says so — rather than a rejection that leaves the board busy.)
  const r = await fetch("/api/check", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ level: LEVEL_ID, moves, prefetch }),
  }).then((res) => res.json())
    .catch(() => ({ ok: false, skipped: true, error: "Couldn't reach the server — try again." }))
    .finally(slowNote(!prefetch && S.level?.lean !== false));
  if ("warm" in r) S.warm = r.warm;
  // Prettify once here so everything shown (and matched for highlights) agrees.
  // (Imported games' statements are left as Lean prints them, but for ×.)
  const disp = (t) => boardText(t, S.level?.imported);
  // (Lean's own text kept too: the Lean button shows it, raw)
  for (const g of r.goals || []) {
    g.lean = g.target; g.target = disp(g.target);
    for (const h of g.hyps) { h.lean = h.type; h.type = disp(h.type); }
  }
  return r;
}

// A card's art: maths, except for ‹English words›, which are set plainly in
// white so "Choose k for ∃ k" doesn't read as one formula.
function artHTML(a) {
  // (‹→›: an arrow meaning "becomes" — narration too, so white, with its
  // own tip, not the → of maths with its "if … then")
  return a.split(/‹([^›]*)›/).map((part, i) => (i % 2
    ? (/^[→⟹]$/.test(part) ? `<span class="art-words art-arrow sym" data-tip="${esc(TIPS.becomes)}">${esc(part)}</span>`
      : `<span class="art-words">${esc(part)}</span>`)
    // (on a board with functions, f x drawn f(x) on the cards too)
    : funNames.size ? prettyGlyphs(mathHTML(part, [], { tips: true })) : mathHTML(part, [], { tips: true }))).join("");
}

const moves = () => S.played.map((p) => p.move);
// Cards are reusable, except that a card with nothing left to do here (see
// `spent` in cards.js: e.g. unfold once nothing says lim) leaves the hand.
// The card being played always stays.
// Sorted by colour, left to right: what you know (definitions, theorems),
// then moves that reshape the goal, with the finishers on the right.
const KIND_ORDER = ["rule", "law", "theorem", "split", "swap", "power", "mirror", "finish"];
const kindRank = (id) => KIND_ORDER.indexOf(CARDS[id].kind ?? "swap");
// A card that can't do anything here waits in a pile at the right (see
// renderHand), coming back once it can: one with options but none here
// (obtain with nothing to unpack), or whose every move Lean has turned down
// (decide on an implication; see failedHere). One you type for, with nothing
// else to offer (have), always can. (The card being played stays.)
function unplayable(c) {
  const k = CARDS[c.id], g = goal();
  if (c.slot === S.active || k.family || !g || S.result?.solved) return false;
  if (k.choices) return !k.choices(g, moves()).length || failedNow().has(c.slot);
  return !(k.input && !k.input.optional) && failedNow().has(c.slot);
}
// (what Lean said is for the moves it was asked about: forgotten after a move)
const failedNow = () => S.failed.key === JSON.stringify(moves()) ? S.failed.slots : new Set();
// Which cards Lean turned down, from the look-ahead checks (those of finish
// cards' options, and of cards that just play: no guessing, only answers
// already asked for — see prefetch, finishHints). The hand is redrawn when
// that changes; while Lean was too busy to say (a skipped look-ahead), it
// asks again in a while.
let failedAgain = null;
function failedHere() {
  clearTimeout(failedAgain);
  const g = goal();
  if (!g || S.result?.solved) return;
  const key = JSON.stringify(moves());
  const tries = [];
  for (const [slot, id] of S.level.cards.entries()) {
    const k = CARDS[id];
    if (k.family || slot === S.active || k.spent?.(playState())) continue;
    const ms = k.choices ? (k.kind === "finish" ? k.choices(g, moves()).slice(0, 12).map((o) => o.move) : [])
      : k.input && !k.input.optional ? [] : [{ card: id }];
    if (ms.length) tries.push(Promise.all(ms.map((m) => check([...moves(), m], { prefetch: true })))
      .then((rs) => rs.some((r) => r.ok) ? null : rs.some((r) => r.skipped) ? "?" : slot));
  }
  Promise.all(tries).then((slots) => {
    if (JSON.stringify(moves()) !== key) return; // (the board has moved on)
    if (slots.includes("?")) failedAgain = setTimeout(failedHere, 3500);
    const now = new Set(slots.filter((x) => typeof x === "number"));
    const was = S.failed.key === key ? S.failed.slots : new Set();
    S.failed = { key, slots: now };
    if (now.size !== was.size || [...now].some((x) => !was.has(x))) renderHand();
  });
}
// The cards set aside as unplayable, and those with nothing left to do here
// (spent) — none while a pack is open: its pile is the rest of the hand.
// (Cards in a pack in the hand stay in it.)
const bench = () => {
  if (S.openFamily != null || !goal() || S.result?.solved) return [];
  const st = playState(), inHand = new Set(handAll().map((c) => c.slot));
  const packed = new Set(handAll().flatMap((c) => CARDS[c.id].family ? CARDS[c.id].members : []));
  return S.level.cards.map((id, slot) => ({ id, slot }))
    .filter((c) => !inHand.has(c.slot) && !CARDS[c.id].family && !packed.has(c.id) && (CARDS[c.id].spent?.(st) || unplayable(c)))
    .sort((a, b) => kindRank(a.id) - kindRank(b.id) || a.slot - b.slot);
};
// The hand as it is with every pack closed.
const handAll = () => {
  const st = playState();
  let cards = S.level.cards.map((id, slot) => ({ id, slot }))
    .filter((c) => c.slot === S.active || (!CARDS[c.id].spent?.(st) && !unplayable(c)));
  // A family (FAMILIES in cards.js) is one card, a pack, where three or more
  // of its members could be played (a pack of two saves only a card, and
  // costs a click); with fewer, they show as themselves. (The card being
  // played always shows as itself.)
  const hidden = new Set();
  cards = cards.filter((c) => {
    const k = CARDS[c.id];
    if (!k.family) return true;
    const rest = cards.filter((x) => k.members.includes(x.id) && x.slot !== S.active);
    if (rest.length < 3) return false;
    for (const x of rest) hidden.add(x.slot);
    return true;
  });
  return cards.filter((c) => !hidden.has(c.slot))
    .sort((a, b) => kindRank(a.id) - kindRank(b.id) || a.slot - b.slot);
};
// The hand you play from: with a pack open (S.openFamily), just its cards —
// the rest wait in a pile at the side (pile, renderHand).
const hand = () => {
  if (S.openFamily == null) return handAll();
  const members = CARDS[S.level.cards[S.openFamily]].members, st = playState();
  return S.level.cards.map((id, slot) => ({ id, slot }))
    .filter((c) => members.includes(c.id) && (c.slot === S.active || !CARDS[c.id].spent?.(st)));
};
const pile = () => {
  if (S.openFamily == null) return [];
  const open = new Set(hand().map((c) => c.slot));
  return handAll().filter((c) => c.slot !== S.openFamily && !open.has(c.slot));
};
const playState = () => ({ goal: goal(), moves: moves() });
const goal = () => S.result?.goals?.[0];

// ---------- rendering ----------

function render() {
  // (a card picked up has the left column for its own help)
  if (S.picking) unpinLore();
  const L = S.level;
  $("world").textContent = `‹ ${L.world}`;
  $("world").href = `/?game=${encodeURIComponent(L.game ?? "leancards")}`;
  renderDots(L);

  const g = goal();
  // Once solved there are no goals left. Show what you started with plus
  // what you've now proved — not the last goal's working facts (an ih from
  // an induction is gone once the induction is complete).
  if (g) S.hyps = g.hyps;
  const solved = !!S.result?.solved;
  const hyps = solved ? S.startHyps ?? [] : S.hyps || [];
  // Objects (a : ℕ, xs : List ℕ, A : Type) go with the numbers; statements
  // are the assumptions. (Display only: the cards keep their own isThing.)
  const isObject = (h) => isThing(h) || !isStatement(h, { hyps });
  objectNames = new Set(hyps.filter(isObject).flatMap((h) => h.names));
  vecTypes = new Set(hyps.flatMap((h) => h.type.match(/^(?:VectorSpace|Module) \S+ (\S+)$/)?.[1] ?? []));
  vecNames = new Set(hyps.filter((h) => isVecType(h.type)).flatMap((h) => h.names));
  funNames = new Set(hyps.filter((h) => isObject(h) && / → /.test(h.type) && !/(?:^| )Prop$/.test(h.type)).flatMap((h) => h.names));
  // What a fact or object is, in a few words, when the level says (notes:
  // hf → "the machine's rule"): a quiet label after it.
  const noteOf = (n) => (L.notes?.[n] ? `<span class="fact-note">${esc(L.notes[n])}</span>` : "");
  // Facts: purple name tag, then the statement.
  // Sequences (ℕ → ℝ) print with subscripts: a n → aₙ.
  // (and, on a level of sequences — Staircase World's, of whole numbers — ℕ → ℕ)
  const seqs = hyps.filter((h) => h.type === "ℕ → ℝ" || (S.level.seqs && h.type === "ℕ → ℕ")).flatMap((h) => h.names);
  // A fact's statement. While a rw is picked up, the chosen fact shows which
  // way it swaps: y → x + 1 replaces y with x + 1; y ← x + 1 the reverse.
  const factLit = new Map();
  const stmt = (n, t) => {
    const P = S.picking, c = P && P.choices?.[P.hover ?? P.idx];
    // (a swap *in* this fact — rw [Even] at h too — what it replaces lights up)
    // (lit over the drawing, as the goal's pieces are: litMark)
    if (c?.at === n && c.spans) { factLit.set(n, { text: t, ranges: c.spans }); return mathHTML(t, seqs); }
    if (c?.at === n && c.from) { factLit.set(n, { text: t, ranges: nameRanges(t, [c.from]) }); return mathHTML(t, seqs); }
    if (!c || c.fact !== n || !c.from || !t.includes(" = ")) return mathHTML(t, seqs);
    const [l, ...r] = t.split(" = ");
    const arrow = c.move.reverse ? "←" : "→";
    return `${mathHTML(l, seqs)} <span class="dir" title="Click again to flip">${arrow}</span> ${mathHTML(r.join(" = "), seqs)}`;
  };
  // ih is the induction hypothesis: assumed, not proved — say so.
  // (its variables and numbers say their types on hover, from Lean's table)
  const said = (n, t) => { startTypes(g?.table?.hyps?.[n], hyps); const out = breakable(stmt(n, t)); stopTypes(); return prettyGlyphs(prettyPowers(out, g?.table?.hyps?.[n]), g?.table?.hyps?.[n]); };
  // (Lean's own text of a fact, for copying: data-lean)
  const leanAttr = (n) => (g?.table?.hyps?.[n]?.text ? ` data-lean="${esc(g.table.hyps[n].text)}"` : "");
  const chip = (n, t, cls = "") => n === "ih"
    ? `<span class="chip assumed ${cls}" data-name="ih"><span class="name sym" data-tip="${esc(IH_TIP)}">ih</span><span class="colon sym" data-tip="${esc(TIPS[":"])}">:</span><span class="stmt"${leanAttr(n)}>${said(n, t)}</span><span class="assumed-tag">assumed</span></span>`
    : `<span class="chip ${cls}" data-name="${esc(n)}"><span class="name">${esc(n)}</span><span class="colon sym" data-tip="${esc(TIPS[":"])}">:</span><span class="stmt"${leanAttr(n)}>${said(n, t)}</span>${noteOf(n)}</span>`;
  // Numbers: the name (in its colour), with a fainter blue ": ℕ".
  const num = (n, t) => `<span class="chip num${t == null ? " grouped" : ""}" data-name="${esc(n)}"><b>${mathHTML(n)}</b>${t == null ? "" : `<span class="type"> : ${prettyGlyphs(mathHTML(t))}</span>`}${noteOf(n)}</span>`;
  // The header names the whole statement, as maths: "Prove lim 1/n = 0".
  // (An imported level says in words what to prove, when its authors wrote
  // that; then — or if the statement is long — the header doesn't repeat
  // the goal shown just below it.)
  const say = L.imported && (L.task || (S.start ?? "").length > 40);
  // (clock arithmetic: which clock, when the goal itself doesn't say —
  // 10 + 5 = 3 is only true in ℤ₁₂)
  const clock = /ZMod (\d+)/.exec(`${L.binders ?? ""} ${L.statement ?? ""}`)?.[1];
  const where = clock && !/ZMod/.test(S.start ?? "")
    ? ` <span class="title-where">in ℤ${[...clock].map((d) => "₀₁₂₃₄₅₆₇₈₉"[d]).join("")}</span>` : "";
  $("enemyTitle").innerHTML = say || !S.start ? "Prove this" : `Prove <span class="title-stmt">${prettyGlyphs(mathHTML(S.start, seqs, { tips: false }))}</span>${where}`;
  $("enemyTitle").title = L.theorem ? `Proving this unlocks the card ${L.theorem}` : "";
  $("varsTitle").classList.toggle("hidden", !hyps.some(isObject));
  // (named for what's there: numbers, statements, or a mixture — or, with
  // lists, sets, types…, "Objects")
  const kinds = new Set(hyps.filter(isObject).map((h) => (h.type === "Prop" ? "statement" : isThing(h) ? "number" : "object")));
  $("varsTitle").textContent = kinds.has("object") ? "Objects" : kinds.size > 1 ? "Variables and statements" : kinds.has("statement") ? "Statements" : "Variables";
  // (Lean's grouping: "s t : Finset V" says the type once. Instances Lean
  // finds by itself — inst✝ : Field K — can't be named, so only what they
  // say shows, faintly: "Field K".)
  const inst = (h) => h.names.every((n) => /^inst✝/.test(n));
  setHTML($("vars"), hyps.filter(isObject).flatMap((h) => inst(h)
    ? [`<span class="chip num inst" title="Lean knows this by itself (${esc(h.names.join(" "))})">${mathHTML(h.type)}</span>`]
    : [`<span class="vgroup">${h.names.map((n, i) => num(n, i === h.names.length - 1 ? h.type : null)).join("")}</span>`]).join(""));
  // What lights up depends on the focused card: rw → your facts (the one being
  // used, once picking), rfl → the goal; while picking a swap, the parts of the
  // goal it would replace.
  const P = S.picking;
  const card = P ? CARDS[S.level.cards[P.slot]] : S.busy ? null : CARDS[hand()[S.sel]?.id];
  // The goal previews the option under the mouse; otherwise the chosen one.
  const choice = P && P.choices?.[P.hover ?? P.idx];
  // Only a fact actually chosen (or being previewed) is lit; the ones a card
  // could use just pulse (see .usable), so nothing looks picked in advance.
  const factGlow = (n) => (choice?.fact === n ? "glow" : "");
  $("factsTitle").classList.toggle("hidden", !hyps.some((h) => !isObject(h)));
  // (Glow is toggled on the existing chips below, not baked into the HTML:
  // rebuilding chips as the mouse moves would swallow clicks on them.)
  setHTML($("facts"), hyps.filter((h) => !isObject(h)).flatMap((h) => h.names.map((n) => chip(n, h.type))).join("")
    + (solved ? `<span class="chip proved" data-name="proved"><span class="name">${esc(L.theorem ?? "✓")}</span><span class="colon sym" data-tip="${esc(TIPS[":"])}">:</span>`
      + `<span>${mathHTML(S.start ?? "", seqs)}</span><span class="proved-tag">proved</span></span>` : ""));
  tallBrackets($("facts"));
  paintLit(litMark.facts, [...factLit].map(([n, lit]) => [$("facts").querySelector(`.chip[data-name="${CSS.escape(n)}"] .stmt`), lit]));
  if (solved) $("factsTitle").classList.remove("hidden");
  // Nothing to show (no numbers, no facts, nothing proved yet): no You box.
  $("you").classList.toggle("hidden", !hyps.length && !solved);
  // Equation facts can be clicked to use them with rw (when rw is in hand).
  // Numbers glow for a card that picks one (induction): the hovered/chosen
  // one, or all of them while nothing is chosen. Clicking one chooses it.
  for (const c of $("vars").querySelectorAll(".chip[data-name]")) {
    // (like facts: only the number chosen or previewed is lit; the rest pulse)
    const on = !solved && choice?.var === c.dataset.name;
    c.classList.toggle("glow", on);
    c.classList.toggle("usable", !!S.picking && !!S.picking.choices?.some((x) => x.var === c.dataset.name));
  }
  // (While a fact-choosing card is up, the facts it can use.)
  const rwInHand = !solved && hand().some((c) => c.id === "rw");
  const PP = S.picking;
  for (const c of $("facts").querySelectorAll(".chip[data-name]")) {
    c.classList.toggle("glow", !solved && !!factGlow(c.dataset.name));
    const h = hyps.find((x) => x.names.includes(c.dataset.name));
    // (pulsing only while a card that wants a fact is up; with nothing up, an
    // equation is just clickable — a shortcut to Rewrite with it — not pulsing
    // on and on)
    c.classList.toggle("usable", factMode(PP) && PP.choices.some((ch) => ch.fact === c.dataset.name));
    c.classList.toggle("clickable", !factMode(PP) && rwInHand && !PP && !!h && isEquality(h));
  }

  // The goal: whole thing glows for cards that act on all of it (rfl, symm,
  // exact); otherwise the parts the card would change light up — the chosen
  // one while picking, or every possible spot while a card is just focused.
  // A card that shows what it would do to the goal (use: the ∃ it takes
  // away — one variable per value typed in its box so far) lights just
  // that, not the whole goal.
  // (what it's given: what's typed, else the option under the mouse —
  // "intro x y z" — counted as the card counts: names, or values with commas)
  const typed = P && card?.input && !$("pickEntry").classList.contains("hidden") ? $("entryInput").value : "";
  // (args: what's typed for imported games — a string; our own rule cards' args are a list)
  const chosen = typeof choice?.move?.args === "string" ? choice.move.args : choice?.move?.names?.join(" ") ?? "";
  const given = typed.trim() ? typed : chosen;
  const values = !given.trim() ? 1 : card?.countArgs ? card.countArgs(given) : splitArgs(given).length;
  const preview = g && !S.result?.solved && card?.preview ? card.preview(g.target, values) : null;
  $("goal").classList.toggle("glow", !!g && !!card?.glowGoal && !preview);
  let html = "…", unfolded = false;
  // (its variables and numbers say their types on hover, from Lean's table)
  startTypes(g?.table?.target, hyps);
  // What a card would act on lights up: the goal drawn as always (its
  // fractions, powers), the pieces lit over it (litMark), not redrawn.
  let lit = null;
  if (S.result?.solved) html = `<span class="defeated">✓</span>`;
  else if (g) {
    // (a law's place: its operator lit, its two sides coloured — see sides)
    // (every copy it changes: Lean rewrites them all)
    if (choice?.copies) lit = choice.copies.map((x) => x.op ?? x.span);
    else if (choice?.span) lit = [choice.op ?? choice.span];
    // (several pieces: Cancel lights the + 1 on each side)
    else if (choice?.spans && !choice.at) lit = choice.spans;
    else if (choice?.from && !choice.at) lit = nameRanges(g.target, [choice.from]);
    // induction focused, nothing chosen: every number it could be on
    else if (card?.usesVars && !choice) lit = nameRanges(g.target, g.hyps.filter(isThing).flatMap((h) => h.names));
    // (a law with nothing chosen: no glow — each place is marked instead, see marks)
    // a card that shows what it would do to the goal (use: the ∃ it collapses)
    let text = g.target;
    if (preview) {
      lit = preview.ranges;
      unfolded = preview.text !== g.target;  // (Nonempty ℕ shown as ∃ x : ℕ, True)
      // (shown otherwise than Lean printed it: the table doesn't fit)
      if (unfolded) { stopTypes(); text = preview.text; }
    }
    html = mathHTML(text, seqs);
    lit = lit?.length ? { text, ranges: lit.filter(Boolean) } : null;
  }
  $("goal").lit = lit;
  // A law's places, marked under their operators (placeMarks): the one
  // aimed at lit, its two sides coloured as the letters they stand for.
  const lawOpts = !g || solved ? [] : P ? P.choices ?? [] : card?.pickTitle === "Where?" && typeof card.choices === "function" ? card.choices(g, moves()) : [];  // (a scripted "Where?" card has its options, not choices)
  const marks = [...new Map(lawOpts.filter((c) => c.binds && c.span && !c.at).map((c) => [String(c.span), c])).values()];
  $("goal").marks = marks.length ? { text: g.target, dim: !P, on: choice?.span && String(choice.span),
    list: marks.flatMap((c) => (c.copies ?? [c]).map((x) => ({ key: String(c.span), at: x.op ?? x.span, whole: !x.op }))) } : null;
  $("goal").sides = g && !solved && choice?.sides
    ? { text: g.target, ranges: [0, 1].map((k) => (choice.copies ?? [choice]).filter((x) => x.sides).map((x) => x.sides[k])) } : null;
  setHTML($("goalAfter"), afterHTML(P, choice, seqs));
  stopTypes();
  // (split into lines at its connectives, should it need to be: fitGoal)
  if (g && !S.result?.solved) html = `<span class="gs groot">${goalTree(html)}</span>`;
  if (g && !S.result?.solved && !unfolded) html = prettyGlyphs(prettyPowers(html, g.table?.target), g.table?.target);
  $("goal").dataset.html = html;
  const goalLean = g && !S.result?.solved && !unfolded ? g.table?.target?.text : null;
  if (goalLean) $("goal").dataset.lean = goalLean; else delete $("goal").dataset.lean;
  // Every goal gets its own box, kept in the order it first appeared:
  // finished ones (ticked), the active one (framed), the ones waiting (click
  // to work on). Lean always works on the first goal of its list, so making
  // a goal active moves it to the front of *Lean's* list — but on screen
  // nothing moves; only the frame does.
  const goals = S.result?.solved ? [] : S.result?.goals ?? [];
  const total = S.done.length + goals.length;
  const rank = (c) => S.rank[c] ?? 1e6;
  const places = [...S.done.map((d) => rank(d.case)), ...goals.map((g) => rank(g.case))].sort((x, y) => x - y);
  const placeOf = (c) => places.indexOf(rank(c)) + 1;
  // Finished goals: one compact line each — tick, which case, statement.
  const shortCase = (c) => caseName(c, { zero: "0 case", succ: "next-number case" }) || "goal";
  setHTML($("done"), total > 1 ? S.done.map((d) => `
      <div class="done-goal" title="Finished" style="order:${placeOf(d.case)}">
        <span class="tick">✓</span><span class="done-label">${esc(shortCase(d.case))}</span>
        <span class="done-stmt">${prettyGlyphs(mathHTML(d.target, seqs, { tips: false }))}</span>
      </div>`).join("") : "");
  $("active").style.order = goals[0] ? placeOf(goals[0].case) : 0;  // (CSS order: whole numbers only)
  setHTML($("goalCase"), goals[0] && (total > 1 || ["zero", "succ"].includes(goals[0].case)) ? caseLabel(goals[0], placeOf(goals[0].case), total) : "");
  // With several goals, the one your cards act on is framed.
  $("goal").classList.toggle("focused", total > 1);
  setHTML($("queue"), goals.slice(1).map((q, i) => `
      <div class="next-goal" data-goal="${i + 2}" title="Work on this goal now" style="order:${placeOf(q.case)}">
        <div class="goal-case">${caseLabel(q, placeOf(q.case), total)}</div>
        <div class="goal-box next"${q.table?.target?.text ? ` data-lean="${esc(q.table.target.text)}"` : ""}>${prettyGlyphs(prettyPowers(mathHTML(q.target, seqs), q.table?.target), q.table?.target)}</div>
      </div>`).join(""));
  animateGoalChanges(goals.length);
  // (a waiting goal too long for its two lines fades where it's cut)
  for (const b of $("queue").querySelectorAll(".goal-box.next")) b.classList.toggle("cut", b.scrollHeight > b.clientHeight + 1);

  // The same goal shown another way (use unfolding Nonempty ℕ into
  // ∃ x : ℕ, True, and back): the old wording drifts away as the new arrives.
  const shape = g && !S.result?.solved ? `${unfolded}|${g.target}` : null;
  const morph = shape && S.goalShape && S.goalShape !== shape && S.goalShape.slice(S.goalShape.indexOf("|")) === shape.slice(shape.indexOf("|"));
  const before = morph && { html: $("goal").innerHTML, size: $("goal").style.fontSize };
  S.goalShape = shape;
  fitGoal();
  if (rawStuck) showRaw(true);
  if (before) morphGoal(before);
  renderPick();
  renderHand();
  fitPowers();  // (each power's room from its base, by their ink: display.js)
  kernInk();  // (and an italic letter's room by a bracket, by their ink: display.js)
  syncTable();
  prefetch();
  finishHints();
  failedHere();
}

const IH_TIP = "ih: the statement for n, which the next-number case may assume while proving it for succ n.\n" +
  "Example: goal about 3 (succ 2)\nih says it's true for ⟦2⟧.\nExample: goal about succ n\nih says it's true for ⟦n⟧. Like dominoes: each one knocks over the next.";

// What each case set out to prove, as it first appeared — so a finished
// case shows that, not the last step before it closed.
function noteOrigins() {
  for (const g of S.result?.goals ?? []) {
    if (g.case && !(g.case in S.origins)) S.origins[g.case] = g.target;
    // Each case's place in the goal list: the order it first appeared — but
    // a case inside another (zero_add.zero, from induction on zero_add) sits
    // just after its parent, not at the end.
    if (g.case && !(g.case in S.rank)) {
      const parent = g.case.slice(0, Math.max(0, g.case.lastIndexOf(".")));
      const kids = Object.keys(S.rank).filter((c) => c.startsWith(parent + ".")).length;
      S.rank[g.case] = parent in S.rank ? S.rank[parent] + (kids + 1) / 100 : Object.keys(S.rank).length + 1;
    }
  }
}

// A case's name, in words: induction's zero and succ as `words` says
// (inside a named goal: "zero_add · the 0 case"), any other as "case x".
function caseName(c, words) {
  if (!c) return "";
  const i = c.lastIndexOf("."), last = c.slice(i + 1), parent = i < 0 ? "" : c.slice(0, i);
  if (!(last in words)) return `case ${c}`;
  return parent ? `${parent} · ${words[last]}` : words[last];
}

// What each box is: "Goal 1 of 2 · the 0 case". Induction names its cases
// zero and succ.
function caseLabel(g, k, total) {
  const name = esc(caseName(g.case, { zero: "the 0 case", succ: "the next-number case — you may assume it for n (ih)" }));
  if (total === 1) return name ? name.charAt(0).toUpperCase() + name.slice(1) : "";
  return `<span class="goal-num">Goal ${k} of ${total}</span>${name ? ` · ${name}` : ""}`;
}

// When a goal splits, the new boxes slide out from under the current one;
// when one is finished, the next slides up into its place.
let lastGoalCount = 1;
function animateGoalChanges(count) {
  if (count > lastGoalCount) {
    [...$("queue").children].slice(-(count - lastGoalCount)).forEach((el, i) =>
      el.animate([{ transform: "translateY(-50px)", opacity: 0 }, { transform: "none", opacity: 1 }],
        { duration: 450, delay: 150 + i * 120, easing: "cubic-bezier(.3,.7,.3,1)", fill: "backwards" }));
  } else if (count < lastGoalCount && count > 0) {
    $("goal").animate([{ transform: "scale(.96)", opacity: 0.4 }, { transform: "none", opacity: 1 }],
      { duration: 400, easing: "cubic-bezier(.3,.7,.3,1)" });
  }
  lastGoalCount = count;
}

// Long goals must stay inside the Prove this box. In order of preference:
// one line at full size; one line a bit smaller; split at "=" onto two lines
// (as big as fits); smaller still; and finally ordinary wrapping.
const GOAL_MAX_PX = 32, GOAL_SPLIT_BELOW_PX = 22, GOAL_MIN_PX = 16;
const GOAL_SHRINK_PX = 20;  // (smallest a goal that fits its width is made, to fit the height)
// (split as far as it goes and still under this, its lines wrap instead —
// at a larger size, the box growing downwards)
const GOAL_WRAP_BELOW_PX = 18;
// The maths in a card's Markdown help — its `code` spans: A → B, ∀ x, P x —
// gets the same hover tips (and variable colours) as the goal.
const withTips = (html) => html.replace(/<code>([^<]*)<\/code>/g, (_, c) => `<code>${decorate(c, true)}</code>`);

// What's typed in the box, split at its top-level commas: "4, (1, 2)" is two.
function splitArgs(text) {
  const out = [];
  let d = 0, cur = "";
  for (const c of text) {
    if ("([{⟨".includes(c)) d++;
    else if (")]}⟩".includes(c)) d--;
    if (c === "," && d === 0) { out.push(cur); cur = ""; } else cur += c;
  }
  out.push(cur);
  return out.filter((x) => x.trim());
}
// (typing a second value into use's box — or a second name into intro's —
// moves the highlight on to the next variable)
// Lean's shortcuts, as you type them: \\to (or ->) becomes →, \\and ∧, \\R ℝ …
// (A \\word is replaced once it's ended — by a space, say — or as soon as no
// longer one could still be meant; ->, <=, >=, != once a space follows.)
const ABBREV = { to: "→", r: "→", imp: "→", l: "←", iff: "↔", and: "∧", or: "∨", not: "¬", n: "¬", ne: "≠", le: "≤", ge: "≥",
  forall: "∀", all: "∀", exists: "∃", ex: "∃", in: "∈", notin: "∉", sub: "⊆", subseteq: "⊆", ss: "⊆", cup: "∪", cap: "∩", un: "∪", i: "∩",
  mid: "∣", dvd: "∣", equiv: "≡", sqrt: "√", comp: "∘", o: "∘", mapsto: "↦", times: "×", x: "×", inv: "⁻¹", "<": "⟨", ">": "⟩",
  R: "ℝ", N: "ℕ", Z: "ℤ", Q: "ℚ", C: "ℂ", eps: "ε", e: "ε", d: "δ", a: "α", b: "β", p: "π", pi: "π" };
const ASCII = { "->": "→", "<->": "↔", "<-": "←", "<=": "≤", ">=": "≥", "!=": "≠", "=>": "↦" };
// (how to type each key's symbol: its tooltip)
const TYPED = {};
for (const [w, c] of Object.entries(ABBREV)) (TYPED[c] ??= []).push(`\\${w}`);
for (const [w, c] of Object.entries(ASCII)) (TYPED[c] ??= []).push(w);
function expandTyped(inp) {
  const at = inp.selectionStart ?? inp.value.length;
  let before = inp.value.slice(0, at);
  const after = inp.value.slice(at);
  // \word ended by what was just typed
  before = before.replace(/\\([A-Za-z<>]+)([^A-Za-z])$/, (m, w, end) => (ABBREV[w] ? ABBREV[w] + end : m));
  // \word that nothing longer could still be
  before = before.replace(/\\([A-Za-z<>]+)$/, (m, w) => (ABBREV[w] && !Object.keys(ABBREV).some((x) => x !== w && x.startsWith(w)) ? ABBREV[w] : m));
  before = before.replace(/(<->|->|<-|<=|>=|!=|=>) $/, (m, a) => ASCII[a] + " ");
  if (before + after === inp.value) return;
  inp.value = before + after;
  inp.selectionStart = inp.selectionEnd = before.length;
}
$("entryInput").addEventListener("input", (e) => {
  $("entryError").classList.add("hidden");
  if (!e.isComposing) expandTyped(e.target);
  drawEntryLists();
});
$("entryInput").addEventListener("keyup", (e) => { if (/^Arrow|^Home|^End/.test(e.key)) drawEntryLists(); });
$("entryInput").addEventListener("input", () => {
  const P = S.picking;
  if (P && CARDS[S.level.cards[P.slot]]?.preview) render();
});

// Cross-fade the goal from how it looked (`before`: its HTML and font size)
// to how it looks now: a ghost of the old wording lifts and blurs away on
// top while the goal itself rises into place. (The ghost lives beside the
// goal, not in it: re-rendering rewrites the goal's insides.)
function morphGoal(before) {
  const el = $("goal"), box = el.parentElement;
  box.querySelector(":scope > .goal-ghost")?.remove();
  for (const a of el.getAnimations()) a.cancel();  // (hovering on and off quickly)
  box.style.position = "relative";
  const ghost = document.createElement("div");
  ghost.className = "goal-box goal-ghost";
  ghost.innerHTML = before.html;
  Object.assign(ghost.style, { position: "absolute", left: `${el.offsetLeft}px`, top: `${el.offsetTop}px`,
    width: `${el.offsetWidth}px`, height: `${el.offsetHeight}px`, fontSize: before.size, pointerEvents: "none", margin: 0 });
  box.appendChild(ghost);
  ghost.animate([{ opacity: 1, filter: "blur(0)", transform: "none" },
    { opacity: 0, filter: "blur(5px)", transform: "translateY(-12px) scale(0.96)" }],
  { duration: 320, easing: "ease-in", fill: "forwards" }).onfinish = () => ghost.remove();
  el.animate([{ opacity: 0, filter: "blur(5px)", transform: "translateY(12px) scale(0.96)" },
    { opacity: 1, filter: "blur(0)", transform: "none" }],
  { duration: 380, delay: 80, easing: "cubic-bezier(.2,.8,.3,1)", fill: "backwards" });
}

// What a card would act on lights up, over the goal and facts as they're
// always drawn (their fractions, powers, subscripts), not redrawn: a
// highlight on the characters Lean's text puts there. One for the goal, one
// for the facts: each is painted when it's drawn (the goal by fitGoal).
const litMark = { goal: null, facts: null };
if (typeof Highlight === "function") for (const k in litMark) CSS.highlights.set(`lit-${k}`, (litMark[k] = new Highlight()));
// lits: [element, { text, ranges }] pairs, ranges [start, end) of the text
function paintLit(mark, lits) {
  mark?.clear();
  for (const [el, lit] of lits) if (mark && el && lit) for (const r of drawnRanges(el, lit.text, lit.ranges)) if (r) mark.add(r);
}
// The characters [start, end) of Lean's `text`, as drawn in `el`: a range
// each (null where the drawing doesn't line up). (By code point, as Lean
// counts: lineUp.)
function drawnRanges(el, text, spans) {
  const at = spans.length ? lineUp(el, text) : null;
  return spans.map(([s0, e0]) => {
    const a = at?.[s0], b = at?.[e0 - 1];
    if (!a || !b) return null;
    const r = document.createRange();
    try { r.setStart(a[0], a[1]); r.setEnd(b[0], b[1] + (b[3] ?? 1)); } catch { return null; }
    return r;
  });
}
// Where names stand in a text, whole: [start, end) by code point.
// (x₁ is a name of its own: x doesn't light up inside it)
function nameRanges(text, names) {
  if (!names.length) return [];
  const re = new RegExp(`(?<![\\w'₀-₉])(?:${names.map(reEsc).join("|")})(?![\\w'₀-₉])`, "g");
  const cp = (i) => [...text.slice(0, i)].length;
  return [...text.matchAll(re)].map((m) => [cp(m.index), cp(m.index + m[0].length)]);
}
function fitGoal() {
  fitGoalSize();
  tallBrackets($("goal"));
  paintLit(litMark.goal, [[$("goal"), $("goal").lit]]);
  drawMarks();
}
// The two sides of the place a law is aimed at: the first in gold, the
// second in blue — as the law's letters are in the label above the card
// (a = a + b, b = c: aimText).
const sideMarks = [null, null];
if (typeof Highlight === "function") [0, 1].forEach((k) => CSS.highlights.set(`side-${k}`, (sideMarks[k] = new Highlight())));
// A dot under each place a law fits — under its operator, so a + b + c's
// two places are its two +s — or a line under a place with none (2 → 1 + 1).
let marksAt = 0;
function drawMarks() {
  marksAt = performance.now();
  const m = $("goal").marks, sides = $("goal").sides, box = $("placeMarks");
  sideMarks.forEach((h, k) => { h?.clear(); if (h && sides) for (const r of drawnRanges($("goal"), sides.text, sides.ranges[k])) if (r) h.add(r); });
  box.classList.toggle("dim", !!m?.dim);
  if (!m) { setHTML(box, ""); return; }
  const host = $("active").getBoundingClientRect();
  const rs = drawnRanges($("goal"), m.text, m.list.map((x) => x.at));
  setHTML(box, m.list.map((x, k) => {
    const r = rs[k]?.getBoundingClientRect();
    if (!r?.width) return "";
    const left = r.left - host.left + (x.whole ? 0 : r.width / 2), top = r.bottom - host.top + 3;
    return `<span class="place-mark${x.whole ? " whole" : ""}${x.key === m.on ? " on" : ""}" style="left:${left.toFixed(1)}px;top:${top.toFixed(1)}px${x.whole ? `;width:${r.width.toFixed(1)}px` : ""}"></span>`;
  }).join(""));
}
// What the move aimed at would leave, under the goal: "→ c + (a + b) = …",
// from Lean's answer (asked for, if it isn't in yet, and drawn when it is).
// For a law's place or a fact to rewrite with — not one in another fact.
const afterWanted = new Set();
function afterHTML(P, choice, seqs) {
  if (!P || !choice?.move || choice.at || !(choice.binds || choice.fact) || S.result?.solved) return "";
  const ms = [...moves(), choice.move], key = JSON.stringify(ms), r = checked.get(key);
  if (!r) {
    if (!afterWanted.has(key)) {
      afterWanted.add(key);
      check(ms, { prefetch: true }).then(() => { afterWanted.delete(key); if (S.picking) render(); });
    }
    return "";
  }
  if (!r.ok) return "";
  const done = r.solved || (r.goals?.length ?? 0) < (S.result?.goals?.length ?? 0);
  const what = done ? `<span class="after-done">✓ ${r.solved ? "proved" : "this goal is done"}</span>`
    : prettyGlyphs(mathHTML(r.goals[0].target, seqs, { tips: false }));
  return `<span class="after-arrow">→</span> ${what}`;
}
function fitGoalSize() {
  const el = $("goal");
  if (!el.dataset.html) return;
  const pad = parseFloat(getComputedStyle(el).paddingLeft) * 2;
  // Font size at which the current content fits on its line(s).
  const fits = () => {
    el.style.fontSize = `${GOAL_MAX_PX}px`;
    const room = el.clientWidth - pad, need = el.scrollWidth - pad;
    return need <= room ? GOAL_MAX_PX : Math.floor(GOAL_MAX_PX * room / need);
  };
  el.style.whiteSpace = "nowrap";
  el.innerHTML = el.dataset.html;
  let px = fits();
  // Too small on one line: onto several, broken at its loosest connective
  // (A ∧ B ↔ C: before the ↔), the connective leading its line, out in the
  // margin so the statements line up; then the widest line likewise, while
  // that's still too small.
  const root = el.querySelector(".groot");
  const wide = (n) => { const r = document.createRange(); r.selectNodeContents(n); return r.getBoundingClientRect().width; };
  while (root && px < GOAL_SPLIT_BELOW_PX) {
    const lines = root.classList.contains("open") ? [...root.querySelectorAll(".gs.open > .gs:not(.open)")] : [root];
    const widest = lines.reduce((a, b) => (wide(b) > wide(a) ? b : a));
    if (!widest.querySelector(":scope > .gs")) break;
    widest.classList.add("open");
    hang(root);
    px = fits();
  }
  const EQ = ' <span class="eq">=</span> ';
  if (px < GOAL_SPLIT_BELOW_PX && !root?.classList.contains("open") && el.dataset.html.includes(EQ)) {
    el.innerHTML = el.dataset.html.replace(EQ, '<br><span class="eq">=</span> ');
    px = fits();
  }
  // Still too small (no more places to split — inside brackets, say): the
  // box grows downwards instead. Lines wrap, at the largest size the right
  // column has the height for — not shrunk to fit the width.
  // (the height the column has with the hand where it rests, not slid
  // down: sized to the extra room the tuck gives, the goal kept the hand
  // tucked — one state or the other, by chance)
  const col = $("right");
  const cs = getComputedStyle(col), room = parseFloat(col.style.getPropertyValue("--room")) - (document.body.classList.contains("tucked") ? +col.dataset.tuckRoom || 0 : 0);
  const height = !isFinite(room) ? col.clientHeight : cs.boxSizing === "border-box" ? room - parseFloat(cs.borderTopWidth) - parseFloat(cs.borderBottomWidth) : room + parseFloat(cs.paddingTop) + parseFloat(cs.paddingBottom);
  // (too tall: the column overflows, or squeezes You, which then scrolls)
  const you = $("you");
  const tooTall = () => col.scrollHeight > height + 1 || you.scrollHeight > you.clientHeight + 2;
  if (px < GOAL_WRAP_BELOW_PX) {
    el.style.whiteSpace = "normal";
    const floor = Math.max(GOAL_MIN_PX, px);
    for (let f = GOAL_SPLIT_BELOW_PX; ; f -= 2) {
      el.style.fontSize = `${Math.max(f, floor)}px`;
      if (f <= floor || !tooTall()) break;
    }
    return;
  }
  // Fitting its width, it may still be too tall (a goal over three lines at
  // full size): smaller then, down to GOAL_SHRINK_PX, before the hand has
  // to slide down out of the way for it.
  // (if even that's too tall, full size: the hand slides down anyway, and
  // a small goal as well would be the worst of both)
  for (let f = px; ; f -= 2) {
    el.style.fontSize = `${f}px`;
    if (!tooTall()) break;
    if (f <= Math.min(px, GOAL_SHRINK_PX)) { el.style.fontSize = `${px}px`; break; }
  }
}
// Which connectives now start a line (the first thing in a side whose
// parent is open), and so how wide the margin they hang in must be.
const GUTTER = [2.1, 1.6, 1.25, 1.25];  // em, for ↔ (drawn ⟺), →, ∨, ∧
function hang(root) {
  let gut = 0;
  for (const op of root.querySelectorAll(".gop")) {
    let n = op, lead = false;
    for (let p = n.parentElement; p?.classList.contains("gs") && p.firstElementChild === n; n = p, p = p.parentElement)
      if (p.parentElement?.classList.contains("open")) { lead = true; break; }
    op.classList.toggle("lead", lead);
    if (lead) gut = Math.max(gut, GUTTER[op.dataset.r]);
  }
  root.style.setProperty("--gut", `${gut}em`);
}

// A tactic's docs: what it does, then its sections (Worked usage example…),
// each folded away under its heading — open or shut as you last left that
// heading, on any card.
const SHUT = "leancards.docs.";
function sectioned(html) {
  const box = document.createElement("div");
  box.innerHTML = html;
  const out = document.createElement("div");
  let into = out;
  for (const n of [...box.childNodes]) {
    if (/^H[1-4]$/.test(n.nodeName)) {
      const name = n.textContent.trim().replace(/:$/, "");
      // (the summary is the description itself: always shown, no heading)
      if (/^(summary|description|overview)$/i.test(name)) { into = out; continue; }
      // (every example — "Example", "Example:", "Worked usage example" — folds
      // under one remembered switch; several in a row share one fold)
      const ex = /example/i.test(name), part = ex ? "example" : name.toLowerCase();
      if (ex && into.dataset?.part === "example") {
        into.querySelector("summary").textContent = "Examples";
        into.append(document.createElement("hr"));
        continue;
      }
      let open = false;
      try { open = localStorage.getItem(SHUT + part) === "open"; } catch { /* shut */ }
      into = Object.assign(document.createElement("details"), { className: "doc-part", open });
      into.dataset.part = part;
      into.innerHTML = `<summary>${esc(name)}</summary>`;
      out.append(into);
    } else into.append(n);
  }
  return out.innerHTML;
}
for (const id of ["pickHelp", "peekHelp"]) $(id).addEventListener("toggle", (e) => {
  const d = e.target;
  try { localStorage.setItem(SHUT + d.dataset.part, d.open ? "open" : "shut"); } catch { /* not remembered */ }
}, true);

// A card whose choices include facts (rw, exact, apply…): the facts in You
// are clicked directly instead of being listed again in the panel. (Any
// other choices — say a theorem to apply — are listed.)
function factMode(P) {
  return !!P?.choices?.length && P.choices.some((c) => c.fact);
}
// …and likewise a card that picks a number (induction): click the number.
const onBoard = (c) => c.fact || c.var;
// …or a place in the goal (a rule's: succ 0 → 1 there)
const placed = (c) => !!(c.span || (!c.at && c.spans?.length));

// The card you've picked up: its name, what it does in plain words, its
// options (if it has any), and Play.
// What a card does, as its panel says it. (An imported game's tactic docs
// are Markdown with LaTeX.)
const cardHelp = (k) => (k.markdown ? syntaxHTML(k.name) : "") + plainHTML(k.plain) + cardBody(k);
// A card's plain words (cards.js: plain): paragraphs, and examples as a
// table — { head: [...], rows: [[maths, …]] }, a cell of several (two goals)
// joined with "and".
const plainHTML = (pl) => (pl == null ? [] : [].concat(pl)).map((x) => typeof x === "string"
  ? `<p class="plain">${mathHTML(x, [], { tips: true, prose: true })}</p>`
  : `<table class="plain-eg"><tr>${x.head.map((h) => `<th>${esc(h)}</th>`).join("")}</tr>${x.rows.map((r) =>
    `<tr>${r.map((c) => `<td>${[].concat(c).map(egHTML).join(" and ")}</td>`).join("")}</tr>`).join("")}</table>`).join("");
// (a lemma's name, le_of_lt : …, is a name: set as code, not as maths)
const egHTML = (m) => {
  const named = m.match(/^([\w.']*[_.][\w.']*) : (.*)$/);
  return named ? `<code>${esc(named[1])}</code> : ${mathHTML(named[2], [], { tips: true })}` : mathHTML(m, [], { tips: true });
};
const cardBody = (k) => k.markdown ? sectioned(withTips(proseHTML(k.help || k.text))) : mathHTML(k.help || k.text, [], { tips: true, prose: true });

// Our own story text (stories/<game>.json, docs/stories.md): Markdown whose
// $maths$ is the board's (drawn as the board draws it, with its tips), with
// :::hint / :::example Title blocks folded shut, and [[refreshers]] that show
// where a fact was proved (its recap) when hovered.
function storyHTML(md, refs = {}) {
  const keep = [];
  const hold = (html) => `@@KEEP${keep.push(html) - 1}@@`;
  const text = String(md ?? "")
    .replace(/^:::(hint|example)[ \t]*(.*)\n([\s\S]*?)^:::[ \t]*$/gm, (_, kind, title, body) =>
      `\n\n${hold(`<details class="fold fold-${kind}"><summary>${esc(title.trim() || (kind === "hint" ? "Hint" : "Example"))}</summary>${storyHTML(body, refs)}</details>`)}\n\n`)
    // (a picture, ![What it shows](art/name.svg): drawn, its caption under it)
    .replace(/!\[([^\]]*)\]\((art\/[\w.-]+\.svg)\)/g, (_, cap, src) =>
      `\n\n${hold(`<figure class="story-fig"><img src="${esc(src)}" alt="${esc(cap)}" loading="lazy">${cap ? `<figcaption>${esc(cap)}</figcaption>` : ""}</figure>`)}\n\n`)
    .replace(/\[\[[^\]]+\]\]/g, (m) => {
      const r = refs[m], name = m.slice(2, -2).split("|")[0].trim();
      return hold(r ? `<code class="refresher" tabindex="0" data-ref="${esc(m)}">${esc(name)}</code>` : `<code>${esc(name)}</code>`);
    })
    .replace(/\$([^$\n]+?)\$/g, (_, t) => hold(`<span class="task-math">${mathHTML(t, [], { tips: true })}</span>`));
  let html = window.marked ? marked.parse(text) : text.trim().split(/\n\s*\n/).map((p) => `<p>${esc(p)}</p>`).join("");
  // (the words for a definition said plainly, Cauchy, monotone: its tip on them)
  html = html.split(/(<[^>]*>)/).map((part, i) => i % 2 ? part : Object.values(PLAIN_DEFS).reduce((p, d) =>
    p.replace(d.words, (w) => `<span class="sym story-term" data-tip="${esc(d.tip)}">${w}</span>`), part)).join("");
  // (a block alone in its paragraph stands without one)
  html = html.replace(/<p>\s*(@@KEEP\d+@@)\s*<\/p>/g, "$1");
  for (let i = keep.length; i--;) html = html.split(`@@KEEP${i}@@`).join(keep[i]);
  return html;
}

// A refresher, hovered or focused: the level that proved it, its recap, and
// a way there. (It stays while the mouse is over it, so the button's
// reachable.)
const refPop = Object.assign(document.createElement("div"), { className: "ref-pop hidden" });
document.body.appendChild(refPop);
let refHide = 0;
function showRefresher(el) {
  const r = S.level?.story_refs?.[el.dataset.ref];
  if (!r) return;
  clearTimeout(refHide);
  refPop.innerHTML = `<div class="ref-where">${esc(r.world)}, level ${r.number}: ${esc(r.title)}</div>`
    + (r.recap ? `<div class="ref-recap">${storyHTML(r.recap)}</div>` : "")
    + `<button class="ref-go">Go to that level →</button>`;
  refPop.querySelector(".ref-go").onclick = () => goToLevel(r.level);
  refPop.classList.remove("hidden");
  const b = el.getBoundingClientRect();
  refPop.style.left = `${Math.min(b.left, innerWidth - refPop.offsetWidth - 8)}px`;
  refPop.style.top = `${b.bottom + 6 + refPop.offsetHeight > innerHeight ? b.top - refPop.offsetHeight - 6 : b.bottom + 6}px`;
}
const hideRefresher = () => { clearTimeout(refHide); refHide = setTimeout(() => refPop.classList.add("hidden"), 250); };
document.addEventListener("mouseover", (e) => {
  const el = e.target.closest?.(".refresher");
  if (el) showRefresher(el);
  else if (e.target.closest?.(".ref-pop")) clearTimeout(refHide);
});
document.addEventListener("mouseout", (e) => {
  if (e.target.closest?.(".refresher, .ref-pop") && !e.relatedTarget?.closest?.(".refresher, .ref-pop")) hideRefresher();
});
document.addEventListener("focusin", (e) => { const el = e.target.closest?.(".refresher"); if (el) showRefresher(el); });

// Before a card is picked up, the left column explains the focused card —
// the one under the mouse, or chosen with the arrows or a controller — and,
// with none focused, tells the level's story.
// (Redrawn only when what it shows changes: it's read, and scrolled.)
function renderPeek() {
  const el = $("peek"), P = S.picking;
  const c = !P && !S.result?.solved && S.sel >= 0 ? hand()[S.sel] : null;
  const k = c && CARDS[c.id], L = S.level;
  // (our own story where it's written; else the game's)
  const story = L && (L.story?.trim() || L.introduction?.trim() || L.world_intro?.trim() || "");
  const key = P ? "" : k ? `card:${c.id}` : story ? `story:${L.id}` : "";
  el.classList.toggle("hidden", !key);
  if (el.dataset.key === key) return;
  el.dataset.key = key;
  el.classList.toggle("story", !k);
  if (k) {
    const cardEl = $("hand").querySelector(`[data-slot="${c.slot}"] .card`);
    el.style.setProperty("--edge", cardEl ? getComputedStyle(cardEl).getPropertyValue("--edge") : "var(--gold)");
    $("peekName").textContent = k.name;
    $("peekKind").textContent = k.title ?? "";
    setHTML($("peekHelp"), cardHelp(k));
  } else if (key) {
    el.style.removeProperty("--edge");
    $("peekName").textContent = "";
    $("peekKind").textContent = "The story";
    setHTML($("peekHelp"), L.story?.trim() ? storyHTML(story, L.story_refs) : withTips(proseHTML(story)));
  }
  el.scrollTop = 0;
  $("left").scrollTop = 0;
}
// (the Markdown reader arrives after the first draw: the story again, read)
PROSE_READY.then(() => { if ($("peek").dataset.key) { $("peek").dataset.key = ""; renderPeek(); } });

function renderPick() {
  const P = S.picking;
  $("pick").classList.toggle("hidden", !P);
  renderPeek();
  if (!P) return;
  aimStart();
  const k = CARDS[S.level.cards[P.slot]];
  // The left column explains the card; what it can act on is aimed at (see
  // aiming): things on the board directly, the rest listed under the card.

  // (its rule takes the colour of the card being played)
  const cardEl = $("hand").querySelector(`[data-slot="${P.slot}"] .card`);
  if (cardEl) {
    const edge = getComputedStyle(cardEl).getPropertyValue("--edge");
    $("pick").style.setProperty("--edge", edge);
    $("you").style.setProperty("--cue", edge);
  }
  $("pickName").textContent = k.name;
  $("pickKind").textContent = k.title;
  setHTML($("pickHelp"), cardHelp(k));
  const tag = (t) => t.startsWith("← ") ? `<span class="rev">←</span>${esc(t.slice(2))}` : esc(t);
  const opts = P.choices ?? [];
  // A rule that fits in several places (rw: the goal, or an assumption) is
  // listed once; the row below says where.
  const cur = opts[P.idx];
  const shown = (c) => !c.tag || opts.find((x) => x.tag === c.tag && (cur?.tag === c.tag ? x === cur : true)) === c;
  // (options with no tag — intro x, intro x h — are each their own move)
  const where = cur?.tag ? opts.filter((x) => x.tag === cur.tag) : [];
  const whereRow = where.length > 1 ? `<div class="pick-where">At: ${where.map((x) =>
    `<button class="${x === cur ? "selected" : ""}" data-i="${opts.indexOf(x)}">${x.at ? esc(x.at) : "the goal"}</button>`).join("")}</div>` : "";
  // (lit as if hovered when its place in the goal is: P.aim, game.js — but
  // not when the chosen one is its other way round, flipped to by a click:
  // they share a place, and only the chosen one is lit)
  const twin = (a, b) => a && b && ((a.fact && a.fact === b.fact && a.at === b.at)
    || (a.span && b.span && String(a.span) === String(b.span)));
  const aimed = (i) => i === P.aim && !(P.idx >= 0 && P.idx !== i && twin(opts[i], opts[P.idx]));
  const option = (c, i) => `<button class="pick-opt ${i === P.idx ? "selected" : ""} ${aimed(i) ? "aimed" : ""}" data-i="${i}">
        ${c.tag ? `<span class="name">${tag(c.tag)}</span>` : ""}<span>${mathHTML(c.label, [], { tips: false })}</span>${c.at && opts.filter((x) => x.tag === c.tag).length < 2 ? `<span class="in">at ${esc(c.at)}</span>` : ""}</button>`;
  if (factMode(P) || opts.some((c) => c.var)) {
    // The facts in You are the choice: no second list of them here — just
    // whatever else there is to pick (theorems, say).
    // (No instructions here: the arrow asks.)
    // (and the chosen fact's own options, when it has several: which way,
    // what to plug in)
    const mine = cur?.fact ? opts.filter((x) => x.fact === cur.fact && x.at === cur.at) : [];
    const rest = opts.map((c, i) => [c, i]).filter(([c]) => (!onBoard(c) || (mine.length > 1 && mine.includes(c))) && !placed(c) && shown(c));
    $("pickTitle").textContent = "";
    setHTML($("pickOptions"), whereRow + rest.map(([c, i]) => option(c, i)).join(""));
    return;
  }
  // (no question when there's nothing to choose between: the one option is
  // chosen already)
  // (a card with options but none here says so, though you may still type
  // something for it; one that's only typed for just offers the box)
  const only = opts.length === 1 && !k.input;
  $("pickTitle").textContent = P.choices === null || only ? "" : opts.length ? (k.pickTitle || "Choose")
    : k.choices || !k.input ? "Nothing for this card to do here." : "";
  // (a long list — apply's every theorem — shows its first few, and the rest
  // on asking; not those with a place in the goal: the arrow aims there)
  let list = opts.map((c, i) => [c, i]).filter(([c]) => shown(c) && !placed(c));
  if (opts.length && !list.length) $("pickTitle").textContent = "";
  const all = list.length;
  if (all > FEW + 2 && !P.showAll) list = list.filter(([, i], n) => n < FEW || i === P.idx);
  setHTML($("pickOptions"), whereRow + list.map(([c, i]) => option(c, i)).join("")
    + (list.length < all ? `<button type="button" class="pick-more">Show all ${all}…</button>` : ""));
}
const FEW = 6;

// Where a played card goes, relative to a card's home spot at the bottom
// centre of the hand: across, in the middle of the gap between the left
// column (You) and the right one (the goal) — so it never sits on the
// picked-up card's panel, whichever side that's on — and vertically in the
// middle of the playing area, from the top of the panels down to the tops
// of the resting hand cards.
function centreOffset() {
  const hand = $("hand").getBoundingClientRect();
  const arena = $("left").parentElement.getBoundingClientRect();
  const handTop = hand.bottom - 20 - 260; // .card-slot: bottom 20px, height 260px
  const homeY = handTop + 130;
  // Up and down: halfway between the title and the cards' tops, as they
  // rest (a big hand's back row is higher) — but the (1.2× scaled, 312px
  // tall) card not poking up into the title.
  const head = document.querySelector(".level-head").getBoundingClientRect().bottom;
  const tops = [...$("hand").querySelectorAll(".card-slot:not(.centred)")].map((x) => restRect(x).top);
  const cardsTop = tops.length ? Math.min(...tops) : handTop;
  const y = Math.max((head + cardsTop) / 2, head + 156, arena.top + 156 - 10);
  // Across: on the page's centre line, under the title — while that keeps
  // it clear of the story and the goal; else in the middle of the gap.
  // (an empty left column has no width: the gap starts at the arena's edge)
  const l = $("left").getBoundingClientRect(), r = $("right").getBoundingClientRect();
  const from = l.width ? l.right : arena.left + parseFloat(getComputedStyle($("left").parentElement).paddingLeft), to = r.left;
  const mid = hand.left + hand.width / 2, half = 190 * 1.2 / 2 + 16;
  const cx = to - from >= 2 * half ? Math.min(Math.max(mid, from + half), to - half) : (from + to) / 2;
  return { x: cx - mid, y: y - homeY };
}
addEventListener("resize", () => { if (S.level) { fitGoal(); renderHand(); } });
// (and once the maths fonts arrive: KaTeX's, from its stylesheet; the goal
// sized in the fallback font before then is the wrong size)
document.fonts?.addEventListener("loadingdone", () => { if (S.level) { fitGoal(); renderHand(); } });
// (and when the heading above changes height — its maths typeset once the
// libraries are in, or the fonts arrive — so the columns start lower: fitted
// again, or the goal sized for more room than it has pushes the hand down)
if (typeof ResizeObserver === "function") {
  let lastH = 0;
  new ResizeObserver(([e]) => {
    const h = Math.round(e.contentRect.height);
    if (h === lastH) return;
    lastH = h;
    if (S.level) { fitGoal(); renderHand(); }
  }).observe(document.querySelector(".level-head"));
}

function renderHand() {
  const cards = hand();
  if (S.sel >= cards.length) S.sel = cards.length - 1;
  // No card left to play, and the goal not done: a dead end. Undo lights up
  // and pulses, to say that's the way out.
  $("undoBtn").classList.toggle("stuck", !cards.length && S.played.length > 0 && !S.result?.solved);
  const el = $("hand");
  // Keep existing card elements so CSS transitions animate between layouts.
  const keep = new Map([...el.querySelectorAll(".card-slot")].map((c) => [c.dataset.slot, c]));
  // (where an open pack was in the hand: its cards slide out from there)
  const packWas = S.openFamily != null && keep.get(String(S.openFamily));
  const packFrom = packWas ? ["--x", "--y", "--rot"].map((v) => [v, packWas.style.getPropertyValue(v)]) : null;
  // Hover and clicks use fixed hit areas at each card's resting place, on a
  // layer above the cards: a card lifting, growing or leaning on hover never
  // moves what's under the mouse, so sweeping along the hand is smooth.
  let hits = $("hits");
  if (!hits) {
    hits = document.createElement("div");
    hits.id = "hits";
    el.appendChild(hits);
  }
  while (hits.children.length > cards.length) hits.lastChild.remove();
  while (hits.children.length < cards.length) hits.appendChild(Object.assign(document.createElement("div"), { className: "hit" }));
  const fanned = cards.filter((c) => c.slot !== S.active);
  const mid = (fanned.length - 1) / 2;
  // With a pack open, the rest of the hand is a pile at the left, and the
  // pack's cards fan out over the room to its right; otherwise the hand fans
  // across the middle. Bigger hands fan tighter so they stay on screen.
  // (and the cards that can't play here are a pile at the right)
  const piled = pile(), benched = bench(), handW = el.clientWidth;
  // (the pile is smaller — set aside — see .piled)
  const pileX = -handW / 2 + 110, benchX = handW / 2 - 110;
  const roomFrom = piled.length ? pileX + 70 + 60 : -handW * 0.35;
  const roomTo = benched.length ? Math.min(handW * 0.35, benchX - 130) : piled.length ? handW / 2 - 90 : handW * 0.35;
  const shift = piled.length || benched.length ? (roomFrom + roomTo) / 2 : 0;
  const step = Math.min(170, (piled.length || benched.length ? roomTo - roomFrom - 190 : innerWidth * 0.7 - 190) / Math.max(1, fanned.length - 1));
  const roomy = roomToPlay(), centre = centreOffset();
  const sel = fanned.indexOf(cards[S.sel]);
  // How far the neighbours move: enough to uncover the focused card's sides,
  // less when the fan is already loose.
  const push = Math.max(0, Math.min(80, 205 - step));
  // Where a fanned card's middle shows: tilting it about a point 182px below
  // its middle (transform-origin 50% 120%) carries it outwards.
  const seen = (f) => shift + (f - mid) * step + 182 * Math.sin(((f - mid) * 5 * (step / 170) * Math.PI) / 180);
  const cardEl = (c) => {
    let w = keep.get(String(c.slot));
    keep.delete(String(c.slot));
    if (w) return w;
    {
      const k = CARDS[c.id];
      w = document.createElement("div");
      w.className = "card-slot";
      w.dataset.slot = c.slot;
      w.innerHTML = `<div class="card kind-${k.kind}${k.family ? " pack" : ""}" data-card="${esc(c.id)}">
          ${k.family ? `<span class="pack-count" title="Cards in this pack you could play"></span>` : ""}
          <div class="card-corner">${esc(k.name)}</div>
          ${k.source ? `<div class="card-side">${esc(k.source)}</div>` : ""}
          <div class="card-name" style="--len:${[...k.name].length}">${esc(k.name).replace(/([_.])/g, "$1<wbr>")}</div>
          <div class="card-title">${esc(k.title)}</div>
          <div class="card-art ${k.small ? "small" : ""} ${k.smaller ? "smaller" : ""} ${Array.isArray(k.art) ? "several" : ""}">${Array.isArray(k.art)
            ? k.art.map((a) => `<span>${artHTML(a)}</span>`).join("")
            : `<span>${artHTML(k.art)}</span>`}</div>
          <div class="card-text">${mathHTML(k.text, [], { tips: true, prose: true })}</div>
          <i class="card-sheen"></i>
        </div>`;
      el.insertBefore(w, hits);
      // (a card from a pack just opened starts where the pack was, and slides out)
      if (packFrom && CARDS[S.level.cards[S.openFamily]]?.members.includes(c.id)) {
        for (const [v, x] of packFrom) w.style.setProperty(v, x);
        w.getBoundingClientRect();
      }
    }
    return w;
  };
  // The pile: squared up, each card a touch askew, the first on the bottom.
  piled.forEach((c, j) => {
    const w = cardEl(c);
    w.style.setProperty("--x", `${pileX + ((j * 7) % 5 - 2)}px`);
    w.style.setProperty("--y", `${-j * 1.5}px`);
    w.style.setProperty("--rot", `${-6 + ((j * 37) % 9 - 4) * 0.7}deg`);
    w.style.zIndex = 1 + j;
    w.classList.remove("selected", "aiming", "centred");
    w.classList.add("piled");
  });
  // The cards that can't play here, piled the same way at the right.
  benched.forEach((c, j) => {
    const w = cardEl(c);
    w.style.setProperty("--x", `${benchX + ((j * 7) % 5 - 2)}px`);
    w.style.setProperty("--y", `${-j * 1.5}px`);
    w.style.setProperty("--rot", `${6 + ((j * 37) % 9 - 4) * 0.7}deg`);
    w.style.zIndex = 1 + j;
    w.classList.remove("selected", "aiming", "centred", "ready", "idle", "tilted");
    w.classList.add("piled");
  });
  let benchHit = $("benchHit");
  if (!benchHit) {
    benchHit = Object.assign(document.createElement("div"), { id: "benchHit" });
    el.appendChild(benchHit);
  }
  benchHit.hidden = !benched.length;
  benchHit.style.left = `calc(50% + ${benchX - 85}px)`;
  benchHit.title = `Nothing to do here yet: ${benched.map((c) => CARDS[c.id].name).join(", ")}`;
  // The open pack itself, opened, on top of the pile.
  if (piled.length) {
    const w = cardEl({ id: S.level.cards[S.openFamily], slot: S.openFamily });
    w.style.setProperty("--x", `${pileX + 6}px`);
    w.style.setProperty("--y", `${-piled.length * 1.5 - 4}px`);
    w.style.setProperty("--rot", "5deg");
    w.style.zIndex = piled.length + 2;
    w.classList.remove("selected", "aiming", "centred");
    w.classList.add("piled", "opened");
    // (its back cover, drawn on the slot, in the pack's own edge colour)
    w.style.setProperty("--edge", getComputedStyle(w.querySelector(".card")).getPropertyValue("--edge"));
  }
  // (clicking the pile puts the pack back: the hand as it was)
  let back = $("pileHit");
  if (!back) {
    back = Object.assign(document.createElement("div"), { id: "pileHit", title: "Back to the whole hand" });
    back.addEventListener("click", (e) => { e.stopPropagation(); closePack(); });
    el.appendChild(back);
  }
  back.hidden = !piled.length;
  back.style.left = `calc(50% + ${pileX - 85}px)`;
  cards.forEach((c, i) => {
    const fi = fanned.indexOf(c);
    const w = cardEl(c);
    w.classList.remove("piled", "opened");
    const off = fi < 0 ? 0 : fi - mid;
    // Each card's hit area is an upright strip reaching halfway to its
    // neighbours' resting centres (the end ones out to the card's edge), so
    // the mouse picks the nearest card, whatever is drawn on top.
    const hit = hits.children[i];
    hit.dataset.i = i;
    const left = fi === 0 ? seen(fi) - 95 : (seen(fi - 1) + seen(fi)) / 2;
    const right = fi === fanned.length - 1 ? seen(fi) + 95 : (seen(fi) + seen(fi + 1)) / 2;
    hit.style.left = `calc(50% + ${left}px)`;
    hit.style.width = `${right - left}px`;
    hit.hidden = S.active === c.slot;
    // The focused card's neighbours slide aside to make room for it (the hit
    // strips stay put, so this never moves what's under the mouse).
    // Only the nearby ones: each card further out moves half a spacing less,
    // so the gaps between them close but never cross, and the rest stay put.
    // Those on the left move less (30px at most): the focused card is over
    // them anyway, so they need less room.
    const d = Math.abs(fi - sel), room = fi < sel ? Math.min(30, push) : push;
    const pushed = sel < 0 || fi < 0 || d === 0 ? 0 : Math.sign(fi - sel) * Math.max(0, room - (d - 1) * step / 2);
    w.style.setProperty("--x", `${shift + off * step + pushed}px`);
    // Tighter fans curve less, so the outer cards don't sink off screen.
    const curve = step / 170;
    w.style.setProperty("--rot", `${off * 5 * curve}deg`);
    w.style.setProperty("--y", `${off * off * 5 * curve * curve}px`);
    w.style.zIndex = i === S.sel ? 100 : 10 + i;
    w.classList.toggle("selected", i === S.sel);
    w.classList.toggle("aiming", !!S.picking && S.picking.slot === c.slot);
    // The card being played leaves the hand for the middle of the board.
    // (into the holder with a click: it comes in a little high, presses
    // down past where it sits, and springs back — see .clicking)
    const arriving = S.active === c.slot && roomy && !w.classList.contains("centred");
    w.classList.toggle("centred", S.active === c.slot);
    w.classList.toggle("in-place", S.active === c.slot && !roomy);
    if (arriving) {
      w.classList.remove("clicking"); void w.offsetWidth; w.classList.add("clicking");
      clearTimeout(w.clickT); w.clickT = setTimeout(() => w.classList.remove("clicking"), 600);
      const grip = $("playGrip");
      if (grip) { grip.classList.remove("snap"); void grip.offsetWidth; grip.classList.add("snap"); }
    }
    w.style.setProperty("--cx", `${centre.x}px`);
    w.style.setProperty("--cy", `${centre.y}px`);
    if (S.active === c.slot) w.style.zIndex = 150;
    w.dataset.i = i;
  });
  for (const w of keep.values()) w.remove();
  // A pack says how many of its cards could be played here.
  const st = playState();
  for (const c of cards) {
    const k = CARDS[c.id];
    if (!k.family) continue;
    const n = k.members.filter((m) => S.level.cards.includes(m) && !CARDS[m].spent?.(st)).length;
    const badge = el.querySelector(`.card-slot[data-slot="${c.slot}"] .pack-count`);
    if (badge) badge.textContent = n;
  }
  placeSpot(fanned.length);
  fitColumns();
  // (and again once the cards have dealt and settled: measured mid-flight,
  // the right column would stop where they were, not where they land)
  const gen = fitColumns.gen = (fitColumns.gen ?? 0) + 1;
  requestAnimationFrame(() => {
    const moving = $("hand").getAnimations({ subtree: true }).filter((a) => isFinite(a.effect?.getComputedTiming().endTime));
    Promise.all(moving.map((a) => a.finished.catch(() => {}))).then(() => gen === fitColumns.gen && fitColumns());
  });
}
// Neither column may push the hand off the bottom of the screen: each stops
// above where the cards sit, and scrolls instead — the card panel on the
// left, You on the right (the goal stays whole).
// Should they still not fit, the hand slides
// down out of the way (its tops still showing) to give them the room.
const TUCK = 170;  // px: the hand's drop (style.css, body.tucked)
function fitColumns() {
  const home = innerHeight - document.querySelector(".controls").offsetHeight - 300;  // (.hand's min-height)
  const cols = [$("left"), $("right")];
  // (the right column may reach down to the cards actually below it: the
  // fan's ends sit lower than its middle)
  // (measured where they are now: still slid down, if they were)
  const r = $("right").getBoundingClientRect();
  const under = [...$("hand").querySelectorAll(".card-slot:not(.centred)")]
    .map(restRect).filter((b) => b.right > r.left && b.left < r.right).map((b) => b.top);
  const floor = { left: home, right: Math.max(home, Math.min(innerHeight - 60, ...under)) };
  const fit = (drop) => {
    for (const col of cols) {
      const room = Math.max(200, floor[col.id] + drop - col.getBoundingClientRect().top - 10);
      col.style.setProperty("--room", `${room}px`);
      // (how much of it is the hand's tuck: fitGoal sizes the goal without)
      col.dataset.tuckRoom = room - Math.max(200, floor[col.id] - col.getBoundingClientRect().top - 10);
    }
  };
  // (the board itself ends there, so nothing in it can push the hand down)
  const arena = $("left").parentElement;
  arena.style.height = `${Math.max(100, home - arena.getBoundingClientRect().top)}px`;
  fit(0);
  // (the goal is sized to the right column's room: when that has changed —
  // the first time, say — sized again, before the hand decides to tuck)
  const room0 = $("right").style.getPropertyValue("--room");
  if (room0 !== fitColumns.room0) { fitColumns.room0 = room0; fitGoal(); }
  // (at rest too: a level with many facts slides the hand down rather than
  // squeeze You to a few lines; the card under the mouse still rises whole)
  // (what the left column says before a card is picked up just scrolls)
  const over = () => [S.picking ? $("left") : null, $("right"), $("you")].some((c) => c && c.scrollHeight > c.clientHeight + 2);
  // (about to slide down: the goal is fitted again first, to the room as it
  // is now — measured earlier, before the page had settled, it may not have
  // shrunk to fit — and the hand slides only if that's still not enough)
  if (over() && !document.body.classList.contains("tucked")) fitGoal();
  const tuck = over();
  document.body.classList.toggle("tucked", tuck);
  if (tuck) fit(TUCK);
  // A card played in place (no room in the middle) rises only as far as it
  // can without going under the panels above it — on a short screen,
  // that may be hardly at all, but its name always shows.
  const ip = $("hand").querySelector(".card-slot.centred.in-place");
  if (ip) {
    const c = ip.querySelector(".card").getBoundingClientRect();
    const natural = $("hand").getBoundingClientRect().bottom - 20 - 260;
    const above = cols.filter((x) => x.offsetHeight).map((x) => x.getBoundingClientRect()).filter((b) => b.right > c.left && b.left < c.right).map((b) => b.bottom);
    const want = Math.max(...above, 0) + 8 + 0.075 * 260 - natural;
    ip.style.setProperty("--lift", `${Math.min(Math.max(-80, want), innerHeight - 150 - natural)}px`);
  }
}
// Where a card in the hand sits at rest in the fan — not lifted by the
// mouse, not slid down (tucked), not part-way through either: worked out
// from its place in the fan, so what's sized against it doesn't depend on
// the moment it's measured.
function restRect(slot) {
  const box = slot.offsetParent.getBoundingClientRect(), cs = getComputedStyle(slot);
  const x = parseFloat(cs.getPropertyValue("--x")) || 0, y = parseFloat(cs.getPropertyValue("--y")) || 0;
  const a = (parseFloat(cs.getPropertyValue("--rot")) || 0) * Math.PI / 180;
  const L = box.left + slot.offsetLeft, T = box.top + slot.offsetTop, W = slot.offsetWidth, H = slot.offsetHeight;
  const ox = L + W / 2, oy = T + H * 1.2;  // (transform-origin: 50% 120%)
  const pts = [[L, T], [L + W, T], [L, T + H], [L + W, T + H]].map(([px, py]) => [
    ox + x + (px - ox) * Math.cos(a) - (py - oy) * Math.sin(a),
    oy + y + (px - ox) * Math.sin(a) + (py - oy) * Math.cos(a)]);
  return { left: Math.min(...pts.map((p) => p[0])), right: Math.max(...pts.map((p) => p[0])), top: Math.min(...pts.map((p) => p[1])) };
}
// Is there room between You and the goal for a card being played (at
// 1.2×)? On a small screen there isn't: it's played where it is, raised.
function roomToPlay() {
  const hand = $("hand").getBoundingClientRect();
  const l = $("left").getBoundingClientRect(), r = $("right").getBoundingClientRect();
  return r.left - (l.width ? l.right : hand.left) > 190 * 1.2 + 24;
}
// Where a card is played, outlined faintly while none is (no words): the
// space between the story and the goal, where a picked-up card goes. (Not when there's no room.)
function placeSpot(cards) {
  let spot = $("playSpot");
  if (!spot) {
    spot = Object.assign(document.createElement("div"), { id: "playSpot", className: "play-spot" });
    document.body.appendChild(spot);
  }
  const hand = $("hand").getBoundingClientRect(), c = centreOffset();
  const W = 190 * 1.2, H = 260 * 1.2;
  const roomy = roomToPlay();
  // (where the picked-up card goes: see centreOffset)
  const top = hand.bottom - 20 - 130 + c.y - H / 2;
  // (and only clear of the hand: a big hand's back row may reach up there —
  // where they rest, untransformed: not a hovered card lifted toward it, or
  // one mid-way — measured so, the outline came and went card by card)
  const cardsTop = Math.min(...[...$("hand").querySelectorAll(".card-slot:not(.centred)")].map((x) => restRect(x).top), Infinity);
  const clear = top + H + 12 < cardsTop;
  const there = roomy && clear && !S.result?.solved && document.body.classList.contains("ready");
  // (there all the time, behind a card played into it too: drag that card
  // off and the holder is already there under it)
  const show = there && (cards > 0 || !!S.picking);
  spot.classList.toggle("shown", show);
  // (its corner lips: over the card in it)
  let grip = $("playGrip");
  if (!grip) {
    grip = Object.assign(document.createElement("div"), { id: "playGrip", className: "play-grip" });
    document.body.appendChild(grip);
  }
  grip.classList.toggle("shown", show);
  // (and the lines that tie it to the goal's mat)
  let lines = $("matLines");
  if (!lines) {
    lines = document.createElementNS("http://www.w3.org/2000/svg", "svg");
    lines.id = "matLines";
    lines.setAttribute("class", "mat-lines");
    document.body.appendChild(lines);
  }
  const mat = $("enemy").getBoundingClientRect();
  lines.classList.toggle("shown", show && mat.left > 0);
  // (lit, in the colour of the card, while one's in the holder)
  const held = $("hand").querySelector(".card-slot.centred:not(.in-place) .card");
  lines.classList.toggle("lit", !!held);
  if (held) lines.style.setProperty("--lit", getComputedStyle(held).getPropertyValue("--edge").trim() || "#cfe0f5");
  if (!show) return;
  const left = hand.left + hand.width / 2 + c.x - W / 2;
  spot.style.left = `${left}px`;
  spot.style.top = `${top}px`;
  grip.style.left = `${left - 8}px`;
  grip.style.top = `${top - 8}px`;
  lines.innerHTML = matLines(left + W, top, H, mat);
}
// Two faint lines from the holder's side to the mat's: straight across
// where they're level, else across, a slant, and across again.
function matLines(x1, top, H, mat) {
  const x2 = mat.left, inset = 30;
  if (x2 - x1 < 40) return "";
  const lo = Math.max(top + inset, mat.top + inset), hi = Math.min(top + H - inset, mat.bottom - inset);
  const ya = lo <= hi ? (lo + hi) / 2 : top + H * .3;
  const yb = lo <= hi ? ya : Math.min(Math.max(ya, mat.top + inset), mat.bottom - inset);
  return [-5, 5].map((d) => {
    const a = ya + d, b = yb + d, rise = Math.abs(b - a), mid = (x1 + x2) / 2;
    const run = Math.min(rise, (x2 - x1) * .6) / 2;
    const path = rise < 1 ? `M${x1} ${a}H${x2}` : `M${x1} ${a}H${mid - run}L${mid + run} ${b}H${x2}`;
    return `<path d="${path}"/><circle cx="${x1 + 3}" cy="${a}" r="1.6"/><circle cx="${x2 - 3}" cy="${b}" r="1.6"/>`;
  }).join("");
}

// ---------- playing ----------

// Playing takes two steps: pick the card up (it moves to the middle, the
// left column explains it, and it's aimed: see aiming), then play it.
// The facts a card can use pulse until you reach for one.
for (const id of ["facts", "vars"]) {
  $(id).addEventListener("mouseover", (e) => {
    if (S.picking && e.target.closest(".chip.usable")) $("you").classList.add("reached");
  });
}

function stage(i = S.sel) {
  $("you").classList.remove("reached");
  if (S.busy || S.result?.solved) return;
  const c = hand()[i];
  if (!c) return;
  if (CARDS[c.id].family) return openPack(c.slot);
  pickUp(c.slot);
}
// A pack opens into its cards, which slide out from where it was (see
// renderHand); the first of them is focused.
function openPack(slot) {
  S.picking = S.active = null;
  S.openFamily = slot;
  const members = CARDS[S.level.cards[slot]].members;
  S.sel = Math.max(0, hand().findIndex((c) => members.includes(c.id)));
  render();
}
function closePack() {
  if (S.openFamily == null) return;
  S.openFamily = null;
  render();
}
// Pick up the card in this slot (from the hand, or chosen from a family).
function pickUp(slot) {
  const k = CARDS[S.level.cards[slot]];
  // Nothing chosen to start with (idx -1): you pick.
  // (A card you type for starts with nothing to choose — just the box.)
  const choices = k.choices ? k.choices(goal(), moves()) : k.input ? [] : null;
  // (one option — Cancel's one place, induction's one number — is chosen
  // already: the arrow points at it, the goal shows what it does, and the
  // card plays it; typing instead, if the card takes that, unchooses it)
  S.picking = { slot, choices, idx: choices?.length === 1 ? 0 : -1 };
  S.active = slot;
  S.sel = Math.max(0, hand().findIndex((x) => x.slot === slot));
  render();
  setupEntry(k);
}

// The box for a card that takes something typed: what's typed follows the
// tactic's name (`use` _4_), and the chips below drop names from the board —
// numbers, facts, theorems — into it.
function setupEntry(k, value = "", error = "") {
  // Typing is tucked away behind "Type it" (or "Type it instead", when
  // there's something to click too: facts, options) and opens only when
  // asked, unless you've typed already (a move that came back with Lean's
  // message).
  const tucked = !!k?.input && !value && !error;
  $("pickEntry").classList.toggle("hidden", !k?.input || tucked);
  $("entryOpen").classList.toggle("hidden", !tucked);
  $("entryOpen").textContent = S.picking?.choices?.length ? "✎ Type it instead" : "✎ Type it";
  if (!k?.input) return;
  const g = goal();
  $("entryTactic").textContent = k.name;
  const inp = $("entryInput");
  inp.value = value;
  // (a card may word its box for the goal: use asks for as many as there are)
  inp.placeholder = inp.dataset.placeholder = (typeof k.input.placeholder === "function" ? g && k.input.placeholder(g) : k.input.placeholder) ?? "";
  $("entryError").textContent = error;
  $("entryError").classList.toggle("hidden", !error);
  const thms = new Set((S.level.theorems ?? []).map((t) => t.name));
  // (the card's own suggestions, else everything on the board)
  const names = [...new Set(k.input.suggest?.(g) ?? (g?.hyps ?? []).flatMap((h) => h.names))];
  const doc = (n) => (S.level.theorems ?? []).find((t) => t.name === n);
  // (and the numbers on the board: 0, 2, 5 …)
  const texts = [g?.target ?? "", ...(g?.hyps ?? []).map((h) => h.type)];
  const nums = [...new Set(texts.join(" ").match(/(?<![\w.'₀-₉])\d+(?![\w'])/g) ?? [])].sort((a, b) => a - b);
  // (have starts with a new name: h1 :, or the next free one)
  const taken = new Set((g?.hyps ?? []).flatMap((h) => h.names));
  let fresh = "";
  if (k.name === "have") for (let i = 1; !fresh; i++) if (!taken.has(`h${i}`)) fresh = `h${i} :`;
  entryLists.chips = [...(fresh ? [fresh] : []), ...names, ...nums.filter((n) => !names.includes(n))];
  entryLists.thms = thms;
  entryLists.doc = doc;
  // Pieces of the goal (and facts), to start from: the goal whole, its sides…
  const disp = (t) => t.replace(/ \* /g, " × ");
  // (statements only: a : ℕ has no pieces)
  const said = [g?.target ?? "", ...(g?.hyps ?? []).filter((h) => !isThing(h) && !/^(Type|Sort|Prop)\b/.test(h.type)).map((h) => h.type)];
  let ps = pieces(said.map(disp), new Set(names));
  const ws = k.input.term && g ? useWitnesses(g.target) : [];
  // A card that wants a value (use's witness): only pieces that are values —
  // no statements (the goal, x = 2, Nonempty ℕ), and nothing that mentions
  // a variable not on the board (n + 2 in ∃ n, n + 2 = 5 means nothing outside it).
  if (k.input.term && g) {
    // (from the goal and real facts only — f : ℝ → ℝ has no values in it —
    // and no single letter that isn't on the board: the u of ∀ u, … is
    // bound there, and means nothing on its own)
    const onBoard = new Set(g.hyps.flatMap((h) => h.names));
    const stated = [g.target, ...g.hyps.filter((h) => isStatement(h, g)).map((h) => h.type)];
    const loose = (p) => [...p.matchAll(/(?<![\p{L}\p{N}_'.])\p{L}[₀-₉0-9']*(?![\p{L}\p{N}_'])/gu)].some(([v]) => !onBoard.has(v));
    ps = pieces(stated.map(disp), new Set(names), 10, (p) => p !== disp(g.target) && !TERM_NOT.test(p) && !loose(p));
  }
  entryLists.pieces = ps;
  drawEntryLists();
  // What goes in, when the goal says: use needs a value for the ∃'s x.
  const need = entryNeed(k, g);
  $("entryNeed").innerHTML = need ? `needs ${need}` : "";
  $("entryNeed").classList.toggle("hidden", !need);
  // The keys: digits, brackets, and the symbols this level uses.
  $("entryKeys").innerHTML = entryKeys([...texts, S.start ?? "", ...(S.level.theorems ?? []).map((t) => t.statement ?? "")].join(" "),
    k.input.term ? { term: true, whole: ws.length > 0 && ws.every((w) => /^[ℕℤ]$/u.test(w.type ?? "")) || /^Nonempty [ℕℤ]$/u.test(g?.target ?? ""),
      several: ws.length > 1 } : { rewrites: REWRITERS.has(k.name) });
  // Nothing to pick: straight to typing.
  if (!tucked && !S.picking?.choices?.length) setTimeout(() => inp.focus(), 0);
  syncTable();
}

$("entryOpen").addEventListener("click", () => {
  if (S.picking) S.picking.idx = -1;  // (what's typed is what plays)
  $("entryOpen").classList.add("hidden");
  $("pickEntry").classList.remove("hidden");
  syncTable();
  $("entryInput").focus();
});

// A card you type for, played: it grows from where it lies into a big card
// over the whole table, so the box, its pieces and keys have room — the
// goal and what you have copied along its top (click one of yours to put
// its name in the box). Shut, the box goes back to the card panel.
function syncTable() {
  const P = S.picking, open = !!P && entryShown();
  const table = $("table"), was = !table.classList.contains("hidden");
  if (!open) {
    if (was) {
      table.classList.add("hidden");
      $("pick").appendChild($("pickEntry"));
    }
    return;
  }
  const k = CARDS[S.level.cards[P.slot]];
  const big = $("bigCard");
  big.style.setProperty("--edge", $("pick").style.getPropertyValue("--edge") || "var(--gold)");
  $("bigName").textContent = $("bigCorner").textContent = $("bigCorner2").textContent = k.name;
  $("bigKind").textContent = k.title ?? "";
  setHTML($("bigText"), mathHTML(k.text ?? "", [], { tips: false, prose: true }));
  // (what you have: the numbers, then the facts — as You shows them)
  setHTML($("bigYou"), `<div class="chips">${$("vars").innerHTML}${$("facts").innerHTML}</div>`);
  $("bigGoal").innerHTML = $("goal").innerHTML;
  if ($("goal").dataset.lean) $("bigGoal").dataset.lean = $("goal").dataset.lean; else delete $("bigGoal").dataset.lean;
  $("bigGoal").style.fontSize = `${Math.min(28, parseFloat($("goal").style.fontSize) || 28)}px`;
  if ($("pickEntry").parentElement !== $("bigEntry")) { $("bigEntry").appendChild($("pickEntry")); drawEntryLists(); }
  if (was) return;
  table.classList.remove("hidden");
  // (it grows out of the card being played)
  const from = document.querySelector(`#hand .card-slot[data-slot="${P.slot}"] .card`)?.getBoundingClientRect();
  if (from && !matchMedia("(prefers-reduced-motion: reduce)").matches) {
    const to = big.getBoundingClientRect();
    big.animate([
      { transform: `translate(${from.left - to.left}px, ${from.top - to.top}px) scale(${from.width / to.width}, ${from.height / to.height})`, opacity: 0.6, borderRadius: "40px" },
      { transform: "none", opacity: 1 }],
    { duration: 380, easing: "cubic-bezier(.2,.8,.2,1)", fill: "backwards" });
    table.animate([{ backgroundColor: "#04070d00", backdropFilter: "blur(0px)" }, {}], { duration: 380, easing: "ease-out" });
  }
  setTimeout(() => $("entryInput").focus(), 0);
}
$("bigClose").addEventListener("click", () => unstage());
// (a click on the table around the card puts it back too)
// The Lean button (top right of Prove this): the goal as Lean printed it —
// its assumptions, then ⊢ the goal, as in Lean's infoview — over the
// board's drawing. Mostly for debugging. Laid out as in Lean's own editor:
// what we send (the code), then, in a box of its own, what Lean sends back
// (its goals, headed "1 goal" / "No goals", as its infoview prints them).
// Each half scrolls on its own, so Lean's reply stays in view under long code.
// The code is exactly what Lean checks (server.py, level_body): the theorem
// as written (where the goals leave things out: 10 + 5 = 3 is
// (10 + 5 : ZMod 12) = 3), then the tactics played so far, skip if none.
function rawLean() {
  const L = S.level;
  if (!S.result) return null;
  const tactics = [...(L.opening ? [L.opening] : []), ...(S.result.tactics ?? [])];
  const code = L.statement
    ? [`theorem level${L.binders ? ` ${L.binders}` : ""} : ${L.statement} := by`,
      ...(tactics.length ? tactics : ["skip"]).map((t) => t.split("\n").map((l) => `  ${l}`).join("\n"))].join("\n")
    : "";
  const goals = S.result.solved ? [] : S.result.goals ?? [];
  const state = goals.map((g) => [...(g.case ? [`case ${g.case}`] : []),
    ...g.hyps.map((h) => `${h.names.join(" ")} : ${h.lean ?? h.type}`), `⊢ ${g.lean ?? g.target}`].join("\n")).join("\n\n");
  const head = goals.length ? `${goals.length} goal${goals.length > 1 ? "s" : ""}` : "No goals";
  return { code, head, state };
}
// Either way round: hovered, a preview of the other view (Lean's text over
// the drawing, or the drawing back from under it); clicked, that view stays
// — Lean's kept up to date by render, and can be selected and copied.
let rawStuck = false;
function showRaw(on) {
  const box = $("goalRaw"), raw = on && rawLean();
  box.hidden = !raw;
  $("enemy").style.minHeight = "";
  box.classList.toggle("stuck", rawStuck);
  $("leanRaw").classList.toggle("on", rawStuck);
  $("leanRaw").title = rawStuck ? "Hover: the goal as drawn · Click: back to it" : "Hover: the Lean, and what Lean says · Click: keep it on";
  if (!raw) return;
  box.querySelector(".raw-code").textContent = raw.code;
  box.querySelector(".raw-code").hidden = !raw.code;
  box.querySelector(".raw-head").textContent = `Response from Lean: ${raw.head}`;
  box.querySelector(".raw-goals").textContent = raw.state;
  // (typing Lean: when the view's kept on, the proof's not done, and the
  // level's one of ours — an imported game has its own typed cards)
  box.querySelector(".raw-input").hidden = !rawStuck || !!S.result?.solved || !!S.level.imported;
  const err = box.querySelector(".raw-error");
  err.textContent = rawError ?? "";
  err.hidden = !rawError;
  // (over what you have too: Lean's text says it, above the ⊢; tall enough
  // for both halves to be readable, each scrolling within it)
  const you = $("you"), from = you.classList.contains("hidden") ? $("goals") : you;
  box.style.top = `${from.offsetTop}px`;
  // (filling the screen: down to the bottom of the board)
  const full = $("enemy").classList.contains("full");
  const h = full ? $("enemy").clientHeight - from.offsetTop - 16
    : Math.max(220, $("goals").offsetTop + $("goals").offsetHeight - from.offsetTop);
  box.style.height = `${h}px`;
  if (full) return;
  // (a board too short for it grows to hold it, its padding below kept)
  const enemy = $("enemy"), below = enemy.clientHeight - ($("goals").offsetTop + $("goals").offsetHeight);
  if (from.offsetTop + h + Math.max(below, 10) > enemy.clientHeight) enemy.style.minHeight = `${from.offsetTop + h + Math.max(below, 10)}px`;
}
$("leanRaw").addEventListener("mouseenter", () => showRaw(!rawStuck));
$("leanRaw").addEventListener("mouseleave", () => showRaw(rawStuck));
// (just clicked, the view chosen shows, though the mouse is still on it)
$("leanRaw").addEventListener("click", () => { rawStuck = !rawStuck; showRaw(rawStuck); if (rawStuck) $("leanInput").focus(); });
// A tactic typed in the Lean view: a move like any card's (Undo takes it
// back), but in Lean's own words. What Lean says against it shows under
// the goals till the next try.
let rawError = null;
$("leanInput").addEventListener("keydown", async (e) => {
  if (e.key === "Escape") { e.target.blur(); return; }
  if (e.key !== "Enter" || S.busy) return;
  e.preventDefault();
  const tactic = e.target.value.trim();
  if (!tactic) return;
  const move = { card: "lean", tactic };
  S.picking = S.active = null;
  S.busy = true;
  const r = await check([...moves(), move]);
  S.busy = false;
  rawError = r.ok ? null : (r.error ?? "That doesn't work here.");
  if (!r.ok) return showRaw(rawStuck);
  e.target.value = "";
  const prevGoals = S.result?.goals ?? [];
  S.played.push({ slot: null, move });
  if ((r.solved ? 0 : r.goals.length) < prevGoals.length && prevGoals[0]) {
    const g0 = prevGoals[0];
    S.done.push({ target: S.origins[g0.case] ?? g0.target, case: g0.case, at: S.played.length - 1 });
  }
  S.result = r;
  noteOrigins();
  render();
  if (r.solved) await won(r);
});
// The whole board, filling the screen (either view): for long proofs and
// big goals. Again, or Escape, puts it back.
function setFull(on) {
  $("enemy").classList.toggle("full", on);
  document.body.classList.toggle("board-full", on);
  $("fullBtn").title = on ? "Back to normal size" : "Fill the screen";
  $("fullBtn").setAttribute("aria-label", $("fullBtn").title);
  render();
}
$("fullBtn").addEventListener("click", () => setFull(!$("enemy").classList.contains("full")));
addEventListener("keydown", (e) => { if (e.key === "Escape" && $("enemy").classList.contains("full") && !e.target.closest?.("input")) setFull(false); });
// Copying maths gives Lean: what's hidden comes back, what's only drawn
// goes (display.js, leanCopy: from Lean's own text where the statement
// has it, data-lean). (Prose copies as it is.)
const MATHS = ".goal-box, .stmt, .chip .type, .title-stmt, .done-stmt, .lore-sig, .lore-eq";
document.addEventListener("copy", (e) => {
  const sel = getSelection();
  if (!sel.rangeCount || sel.isCollapsed) return;
  const r = sel.getRangeAt(0), anc = r.commonAncestorContainer;
  const box = document.createElement("div");
  box.append(r.cloneContents());
  if (!(anc.nodeType === 1 ? anc : anc.parentElement).closest(MATHS) && !box.querySelector(MATHS)) return;
  e.clipboardData.setData("text/plain", leanCopy(r));
  e.preventDefault();
});
$("table").addEventListener("mousedown", (e) => { if (e.target === $("table")) unstage(); });
// A click on the problem: the piece lit under the mouse (x = 0, a ^ 2 + b ^ 2)
// goes in the box — or, on a fact's or number's name, the name.
$("bigCard").querySelector(".big-board").addEventListener("click", (e) => {
  if (litPiece) insertEntry(litPiece, /\s/.test(litPiece) ? "piece" : "word");
  else {
    const c = e.target.closest("#bigYou [data-name]");
    if (!c || c.dataset.name === "proved") return;
    insertEntry(c.dataset.name);
  }
  drawEntryLists();
});

// What's offered beside the box — names (yours, the theorems, numbers) and
// pieces of the statements — narrowed, as you type, to what fits the word
// you're typing (a few at most: there may be eighty theorems).
const entryLists = { chips: [], pieces: [], thms: new Set(), doc: () => null };
const FEW_CHIPS = 8, FEW_PIECES = 8;
function typingWord() {
  const inp = $("entryInput");
  return (inp.value.slice(0, inp.selectionStart ?? inp.value.length).match(/[\p{L}\p{N}_.'₀-₉]+$/u) ?? [""])[0].toLowerCase();
}
function drawEntryLists() {
  const w = typingWord();
  const fits = (t) => !w || t.toLowerCase().includes(w);
  // (those starting with the word first)
  const first = (a, b) => (b.toLowerCase().startsWith(w) - a.toLowerCase().startsWith(w));
  const { thms, doc } = entryLists;
  const chips = entryLists.chips.filter(fits).sort(w ? first : () => 0).slice(0, FEW_CHIPS);
  setHTML($("entryChips"), chips.map((n) => `<button type="button" data-insert="${esc(n)}" class="${thms.has(n) ? "thm" : /^\d/.test(n) ? "num" : ""}"
      title="${esc(doc(n) ? `${doc(n).statement ?? ""}\n${doc(n).doc ?? ""}` : "")}">${esc(n)}</button>`).join(""));
  const ps = entryLists.pieces.filter(fits).slice(0, FEW_PIECES);
  setHTML($("entryPieces"), ps.map((p) => `<button type="button" data-insert="${esc(p)}" data-kind="piece">${piecePretty(p)}</button>`).join(""));
  // (none: hidden — but on the big card, its room is kept, so nothing moves)
  const big = $("pickEntry").parentElement === $("bigEntry");
  $("entryPieces").classList.toggle("hidden", !ps.length && (!big || !entryLists.pieces.length));
}

// A piece, drawn as the goal is (∂ₓ, a b ↦, a²): only drawn so — what
// goes into the box is Lean's own text.
const piecePretty = (p) => prettyGlyphs(mathHTML(p, [], { tips: false }))
  .replace(/ \^ (?:<[^>]*>)*(\d+|[a-z])(?:<\/[^>]*>)*/g, "<sup>$1</sup>");

// The pieces of statements worth starting from: each whole, then its sides
// at =, ≤, ∧ … down to (not including) single names — those are chips.
const PIECE_OPS = [[" ↔ "], [" → "], [" ∨ ", " or "], [" ∧ ", " and "], [" = ", " ≠ ", " ≤ ", " < ", " ≥ ", " > ", " ∈ ", " ∉ ", " ⊆ ", " ∣ ", " ≡ "],
  [" + ", " - "], [" × ", " * ", " / "]];
function pieces(texts, names, max = 10, keep = () => true) {
  const out = [];
  const walk = (t, d) => {
    t = unparen(t.trim());
    const body = t.match(/^[∀∃]\s*[^,]+,\s*(.+)$/) ?? t.match(/^¬\s*(.+)$/);
    if (body) return walk(body[1], d);
    if (!t || d > 4 || names.has(t) || /^[\w'.₀-₉]+$/.test(t)) return;
    if (!out.includes(t)) out.push(t);
    for (const ops of PIECE_OPS) {
      const sides = splitTop(t, ops);
      if (sides) { sides.forEach((x) => walk(x, d + 1)); return; }
    }
  };
  texts.forEach((t) => walk(t, 0));
  return out.filter((p) => p.length <= 60 && keep(p)).slice(0, max);
}

function entryNeed(k, g) {
  if (!g) return "";
  if (k.name === "use") {
    // (the ∃s at the front of the goal: ∃ a : A, or ∃ (n : ℕ) (b : Bool), …)
    const ws = useWitnesses(g.target);
    if (!ws.length) return "";
    const one = (w) => `<b>${esc(w.name)}</b>${w.type ? ` : ${esc(w.type)}` : ""}`;
    // (several: use 1, 2, 3 — commas between)
    return ws.length > 1 ? `values for ${ws.map(one).join(", ")}, with commas between` : `a value for ${one(ws[0])}`;
  }
  if (k.name === "have") return "a name, then <b>:</b> and what it says";
  return "";
}

// Keys: digits, brackets, and every symbol the level's statements use (the
// common few always: + = ( ) …), plus editing — a word at a time.
const KEY_SYMS = ["+", "-", "×", "/", "^", "=", "≠", "<", "≤", ">", "≥", "¬", "∧", "∨", "→", "↔", "∀", "∃", "∈", "∉", "⊆", "∪", "∩", "∣", "|", "≡", "√", "∘", "↦", "←", "⁻¹"];
const KEY_ALWAYS = new Set(["+", "-", "×", "/", "=", "<", "≤"]);
// (Statements, not values: a value for use's box has none of these.)
const TERM_NOT = /[=≠<>≤≥∈∉⊆∣≡↔→∧∨¬∀∃⊢]|\b(?:Nonempty|True|False)\b|\.Nonempty\b/u;
// Keys for a value only (use's witness): arithmetic and brackets, no logic;
// no decimal point for whole numbers; a comma only when it takes several.
const KEY_TERM = new Set(["+", "-", "×", "/", "^", "√", "|", "⁻¹", "∘", "↦"]);
// Cards that take rewrite rules (rw [← h], simp [← h]): ← always, to use
// an equation right to left.
const REWRITERS = new Set(["rw", "rewrite", "rwa", "nth_rewrite", "nth_rw", "rw_mod_cast", "simp_rw",
  "simp", "simp_all", "dsimp", "simpa", "field_simp", "norm_num"]);
function entryKeys(text, { term = false, whole = false, several = false, rewrites = false } = {}) {
  const t = text.replace(/ \* /g, " × ");
  const syms = KEY_SYMS.filter((c) => (!term || KEY_TERM.has(c)) && (KEY_ALWAYS.has(c) || t.includes(c) || (c === "↦" && /fun|λ/.test(t)) || (c === "←" && rewrites)));
  const key = (label, ins, kind, cls = "") => `<button type="button" class="${cls}" data-insert="${esc(ins)}" data-kind="${kind}"${TYPED[label] ? ` title="${esc([TYPED[label][0], ...TYPED[label].filter((t) => !t.startsWith("\\"))].slice(0, 2).join(" or "))}"` : ""}>${esc(label)}</button>`;
  return `<div class="row">${[..."1234567890"].map((d) => key(d, d, "digit")).join("")}${whole ? "" : key(".", ".", "digit")}</div>
    <div class="row">${key("(", "(", "open")}${key(")", ")", "close")}${term ? "" : key("⟨", "⟨", "open") + key("⟩", "⟩", "close")}${!term || several ? key(",", ",", "comma") : ""}${term ? "" : key(":", ":", "op")}
      ${syms.map((c) => key(c, c === "↦" ? "fun x ↦" : c, c === "¬" || c === "∀" || c === "∃" || c === "√" || c === "←" ? "prefix" : c === "⁻¹" ? "close" : "op")).join("")}
      <span class="edit"><button type="button" data-edit="left" title="back a character">◀</button><button type="button" data-edit="right" title="forward a character">▶</button><button type="button" data-edit="back" title="delete the word before">⌫</button><button type="button" data-edit="clear" title="clear">clear</button></span></div>`;
}

// Drop something into the box at the cursor, spaced as it should be:
// names and pieces as words, digits run together (1 then 2 is 12),
// brackets hug what they hold.
function insertEntry(text, kind = "word") {
  const inp = $("entryInput");
  const at = inp.selectionStart ?? inp.value.length;
  let before = inp.value.slice(0, at), after = inp.value.slice(inp.selectionEnd ?? at);
  const glued = /[\s(⟨\[]$/.test(before) || !before;
  let add;
  if (kind === "digit") add = (/[\d.]$/.test(before) || glued ? "" : " ") + text;
  else if (kind === "close") { before = before.replace(/\s+$/, ""); add = text; }
  else if (kind === "comma") { before = before.replace(/\s+$/, ""); add = text + " "; }
  else if (kind === "open" || kind === "prefix") add = (glued ? "" : " ") + text;
  else if (kind === "piece") {
    // (a piece with an operator in it goes in brackets, should it join others)
    // (after a name — an argument, f (a + b) — or a tighter operator)
    const t = / /.test(text) && (/[\w'₀-₉)⟩+\-×*/^¬]$/.test(before.trim()) || /^[×*/^]/.test(after.trim())) ? `(${text})` : text;
    add = (glued ? "" : " ") + t + (/^\s/.test(after) ? "" : " ");
  }
  else add = (glued ? "" : " ") + text + (/^[\s)⟩\],]/.test(after) ? "" : " ");
  inp.value = before + add + after;
  inp.focus();
  inp.selectionStart = inp.selectionEnd = before.length + add.length;
}

function editEntry(what) {
  const inp = $("entryInput");
  const at = inp.selectionStart ?? inp.value.length, end = inp.selectionEnd ?? at;
  if (what === "clear") { inp.value = ""; }
  else if (what === "left") inp.selectionStart = inp.selectionEnd = Math.max(0, at - 1);
  else if (what === "right") inp.selectionStart = inp.selectionEnd = Math.min(inp.value.length, end + 1);
  else if (what === "back") {
    const after = inp.value.slice(end);
    let before = inp.value.slice(0, at);
    if (end === at) {
      // (a word — h1, 12, add_comm — or one symbol, and the space before it)
      before = before.replace(/\s+$/, "");
      before = before.replace(/(?:[\w'.₀-₉]+|.)$/u, "").replace(/\s+$/, "");
      if (before && after && !/^\s/.test(after)) before += " ";
    }
    inp.value = before + after;
    inp.selectionStart = inp.selectionEnd = before.length;
  }
  inp.focus();
}

for (const id of ["entryChips", "entryPieces", "entryKeys"]) {
  // (clicking a key keeps the cursor where it is: no blur)
  $(id).addEventListener("mousedown", (e) => { if (e.target.closest("button")) e.preventDefault(); });
  $(id).addEventListener("click", (e) => {
    const b = e.target.closest("[data-insert], [data-edit]");
    if (!b) return;
    if (b.dataset.edit) editEntry(b.dataset.edit);
    else {
      // (a suggestion for the word being typed takes its place: vec → VectorCalculus.vector_eq)
      const w = typingWord(), inp = $("entryInput");
      if (w && id !== "entryKeys" && b.dataset.insert.toLowerCase().includes(w)) {
        const at = inp.selectionStart ?? inp.value.length;
        inp.value = inp.value.slice(0, at - w.length) + inp.value.slice(at);
        inp.selectionStart = inp.selectionEnd = at - w.length;
      }
      insertEntry(b.dataset.insert, b.dataset.kind);
    }
    drawEntryLists();
  });
}
$("pickEntry").addEventListener("submit", (e) => {
  e.preventDefault();
  commit();
});

function unstage() {
  S.picking = S.active = null;
  render();
}

function commit() {
  const P = S.picking;
  if (!P || S.busy) return;
  const id = S.level.cards[P.slot];
  const k = CARDS[id];
  if (P.choices === null) return resolve(P.slot, { card: id });
  // Something typed (and no option chosen instead): play that.
  const typed = k.input && !P.choices[P.idx] ? $("entryInput").value.trim() : "";
  if (typed) {
    S.typed = { slot: P.slot, value: typed };
    // (× is how the board writes times; Lean wants *)
    const lean = typed.replace(/\s*×\s*/g, " * ");
    const move = { card: id, args: k.input.toArgs ? k.input.toArgs(lean) : lean };
    if (!$("table").classList.contains("hidden")) return tryOnTable(P.slot, move);
    return resolve(P.slot, move);
  }
  // Nothing typed, nothing chosen: a card whose arguments are optional
  // plays bare.
  if (k.input?.optional && !P.choices[P.idx]) return resolve(P.slot, { card: id });
  if (!P.choices.length && !k.input) return fizzle(P.slot);
  // Nothing chosen, but the arrow points at something (the one fact there
  // is, either way round): that, as it says.
  if (aim.t?.kind === "entry" && aim.armed) return aim.t.el.click();
  if (!P.choices[P.idx] && aim.t && aim.armed) P.idx = aim.t.i;
  // Nothing chosen yet: what it can act on throbs again, and the arrow's
  // question (on which number? where?) gives a nudge.
  if (!P.choices[P.idx]) {
    $("you").classList.remove("reached");
    aimNudge();
    return;
  }
  return resolve(P.slot, P.choices[P.idx].move);
}

// A term typed on the big card is tried there first: wrong, the card shakes
// where it is and says what Lean said; right, it's played as any card is
// (Lean's answer is remembered, so that's no second wait).
async function tryOnTable(slot, move) {
  S.busy = true;
  $("bigCard").classList.add("thinking");
  const r = await check([...moves(), move]);
  $("bigCard").classList.remove("thinking");
  S.busy = false;
  if (r.ok) return resolve(slot, move);
  S.typed = null;
  $("entryError").textContent = $("entryError").title = r.error ?? "That doesn't work here.";
  $("entryError").classList.remove("hidden");
  if (!matchMedia("(prefers-reduced-motion: reduce)").matches)
    $("bigCard").animate([{ transform: "none" }, { transform: "translateX(-14px) rotate(-.4deg)" }, { transform: "translateX(11px) rotate(.3deg)" },
      { transform: "translateX(-6px)" }, { transform: "translateX(3px)" }, { transform: "none" }], { duration: 420, easing: "ease-out" });
  $("entryInput").focus();
}

// Does choosing an option play the card at once? Yes, unless the card asks
// two things — rw asks which fact *and* which way, so it waits for the card.
const choiceIsFinal = (P) => {
  if (P.choices?.some((c) => c.move.reverse || c.at)) return false;
  // (a fact with several options — what to plug in — waits for the pick)
  const c = P.choices?.[P.idx];
  return !c?.fact || P.choices.filter((x) => x.fact === c.fact).length < 2;
};

async function resolve(slot, move) {
  S.busy = true;
  S.picking = null;
  const w = $("hand").querySelector(`[data-slot="${slot}"]`);
  // Ask Lean straight away; the card moves while it thinks.
  const pending = check([...moves(), move]);
  await toCentre(slot);
  const path = await lunge(w);
  const r = await pending;

  if (!r.ok) {
    // It doesn't work: shake and go back — saying why in plain words, when
    // the card can tell from the shapes on the board (see why in cards.js).
    const g = goal(), k = CARDS[S.level.cards[slot]];
    await shakeBack(w, path);
    if (S.typed?.slot !== slot && g) sayWhy(k.why?.(g, move));
    S.busy = false;
    S.active = null;
    render();
    // Except for something you typed: that comes back up, with what Lean said.
    const t = S.typed;
    S.typed = null;
    if (t?.slot === slot) {
      const i = hand().findIndex((c) => c.slot === slot);
      if (i >= 0) {
        stage(i);
        setupEntry(CARDS[S.level.cards[slot]], t.value, r.error ?? "That doesn't work here.");
      }
    }
    return;
  }
  S.typed = null;
  await finishFlight(w, path);
  w.remove();
  S.active = null;
  hit();
  const before = new Set((S.hyps ?? []).flatMap((h) => h.names));
  const prevGoals = S.result?.goals ?? [];
  S.played.push({ slot, move });
  S.openFamily = null;  // (a move that works closes an open pack)
  // One fewer goal (or none left): the goal you were on is finished.
  if ((r.solved ? 0 : r.goals.length) < prevGoals.length && prevGoals[0]) {
    const g0 = prevGoals[0];
    S.done.push({ target: S.origins[g0.case] ?? g0.target, case: g0.case, at: S.played.length - 1 });
  }
  S.result = r;
  noteOrigins();
  S.busy = false;
  if (S.mouse) S.sel = -1;
  render();
  // Things the move brought into being (intro's ε and hε, obtain's N…) fly
  // out of the goal into You.
  const born = (goal()?.hyps ?? []).flatMap((h) => h.names).filter((n) => !before.has(n));
  if (born.length) flyIntoYou(born);
  else if (CARDS[S.level.cards[slot]].flies) flyIntoGoal(choiceLabel(slot, move));
  if (r.solved) await won(r);
}
// Solved: marked, scored and shown.
async function won(r) {
  markSolved(LEVEL_ID);
  const score = scoreOf(S.level.par, S.played.filter((p) => p.move.card !== "focus").length);
  if (score) markStars(LEVEL_ID, score.stars);
  await victory(!!S.level.world_end);
  showWin({ world: S.level.world_end, script: r.tactics.map(tidyTactic).join("\n"), score,
    unlock: S.level.theorem ? `${S.level.imported ? "New theorem" : "New card"}: ${S.level.theorem}` : "",
    text: S.level.recap ? storyHTML(S.level.recap) : S.level.conclusion ? proseHTML(S.level.conclusion) : "" });
}
// The proof as the win box shows it: Lean's own words, but as the cards say
// them (our rfl is Lean's with_reducible rfl, our rw its rewrite, and
// induction's case lines are left out).
function tidyTactic(t) {
  return t.replace(/^with_reducible /, "").replace(/^rewrite \[/, "rw [").replace(/^(induction \S+) with\n[\s\S]*$/, "$1")
    .replace(/\(([\p{L}\p{N}_']+)\)/gu, "$1");   // add_zero (0) as add_zero 0
}
// Why a move didn't work, in the middle of the table where the card was:
// parts alternate words and maths. It goes after a while, or with the next
// thing you do.
let whyGone = null;
function sayWhy(parts) {
  let el = $("why");
  if (!el) {
    el = Object.assign(document.createElement("div"), { id: "why", className: "gone" });
    document.body.appendChild(el);
    addEventListener("pointerdown", () => el.classList.add("gone"), true);
    addEventListener("keydown", () => el.classList.add("gone"), true);
  }
  clearTimeout(whyGone);
  if (!parts) return el.classList.add("gone");
  el.innerHTML = parts.map((p, i) => i % 2 ? ` ${mathHTML(p, [], { tips: false })}` : /^[,.;:]/.test(p) ? esc(p) : ` ${esc(p)}`).join("").trim();
  el.classList.remove("gone");
  whyGone = setTimeout(() => el.classList.add("gone"), 9000);
}
// Out of three: as few moves as the level's own solution (its par: the
// moves that stand, so a move undone doesn't count, nor clicking a goal to
// work on it), or fewer — three; within half as many again — two; else one.
function scoreOf(par, moves) {
  if (!par) return null;
  return { moves, par, stars: moves <= par ? 3 : moves <= Math.ceil(par * 1.5) ? 2 : 1 };
}
// The level won: what proved it, what it unlocks, and on to the next.
function showWin({ world, script, unlock = "", text = "", score = null }) {
  $("winTitle").textContent = world ? "World complete!" : "Proved it!";
  setHTML($("winScore"), score ? `<div class="win-stars" aria-label="${score.stars} out of 3">${[1, 2, 3].map((k) =>
    `<span class="${k <= score.stars ? "on" : ""}" style="animation-delay:${0.25 + k * 0.18}s">★</span>`).join("")}</div>
    <div class="win-moves">${score.moves} move${score.moves === 1 ? "" : "s"}${score.moves < score.par ? ` — fewer than our ${score.par}!`
      : score.moves === score.par ? " — the fewest we know" : ` — it can be done in ${score.par}`}</div>` : "");
  $("winScript").textContent = script;
  $("winUnlock").textContent = unlock;
  $("winText").innerHTML = text;
  $("nextBtn").classList.toggle("hidden", !S.level.next);
  $("nextBtn").textContent = world ? "Next world →" : "Next level →";
  // (the optional levels branching off this one: one button, to the first
  // not yet solved; on a bonus level, on to the next bonus off the same one)
  const solved = solvedLevels(), branches = S.level.branches ?? [];
  const bonus = S.level.next_bonus ?? (branches.find((b) => !solved.has(b.id)) ?? branches[0])?.id;
  setHTML($("bonusBtns"), bonus ? `<button class="bonus" data-level="${esc(bonus)}" title="An optional level that branches off ${S.level.next_bonus ? "the same level" : "this one"}">★ ${S.level.next_bonus ? "Next bonus level" : "Bonus level"} →</button>` : "");
  $("win").classList.remove("hidden");
  celebrate(world ? 70 : 34);
  // (and more confetti, raining down over the box)
  if (!calm()) confettiRain(world ? 160 : 90);
}

const calm = () => matchMedia("(prefers-reduced-motion: reduce)").matches;

// The level solved, before the win box: a flash and a shockwave out of the
// goal, confetti bursting from it and from both lower corners, over
// everything, the hand's cards flung into the air, the board jolted. Then a
// couple of seconds to enjoy it.
async function victory(world) {
  if (calm()) return sleep(700);
  const g = $("goal").getBoundingClientRect();
  const cx = g.left + g.width / 2, cy = g.top + g.height / 2;
  $("goal").animate([{ filter: "brightness(3) drop-shadow(0 0 30px #fff6d6)" }, { filter: "none" }], { duration: 900, easing: "ease-out" });
  shockwave(cx, cy);
  document.querySelector(".arena").animate(
    [0, -9, 8, -6, 4, -2, 0].map((x, i) => ({ transform: `translate(${x}px, ${i % 2 ? 4 : -3}px)` })),
    { duration: 420, easing: "ease-out" });
  confettiBurst(cx, cy, world ? 220 : 140, { angle: -Math.PI / 2, spread: 2 * Math.PI, speed: [500, 1300] });
  const H = innerHeight, W = innerWidth;
  setTimeout(() => {
    confettiBurst(0, H, world ? 110 : 70, { angle: -Math.PI / 3, spread: .5, speed: [900, 1700] });
    confettiBurst(W, H, world ? 110 : 70, { angle: -2 * Math.PI / 3, spread: .5, speed: [900, 1700] });
  }, 250);
  flingCards(cx);
  await sleep(world ? 2500 : 2000);
}

// A ring of light spreading from (x, y).
function shockwave(x, y) {
  const r = Object.assign(document.createElement("i"), { className: "shockwave" });
  Object.assign(r.style, { left: `${x}px`, top: `${y}px` });
  document.body.appendChild(r);
  r.animate([{ transform: "translate(-50%, -50%) scale(.1)", opacity: 1 }, { transform: "translate(-50%, -50%) scale(9)", opacity: 0 }],
    { duration: 800, easing: "cubic-bezier(.1, .8, .3, 1)" }).finished.then(() => r.remove());
}

// The hand's cards thrown up and away (from the goal's side), spinning, and
// falling off the bottom of the screen. Above the board while they fly;
// replay puts them back (see replayBtn).
function flingCards(cx) {
  const hand = $("hand");
  hand.style.zIndex = 5;
  [...hand.querySelectorAll(".card-slot")].forEach((el, k) => {
    const base = getComputedStyle(el).transform.replace("none", "");
    const b = el.getBoundingClientRect();
    const side = Math.sign(b.left + b.width / 2 - cx) || (Math.random() < .5 ? -1 : 1);
    const vx = side * (150 + Math.random() * 450), vy = -(900 + Math.random() * 600), G = 2600;
    const spin = (Math.random() < .5 ? -1 : 1) * (360 + Math.random() * 540);
    // Spun about a point near its middle — a little off, each its own —
    // not the slot's transform origin (below the card, for the fan), which
    // swung it round like a door.
    const px = 0.4 + Math.random() * 0.2, py = 0.35 + Math.random() * 0.3;
    const dx = (px - 0.5) * el.offsetWidth, dy = (py - 1.2) * el.offsetHeight;
    const T = 1.6, frames = [];
    for (let i = 0; i <= 12; i++) {
      const t = (i / 12) * T;
      frames.push({ transform: `translate(${vx * t}px, ${vy * t + G * t * t / 2}px) ${base} translate(${dx}px, ${dy}px) rotate(${spin * t / T}deg) translate(${-dx}px, ${-dy}px)` });
    }
    el.animate(frames, { duration: T * 1000, delay: 120 + k * 45, easing: "linear", fill: "forwards" });
  });
}

// Confetti: paper rectangles that tumble and flutter down, drawn on one
// canvas above everything (the win box included); gone when they're all off
// screen.
const CONFETTI = ["#eac66e", "#fff1c4", "#7cc4f5", "#7ee08f", "#ff8fa3", "#c79bff", "#ffffff"];
let confetti = null;
function confettiLayer() {
  if (confetti) return confetti;
  const c = Object.assign(document.createElement("canvas"), { className: "confetti" });
  document.body.appendChild(c);
  const ctx = c.getContext("2d"), bits = [];
  const fit = () => { const d = devicePixelRatio || 1; c.width = innerWidth * d; c.height = innerHeight * d; ctx.setTransform(d, 0, 0, d, 0, 0); };
  fit();
  addEventListener("resize", fit);
  let last = performance.now();
  const step = (now) => {
    const dt = Math.min(.05, (now - last) / 1000);
    last = now;
    ctx.clearRect(0, 0, innerWidth, innerHeight);
    for (let i = bits.length - 1; i >= 0; i--) {
      const p = bits[i];
      if ((p.wait -= dt) > 0) continue;
      p.vx *= Math.exp(-p.drag * dt);
      p.vy = p.vy * Math.exp(-p.drag * dt) + 1400 * dt;
      p.vy = Math.min(p.vy, p.fall);
      p.x += (p.vx + Math.sin(p.phase) * 40) * dt;
      p.y += p.vy * dt;
      p.rot += p.spin * dt;
      p.phase += p.flutter * dt;
      if (p.y > innerHeight + 30) { bits.splice(i, 1); continue; }
      ctx.save();
      ctx.translate(p.x, p.y);
      ctx.rotate(p.rot);
      ctx.scale(1, Math.cos(p.phase));
      ctx.fillStyle = p.color;
      ctx.fillRect(-p.w / 2, -p.h / 2, p.w, p.h);
      ctx.restore();
    }
    if (bits.length) requestAnimationFrame(step);
    else { removeEventListener("resize", fit); c.remove(); confetti = null; }
  };
  confetti = { bits, start: () => { last = performance.now(); requestAnimationFrame(step); } };
  confetti.start();
  return confetti;
}
function confettiBit(x, y, vx, vy, wait = 0) {
  const big = Math.random() < .3;
  return { x, y, vx, vy, wait, w: big ? 9 : 6 + Math.random() * 3, h: big ? 14 : 8 + Math.random() * 6,
    rot: Math.random() * 7, spin: (Math.random() - .5) * 14, phase: Math.random() * 7, flutter: 6 + Math.random() * 8,
    drag: 1.2 + Math.random() * 1.2, fall: 160 + Math.random() * 140, color: CONFETTI[(Math.random() * CONFETTI.length) | 0] };
}
// n pieces out of (x, y), around angle (radians; spread wide), at speed [lo, hi] px/s.
function confettiBurst(x, y, n, { angle, spread, speed: [lo, hi] }) {
  const { bits } = confettiLayer();
  for (let i = 0; i < n; i++) {
    const a = angle + (Math.random() - .5) * spread, v = lo + Math.random() * (hi - lo);
    bits.push(confettiBit(x, y, Math.cos(a) * v, Math.sin(a) * v));
  }
}
// n pieces falling in from above the top of the screen, a few at a time.
function confettiRain(n) {
  const { bits } = confettiLayer();
  for (let i = 0; i < n; i++)
    bits.push(confettiBit(Math.random() * innerWidth, -20, (Math.random() - .5) * 200, 100 + Math.random() * 200, Math.random() * 1.5));
}

// Gold sparks burst out from behind the win box (more for a world done).
function celebrate(n) {
  if (matchMedia("(prefers-reduced-motion: reduce)").matches) return;
  const win = $("win");
  for (let i = 0; i < n; i++) {
    const a = (i / n) * 2 * Math.PI + Math.random() * .4, d = 160 + Math.random() * 260;
    const s = Object.assign(document.createElement("i"), { className: "spark" });
    s.style.setProperty("--dx", `${Math.cos(a) * d}px`);
    s.style.setProperty("--dy", `${Math.sin(a) * d * .7}px`);
    s.style.setProperty("--d", `${Math.random() * 120}ms`);
    s.style.setProperty("--s", `${4 + Math.random() * 6}px`);
    win.appendChild(s);
    setTimeout(() => s.remove(), 2000);
  }
}

// Card animations. Each keyframe prefixes a screen-space translate to the
// card's current (lifted, scaled) transform, so nothing snaps at the start.
function cardPath(w) {
  const card = w.querySelector(".card");
  const base = getComputedStyle(card).transform.replace("none", "");
  const a = card.getBoundingClientRect();
  const b = $("goal").getBoundingClientRect();
  const dx = b.left + b.width / 2 - (a.left + a.width / 2);
  const dy = b.top + b.height / 2 - (a.top + a.height / 2);
  const at = (f, extra = "") => `translate(${dx * f}px, ${dy * f}px) ${base} ${extra}`;
  return { card, at };
}

async function lunge(w) {
  w.classList.add("flying");
  const path = cardPath(w);
  await path.card.animate([{ transform: path.at(0) }, { transform: path.at(0.4) }],
    { duration: 110, easing: "ease-out", fill: "forwards" }).finished;
  return path;
}

async function finishFlight(w, { card, at }) {
  await card.animate(
    [{ transform: at(0.4), opacity: 1 }, { transform: at(1, "scale(0.3) rotate(20deg)"), opacity: 0 }],
    { duration: 260, easing: "ease-in", fill: "forwards" }).finished;
}

// Failed play, after the 110ms lunge: a quick shake (160ms), then straight
// back to the hand (130ms). About 400ms in all.
async function shakeBack(w, { card, at }) {
  const jiggle = (x) => `translate(${x}px, 0) ${at(0.4)}`;
  await card.animate(
    [0, -12, 10, -6, 0].map((x) => ({ transform: jiggle(x) })),
    { duration: 160, fill: "forwards" }).finished;
  // The slot heads home while the card unwinds its lunge, in one movement.
  w.style.transition = "transform 130ms ease-out";
  S.active = null;
  render();
  card.getAnimations().forEach((a) => a.cancel());
  await card.animate([{ transform: at(0.4) }, { transform: at(0) }],
    { duration: 130, easing: "ease-out" }).finished;
  w.style.transition = "";
  w.classList.remove("flying");
}

// Move the card to the middle (if it isn't there already) and wait for it.
async function toCentre(slot) {
  const already = S.active === slot;
  S.active = slot;
  render();
  if (!already) await sleep(200);
}

// A card that can't even be aimed: lunge, shake, back.
async function fizzle(slot) {
  S.busy = true;
  S.picking = null;
  const w = $("hand").querySelector(`[data-slot="${slot}"]`);
  await toCentre(slot);
  await shakeBack(w, await lunge(w));
  S.busy = false;
  S.active = null;
  render();
}

// New things in You start in the goal and fly to their place, one after
// another, each landing with a small pop.
function flyIntoYou(names) {
  const from = $("goal").getBoundingClientRect();
  names.forEach((n, k) => {
    const chip = document.querySelector(`#you .chip[data-name="${CSS.escape(n)}"]`);
    if (!chip) return;
    const to = chip.getBoundingClientRect();
    const ghost = chip.cloneNode(true);
    ghost.classList.add("flyer");
    Object.assign(ghost.style, { left: `${to.left}px`, top: `${to.top}px`, width: `${to.width}px` });
    document.body.appendChild(ghost);
    chip.style.opacity = 0;
    const dx = from.left + from.width / 2 - (to.left + to.width / 2), dy = from.top + from.height / 2 - (to.top + to.height / 2);
    ghost.animate([
      { transform: `translate(${dx}px, ${dy}px) scale(1.6)`, opacity: 0 },
      { transform: `translate(${dx}px, ${dy}px) scale(1.6)`, opacity: 1, offset: 0.2 },
      { transform: "translate(0, 0) scale(1)", opacity: 1 },
    ], { duration: 650, delay: k * 220, easing: "cubic-bezier(.3,.7,.3,1)", fill: "both" }).finished.then(() => {
      ghost.remove();
      chip.style.opacity = "";
      chip.animate([{ transform: "scale(1.25)", boxShadow: "0 0 18px #ffcf5c" }, { transform: "scale(1)", boxShadow: "none" }], { duration: 350 });
    });
  });
}

// "Pick N": the value you chose drops into the goal.
function flyIntoGoal(label) {
  if (!label) return;
  const g = $("goal").getBoundingClientRect();
  const ghost = document.createElement("div");
  ghost.className = "flyer flyer-value";
  ghost.innerHTML = mathHTML(label, [], { tips: false });
  Object.assign(ghost.style, { left: `${g.left + g.width / 2}px`, top: `${g.top + g.height / 2}px` });
  document.body.appendChild(ghost);
  ghost.animate([
    { transform: "translate(-50%, -260%) scale(1.4)", opacity: 0 },
    { transform: "translate(-50%, -160%) scale(1.4)", opacity: 1, offset: 0.3 },
    { transform: "translate(-50%, -50%) scale(.6)", opacity: 0 },
  ], { duration: 700, easing: "ease-in", fill: "both" }).finished.then(() => ghost.remove());
}

// The value a "Pick N" option names: "N = max N₁ N₂" → "max N₁ N₂".
function choiceLabel(slot, move) {
  const label = CARDS[S.level.cards[slot]].options?.[move.option ?? 0];
  return label?.includes(" = ") ? label.split(" = ").slice(1).join(" = ") : label;
}

// A level's cards are dealt face down, then flip face up one after another.
// A level's cards are dealt: face down, from the deck — where the loading
// deck shuffled, or the middle of the screen — out to their places in the
// hand, one after another; then each turns face up.
function flipIn() {
  if (matchMedia("(prefers-reduced-motion: reduce)").matches) return;
  const deck = $("loader").classList.contains("hidden") ? null : $("loader").querySelector(".shuffle").getBoundingClientRect();
  const from = deck ? { x: deck.left + deck.width / 2, y: deck.top + deck.height / 2 } : { x: innerWidth / 2, y: innerHeight * .42 };
  const slots = [...$("hand").querySelectorAll(".card-slot")], n = slots.length;
  const FLY = 460, dealAt = (i) => 60 + i * 90;
  slots.forEach((w, i) => {
    const card = w.querySelector(".card");
    const back = Object.assign(document.createElement("div"), { className: "card-back" });
    w.appendChild(back);
    // (from the deck: the slot's centre now is where it lands)
    const r = w.getBoundingClientRect();
    const dx = from.x - (r.left + r.width / 2), dy = from.y - (r.top + r.height / 2);
    const deal = dealAt(i), total = deal + FLY;
    // In the deck: the next to go is on top (the first dealt, highest), and
    // the deck isn't frozen while it waits — as each card above it leaves,
    // it lifts a little and settles, as a deck does in a dealing hand.
    const lift = (n - 1 - i) * 1.3, z = String(300 - i);
    const rest = (t) => ({ offset: t / total, translate: `${dx}px ${dy - lift}px`, scale: ".62", rotate: "0deg", zIndex: z });
    const frames = [rest(0)];
    for (let j = 0; j < i; j++) {
      const t = dealAt(j), tilt = j % 2 ? .9 : -.9;
      frames.push({ ...rest(t), easing: "ease-out" },
        { offset: Math.min(t + 45, deal) / total, translate: `${dx}px ${dy - lift - 3.5}px`, scale: ".63", rotate: `${tilt}deg`, zIndex: z, easing: "ease-in-out" },
        rest(Math.min(t + 150, deal)));
    }
    frames.push({ ...rest(deal), easing: "cubic-bezier(.2, .8, .25, 1)" },
      { offset: 1, translate: "0 0", scale: "1", rotate: "0deg", zIndex: getComputedStyle(w).zIndex });
    // (offsets must not go backwards where a jolt was cut short by the deal)
    let last = 0;
    for (const f of frames) { f.offset = Math.max(last, f.offset); last = f.offset; }
    w.animate(frames, { duration: total, fill: "backwards" });
    // then it turns over: the back away (150 ms), the face in (150 ms)
    const at = deal + 460 + 40;
    back.animate([{ transform: "rotateY(0)" }, { transform: "rotateY(90deg)" }],
      { duration: 150, delay: at, easing: "ease-in", fill: "forwards" }).finished.then(() => back.remove());
    card.animate([{ transform: "rotateY(-90deg)" }, { transform: "rotateY(0)" }],
      { duration: 150, delay: at + 150, easing: "ease-out", fill: "backwards" });
  });
}

function hit() {
  $("enemy").animate(
    [{ transform: "translateX(0)" }, { transform: "translateX(14px)" }, { transform: "translateX(-10px)" }, { transform: "translateX(0)" }],
    { duration: 300 },
  );
  $("goal").animate([{ filter: "brightness(2.5)" }, { filter: "none" }], { duration: 400 });
}

async function undo() {
  if (S.busy || !S.played.length) return;
  S.picking = S.active = null;
  S.busy = true;
  S.played.pop();
  rawError = null;
  S.done = S.done.filter((d) => d.at < S.played.length);
  S.result = await check(moves());
  S.busy = false;
  render();
}

// ---------- input ----------

function select(i) {
  if (S.picking || S.busy || i === S.sel) return;
  S.sel = i;
  render();
}

document.addEventListener("keydown", (e) => {
  // (the quiz before a level, and the paw's tour, have the keys while they're up)
  if (Quiz.tourKey(e) || Quiz.key(e)) return;
  if (e.key === "Escape" && debugOpen()) { e.preventDefault(); return toggleDebug(false); }
  if (e.key === "Escape" && unpinLore()) return e.preventDefault();
  if (e.key === "Tab" && S.level?.imported) {
    e.preventDefault();
    return toggleRef();
  }
  if (e.key === "Escape" && !$("ref").classList.contains("hidden")) return toggleRef(false);
  // Typing in a card's box: keys are letters, not shortcuts (Enter plays it).
  if (e.target.closest?.("#leanInput")) return;
  if (e.target.closest?.("#pickEntry")) {
    if (e.key === "Escape") unstage();
    return;
  }
  if (!$("story").classList.contains("hidden")) {
    if (e.key === "Enter" || e.key === "Escape") { e.preventDefault(); $("story").classList.add("hidden"); }
    return;
  }
  if (!$("win").classList.contains("hidden")) {
    if (e.key === "Enter" && S.level.next) goToLevel(S.level.next);
    return;
  }
  const k = e.key.toLowerCase();
  const P = S.picking;
  if (!P && S.openFamily != null && (k === "escape" || k === "b" || k === "backspace")) { e.preventDefault(); return closePack(); }
  if (P) {
    aim.kbd = true;  // (the arrow follows the keys now, not the mouse)
    // Options are one per row: ↑/↓ (or ←/→) move between them.
    const n = P.choices?.length ?? 0;
    // (the keys take over from the mouse: what it rests on stops previewing)
    if (n && (k === "arrowup" || k === "arrowleft")) { P.idx = P.idx < 0 ? n - 1 : (P.idx + n - 1) % n; P.hover = P.aim = undefined; }
    else if (n && (k === "arrowdown" || k === "arrowright")) { P.idx = P.idx < 0 ? 0 : (P.idx + 1) % n; P.hover = P.aim = undefined; }
    else if (k === "enter" || k === "a" || k === " ") { e.preventDefault(); return commit(); }
    else if (k === "escape" || k === "b" || k === "backspace") S.picking = S.active = null;
    else return;
    e.preventDefault();
    return render();
  }
  // (Esc with nothing else to close: the debug screen)
  if (k === "escape") { e.preventDefault(); return toggleDebug(); }
  const n = hand().length;
  S.mouse = false;
  if (k === "arrowleft" || k === "l") select(S.sel < 0 ? n - 1 : (S.sel + n - 1) % n);
  else if (k === "arrowright" || k === "r") select(S.sel < 0 ? 0 : (S.sel + 1) % n);
  else if (k === "enter" || k === "a" || k === " ") stage();
  else if (k === "b" || k === "backspace") undo();
  else if (k === "x") inspect();
  else return;
  e.preventDefault();
});

// The focused card leans towards the mouse, a sheen sliding across it the
// other way, like light on a tilting card (as the home page's cards do).
const stillCards = matchMedia("(prefers-reduced-motion: reduce)").matches;
addEventListener("pointermove", (e) => {
  if (stillCards) return;
  const w = $("hand").querySelector(".card-slot.selected:not(.aiming):not(.centred)");
  $("hand").querySelectorAll(".card-slot.tilted").forEach((x) => { if (x !== w) { x.classList.remove("tilted"); x.style.removeProperty("--rx"); x.style.removeProperty("--ry"); } });
  if (!w || !e.target.closest?.("#hand")) return w?.classList.remove("tilted");
  const r = w.querySelector(".card").getBoundingClientRect();
  const x = Math.min(1, Math.max(0, (e.clientX - r.left) / r.width)), y = Math.min(1, Math.max(0, (e.clientY - r.top) / r.height));
  w.classList.add("tilted");
  w.style.setProperty("--ry", `${(x - .5) * 14}deg`);
  w.style.setProperty("--rx", `${(.5 - y) * 10}deg`);
  w.style.setProperty("--sx", `${(1 - x) * 100}%`);
  w.style.setProperty("--sy", `${(1 - y) * 100}%`);
}, { passive: true });

// Hovering a card focuses it; anywhere else, nothing is focused.
document.addEventListener("mouseover", (e) => {
  S.mouse = true;
  // (the mouse going over to read the focused card's panel keeps it focused)
  if (e.target.closest?.("#left") || cardDrag?.on) return;
  const w = e.target.closest(".hit");
  select(w ? +w.dataset.i : -1);
});
$("hand").addEventListener("click", (e) => {
  // Clicking the card in the middle plays it. (Raised where it lies, on a
  // small screen, it's under the next card's place to click: its own box
  // decides.)
  const up = pickedCard()?.getBoundingClientRect();
  if (S.picking && (e.target.closest(".card-slot.centred") || (up && distTo(up, e.clientX, e.clientY) === 0))) return commit();
  const w = e.target.closest(".hit");
  if (!w || S.busy) return;
  // Clicking a card in the hand picks it up (swapping for one already up).
  S.picking = S.active = null;
  stage(+w.dataset.i);
});
// Options: clicking one plays the card with it, straight away — unless the
// box for typing is open, when it fills the box instead.
$("pickOptions").addEventListener("click", (e) => {
  if (e.target.closest(".pick-more") && S.picking) { S.picking.showAll = true; render(); return; }
  const b = e.target.closest(".pick-opt, .pick-where button");
  if (!b || S.busy) return;
  const P = S.picking;
  // (a rule that fits in several places waits for the place: the At: row)
  const c = P.choices[+b.dataset.i];
  const cur = P.choices[P.idx];
  const places = c.tag ? P.choices.filter((x) => x.tag === c.tag) : [c];
  P.idx = b.matches(".pick-opt") && places.length > 1
    ? P.choices.indexOf(places.find((x) => x.at === cur?.at) ?? places[0]) : +b.dataset.i;
  P.hover = undefined;
  // With the box open, an option is a way to fill it in: its text goes in
  // the box, to edit or play — it isn't played.
  const typed = P.choices[P.idx]?.move?.args;
  if (entryShown() && typed !== undefined) {
    const inp = $("entryInput");
    inp.value = typed;
    P.idx = -1;  // (what's in the box is what plays, edited or not)
    inp.placeholder = inp.dataset.placeholder ?? "";
    render();
    inp.focus();
    inp.setSelectionRange(typed.length, typed.length);
    return;
  }
  if (b.matches(".pick-opt") && places.length > 1) return render();
  commit();
});
const entryShown = () => !$("pickEntry").classList.contains("hidden");
// Hovering an option previews it in the goal (without choosing it) — and,
// with the box open, shows in the box how you'd type it.
$("pickOptions").addEventListener("mouseover", (e) => {
  const b = e.target.closest(".pick-opt, .pick-where button");
  const i = b ? +b.dataset.i : undefined;
  if (S.picking && entryShown()) {
    const inp = $("entryInput"), typed = i !== undefined && S.picking.choices?.[i]?.move?.args;
    inp.placeholder = typed || (inp.dataset.placeholder ?? "");
  }
  // (and it's aimed at: see aiming)
});
$("pickOptions").addEventListener("mouseleave", () => {
  $("entryInput").placeholder = $("entryInput").dataset.placeholder ?? "";
});
// The option aimed at (P.hover), previewed on the board — and lit in the
// list, as if hovered (P.aim) — redrawn only when it changes.
function setHover(i, lit = false) {
  const P = S.picking;
  if (!P || (P.hover === i && (!lit || P.aim === i))) return;
  P.hover = i;
  if (lit) P.aim = i;
  render();
}
// A tip (see TIPS in cards.js): what it means; then under one "Examples"
// heading, each example indented — the maths, and just under it the same in
// words (⟦maths⟧ in yellow) — with a little space between examples.
function tipHTML(tip) {
  // (∂_z: a subscript, as the board draws ∂ₓ — Unicode has no subscript z)
  const sub = (s) => s.replace(/(?<=\S)_([A-Za-z0-9])/g, '<sub class="tip-sub">$1</sub>');
  // (the board's faint [ ] round what ∇·, ∇×, ∇ act on, faint here too)
  const opbr = (h) => h.replace(/(∇[·×]?)\[(.*?)\](?=\(|$| )/g, '$1<span class="opbr">[</span>$2<span class="opbr">]</span>');
  const maths = (s) => sub(esc(s)).replace(/⟦([^⟧]*)⟧/g, (_, m) => `<span class="tip-math">${opbr(m)}</span>`);
  const plain = (s) => s.replace(/‹([^›]*)›/g, '<span class="tip-plain">$1</span>');
  const [meaning, ...examples] = tip.split(/\nExample: /);
  let html = `<div class="tip-meaning">${maths(meaning)}</div>`;
  if (!examples.length) return html;
  html += `<div class="tip-head">${examples.length > 1 ? "Examples" : "Example"}</div>`;
  for (const ex of examples) {
    const [example, ...words] = ex.split("\n");
    html += `<div class="tip-example"><div class="tip-math">${opbr(plain(sub(esc(example))))}</div>`
      + (words.length ? `<div class="tip-words">${maths(words.join("\n"))}</div>` : "") + `</div>`;
  }
  return html;
}

// Hover help: anything with a data-tip (∀, ε, lim, …) explains itself.
const tipEl = Object.assign(document.createElement("div"), { id: "tip", hidden: true });
document.body.appendChild(tipEl);
// A variable's or number's tip only says its type (x : ℝ): where Lean's
// table is to hand — the goal, the facts — the brace underneath says that
// instead, as it does for every other piece, so it's not said twice.
const typeTipOnly = (t) => !!t && (t.classList.contains("var") || /^\d/.test(t.textContent)) && !t.dataset.tip.includes("\n");
const bracedHere = (t) => !!tableAt(t)?.table?.pieces;
// A tip (what ∧ means, with examples; a definition's docs; x : ℝ) is told
// in the left column, where the story is, while it's hovered — not over the
// maths. (With a card picked up too: its help comes back when the mouse
// leaves. Only with no left column, a small screen, does it float.)
let loreFor = null, loreAway = 0;
const loreHere = (t) => $("lore") && !t.closest("#left, .table, .win") && $("left").getBoundingClientRect().width > 0;
function showLore(t) {
  clearTimeout(loreAway);
  if (loreFor === t) return;
  loreFor = t;
  const def = t.classList.contains("def");
  const name = def ? t.dataset.def : (t.dataset.sym ?? t.dataset.g ?? t.closest(".bigint, .bigsum")?.querySelector(".int-sym, .sum-sym")?.textContent ?? t.textContent).trim();
  // (a definition's name always — squareCirculation is long; a symbol's only
  // when it is one, not a whole stretch of maths)
  $("loreName").textContent = def || name.length <= 14 ? name : "";
  // (∇·, ∇×, ∇: they take a function and give one back)
  const builtin = !def && name in BUILTIN_SIGS;
  $("loreKind").textContent = def ? "Definition" : t.classList.contains("nabla") ? "Function operator" : builtin ? "Function" : "What it means";
  // (a symbol drawn for one of the game's definitions — ∇· for divergence —
  // and the game's own words on it after)
  const own = !def && t.parentElement?.closest(".def");
  // (with the operator's signature, as a definition's: what it takes, what it gives)
  // (a definition's docs are the game's Markdown: read as such, its headings folded)
  const docHTML = (md) => sectioned(withTips(proseHTML(md)));
  $("loreHelp").innerHTML = (def ? signature(t.dataset.def) : own ? signature(own.dataset.def, true) : builtin ? signature(name) : "") + (def ? plainFirst(t.dataset.def) + docHTML(t.dataset.tip) : tipHTML(t.dataset.tip)) + (def ? unfolding(t.dataset.def) : "")
    + (own ? `<div class="tip-head">In this game: ${esc(own.dataset.def)}</div><div class="tip-meaning">${docHTML(own.dataset.tip)}</div>` : "");
  $("lore").classList.remove("hidden");
  $("left").classList.add("lore-on");
  $("left").scrollTop = 0;
}
// A definition's signature, as you'd use it — the name, what it takes, what
// it gives: squareCirculation (F : Field) : ℝ. Only what's passed: Lean's
// implicit {α : Type} and instance [Field K] arguments left out; the game's
// names as it shows them (Field, not VectorCalculus.Field; Vec as ℝ³).
// unfold: the game's own names for function types spelt out — Field as
// ℝ³ → ℝ³ — so it's plain a function is what's taken (∇·, ∇×, ∇).
// (functions built into Lean or the game's numbers, not definitions of the
// game's own — succ is how ℕ is made — have theirs written here)
const BUILTIN_SIGS = { succ: "(n : ℕ) : ℕ", Nonempty: "(α : Type) : Prop" };
function signature(name, unfold = false) {
  const s = sigText(name, unfold) || BUILTIN_SIGS[name] || "";
  return s ? `<div class="lore-sig">${prettyGlyphs(mathHTML(`${name} ${s}`, [], { tips: false }))}</div>` : "";
}
// (its text: (F : ℝ³ → ℝ³) (p : ℝ³) : ℝ)
function sigText(name, unfold = false) {
  const sig = defDocs.get(name)?.sig;
  if (!sig) return "";
  let s = sig;
  if (unfold) for (const [n, t] of Object.entries(S.level.function_types ?? {})) {
    const re = new RegExp(`(?<![\\w.])(?:\\w+\\.)*${reEsc(n)}(?![\\w.'])`, "g");
    s = s.replace(re, (m, at, all) => (all.slice(at - 2, at) === ": " && all[at + m.length] === ")" ? t : `(${t})`));
  }
  for (let old; old !== s;) { old = s; s = s.replace(/^\s*(?:\{[^{}]*\}|\[[^\[\]]*\]|⦃[^⦃⦄]*⦄)\s*/, ""); }
  return niceType(shortNames(s).replace(/^:\s*/, ": "));
}
// (the game's names as it shows them: Field, not VectorCalculus.Field)
function shortNames(s) {
  for (const [full, d] of defDocs) if (d.name !== full && full.includes(".")) s = s.split(full).join(d.name);
  return s;
}
// What a definition unfolds to — its defining equation, from Lean:
// patch u v = (u, v, 0) — drawn as the board draws maths.
function unfolding(name) {
  const eq = shortNames(defDocs.get(name)?.unfolds ?? "");
  if (!eq) return "";
  return `<div class="tip-head">Unfolds to</div><div class="lore-eq">${prettyGlyphs(mathHTML(eq, [], { tips: false }))}</div>`;
}
// (a definition said plainly, where we have it, before the game's own words)
function plainFirst(name) {
  const plain = defDocs.get(name)?.plain;
  return plain ? `${tipHTML(plain)}<div class="tip-head">The game's definition</div>` : "";
}
function hideLore() {
  if (!loreFor) return;
  clearTimeout(loreAway);
  // (a moment: from one symbol to the next, the story doesn't flash back
  // between; and with one pinned, its help comes back, not the story)
  loreAway = setTimeout(() => {
    loreFor = null;
    if (lorePinned) return showLore(lorePinned);
    $("lore").classList.add("hidden"); $("left").classList.remove("lore-on"); $("left").scrollTop = 0;
  }, 220);
}
// Clicked, a symbol's help stays (pinned), so it can be scrolled and read
// with the mouse away; "← Story", Esc, clicking it again or anywhere but the
// left column puts it away.
let lorePinned = null;
function pinLore(t) {
  lorePinned?.classList.remove("lore-pinned");
  lorePinned = t;
  t.classList.add("lore-pinned");
  $("loreBack").classList.remove("hidden");
  loreFor = null;
  showLore(t);
}
function unpinLore() {
  if (!lorePinned) return false;
  lorePinned.classList.remove("lore-pinned");
  lorePinned = null;
  $("loreBack").classList.add("hidden");
  clearTimeout(loreAway);
  loreFor = null;
  $("lore").classList.add("hidden"); $("left").classList.remove("lore-on"); $("left").scrollTop = 0;
  return true;
}
$("loreBack").onclick = unpinLore;
document.addEventListener("click", (e) => {
  if (!lorePinned && S.picking) return;
  const t = e.target.closest?.("[data-tip]");
  if (t && !S.picking && loreHere(t)) return t === lorePinned ? unpinLore() : pinLore(t);
  if (!clickedIn(e, "#left")) unpinLore();
});
// The mouse wheel over a symbol whose help is showing scrolls that help —
// unless what the symbol's in can scroll that way itself (a long goal, the
// column): that scrolls, as it would anyway.
const canScroll = (el, dx, dy) => {
  for (; el && el !== document.documentElement; el = el.parentElement) {
    const cs = getComputedStyle(el);
    if (dy && /auto|scroll/.test(cs.overflowY) && (dy < 0 ? el.scrollTop > 0 : el.scrollTop + el.clientHeight < el.scrollHeight - 1)) return true;
    if (dx && /auto|scroll/.test(cs.overflowX) && (dx < 0 ? el.scrollLeft > 0 : el.scrollLeft + el.clientWidth < el.scrollWidth - 1)) return true;
  }
  return false;
};
addEventListener("wheel", (e) => {
  const t = e.target.closest?.("[data-tip]");
  if (!t || !loreFor || $("lore").classList.contains("hidden") || !loreHere(t) || e.ctrlKey) return;
  if (canScroll(t, e.deltaX, e.deltaY) || !e.deltaY) return;
  e.preventDefault();
  $("left").scrollTop += e.deltaY;
}, { passive: false });
document.addEventListener("mouseover", (e) => {
  const t = e.target.closest("[data-tip]");
  // (nor tips over the goal, or a fact the card can use, while a card is
  // picked up: they're for choosing what it acts on)
  if (!t || (S.picking && t.closest("#goal, .chip.usable")) || (typeTipOnly(t) && bracedHere(t))) { tipEl.hidden = true; hideLore(); return; }
  if (loreHere(t)) { tipEl.hidden = true; showLore(t); return; }
  hideLore();
  tipEl.innerHTML = tipHTML(t.dataset.tip);
  tipEl.hidden = false;
  const r = t.getBoundingClientRect();
  // (centred on its own width: a short tip, x : ℝ, is narrow)
  const w = tipEl.getBoundingClientRect().width;
  tipEl.style.left = `${Math.max(10, Math.min(innerWidth - w - 10, r.left + r.width / 2 - w / 2))}px`;
  tipEl.anchor = r;
  placeTip();
});
// Under its symbol — and under the brace and its type too, when the piece
// round the symbol is lit — or, with no room below, above the symbol.
function placeTip(below = 0) {
  const r = tipEl.anchor;
  if (!r || tipEl.hidden) return;
  const h = tipEl.getBoundingClientRect().height, top = Math.max(r.bottom + 10, below + 8);
  tipEl.style.top = `${top + h > innerHeight - 10 ? r.top - h - 10 : top}px`;
}

// Hovering a goal or an assumption lights up the piece of it under the
// mouse — the smallest whole part, as Lean's infoview does: over the first
// + of a + b + c that's a + b, over the second all of it — so you can see
// how Lean groups it. A tip says the piece's type (a + b : ℕ). The pieces
// and their places come from Lean (game_goals, lean/GameGoals.lean); the
// highlight is a CSS highlight, so nothing on the page moves.
const subtermMark = typeof Highlight === "function" ? new Highlight() : null;
if (subtermMark) CSS.highlights.set("subterm", subtermMark);
// Lean's table for what's under the mouse: the element and its pieces.
function tableAt(target) {
  const g = S.result?.solved ? null : S.result?.goals?.[0];
  if (!g) return null;
  const goal = target.closest("#goal, #bigGoal");
  if (goal) return { el: goal, table: g.table?.target };
  const next = target.closest(".next-goal[data-goal]");
  if (next) return { el: next.querySelector(".goal-box"), table: S.result.goals[+next.dataset.goal - 1]?.table?.target };
  const stmt = target.closest(".chip[data-name] > .stmt");
  if (stmt) return { el: stmt, table: g.table?.hyps?.[stmt.parentElement.dataset.name] };
  return null;
}

// (on the big card, the piece lit is the one a click puts in the box)
let litPiece = null;
// The piece lit is marked as a book would: a brace under it — one per line
// it spans — with its type set beneath (x + 1 : ℝ), and nothing boxed in.
// It glides from piece to piece as the mouse moves. (A CSS highlight can
// only colour text.)
const lenses = [];
const lensType = document.body.appendChild(Object.assign(document.createElement("div"), { className: "lens-type" }));
const LENS_TYPE_PX = 20;
function showLens(range, type = "", drawn = []) {
  clearTimeout(lensAway); lensAway = 0;
  // (the range's boxes — and the symbols drawn for its hidden text: ∂ₓ, ∫ —
  // merged a line at a time)
  // (a box joins the line its middle is in, not one it merely overlaps: on a
  // wrapped goal a fraction reaches up into the line above. The tallest
  // boxes, whole fractions and text, make the lines; an exponent or a
  // fraction's top, whose middle is off the line's, then finds its own.)
  const lines = [];
  const boxes = [...range.getClientRects(), ...drawn.flatMap((d) => [...d.getClientRects()])].filter((b) => b.width);
  for (const b of boxes.sort((p, q) => (q.bottom - q.top) - (p.bottom - p.top))) {
    const mid = (b.top + b.bottom) / 2;
    const l = lines.find((x) => x.top <= mid && mid <= x.bottom);
    if (l) { l.left = Math.min(l.left, b.left); l.right = Math.max(l.right, b.right); l.top = Math.min(l.top, b.top); l.bottom = Math.max(l.bottom, b.bottom); }
    else lines.push({ left: b.left, right: b.right, top: b.top, bottom: b.bottom });
  }
  lines.sort((p, q) => p.top - q.top);
  // (the brace sits a little under the letters, scaled to their size: a
  // touch inside the bottom of their box, which leaves room below descenders)
  const size = parseFloat(getComputedStyle(range.startContainer.parentElement).fontSize) || 20;
  while (lenses.length < lines.length) lenses.push(document.body.appendChild(Object.assign(document.createElement("div"), { className: "lens" })));
  const place = (el, on, box) => {
    // (appearing from nothing, it doesn't glide in from where it last was)
    if (on && !el.classList.contains("on")) { el.style.transition = "none"; Object.assign(el.style, box); void el.offsetWidth; el.style.transition = ""; }
    else if (on) Object.assign(el.style, box);
    el.classList.toggle("on", on);
  };
  const gap = -Math.round(size * 0.06) - 3, tall = Math.max(5, Math.round(size * 0.28)), line = (size > 24 ? 3 : 2) * 0.6;
  lenses.forEach((el, i) => {
    const b = lines[i];
    place(el, !!b, b && { left: `${b.left - 2}px`, top: `${b.bottom + gap}px`, width: `${b.right - b.left + 4}px`, height: `${tall}px`, borderWidth: `0 ${line}px ${line}px` });
  });
  const last = lines.at(-1);
  if (last && type && lensType.innerHTML !== type) lensType.innerHTML = type;
  // (where the brace — and its type — end: a symbol's tip goes below that)
  // (the type's one size, whatever the size of what's hovered)
  const typePx = LENS_TYPE_PX;
  const ends = last ? last.bottom + gap + tall + (type ? 0.9 * typePx : 0) : 0;
  lensType.style.fontSize = `${typePx}px`;
  const w = lensType.offsetWidth;
  if (!tipEl.dataset.subterm) placeTip(ends);
  place(lensType, !!(last && type), last && { left: `${Math.max(6, Math.min(innerWidth - w - 6, (last.left + last.right) / 2 - w / 2))}px`, top: `${last.bottom + gap + tall - 0.6 * typePx + 2}px` });
}
// (put away only after a moment: crossing the space between two pieces, or
// a variable — which has its own tip — the brace glides on rather than
// vanishing and reappearing)
let lensAway = 0;
const hideLensNow = () => { clearTimeout(lensAway); lensAway = 0; [...lenses, lensType].forEach((el) => el.classList.remove("on")); };
const hideLens = () => { if (!lensAway) lensAway = setTimeout(hideLensNow, 160); };
addEventListener("scroll", hideLensNow, { capture: true, passive: true });

function clearSubterm() {
  litPiece = null;
  hideLens();
  subtermMark?.clear();
  if (tipEl.dataset.subterm) { tipEl.hidden = true; delete tipEl.dataset.subterm; }
}
// With a card picked up that acts on places in the goal (a rule: succ 0 → 1,
// 1 → succ 0), the goal itself chooses: hovering a place previews the option
// that acts there, as hovering the option does, and clicking it picks it.
// (Every option at the smallest place holding the character under the
// mouse: usually one, but a law can fit one piece two ways — add_assoc on
// (x + y) + (z + w), forwards or backwards.)
function goalChoicesAt(e) {
  const P = S.picking, g = goal();
  if (!P?.choices?.length || !g || S.busy) return [];
  const under = charUnder($("goal"), g.target, e);
  if (!under) return [];
  let best = [], size = Infinity;
  P.choices.forEach((ch, i) => {
    for (const [s0, e0] of ch.copies ? ch.copies.map((x) => x.span) : ch.span ? [ch.span] : ch.at ? [] : ch.spans ?? []) {
      if (!(s0 <= under.c && under.c < e0)) continue;
      if (e0 - s0 < size) { best = [i]; size = e0 - s0; } else if (e0 - s0 === size && !best.includes(i)) best.push(i);
    }
  });
  return best;
}
// (of those, the one chosen if it's there — flipped to by a click — else the first)
function goalChoiceAt(e) {
  const is = goalChoicesAt(e);
  return is.includes(S.picking?.idx) ? S.picking.idx : is[0] ?? -1;
}
// The other options at the same place as this one (a law either way round).
const samePlace = (P, c) => P.choices.filter((x) => x.span && c?.span && x.span[0] === c.span[0] && x.span[1] === c.span[1]);
// (hovering a place aims the arrow there: see aiming)
$("goal").addEventListener("click", (e) => {
  const P = S.picking, is = goalChoicesAt(e);
  if (!P || !is.length) return;
  // (picked here: not a click away, which would put the card back)
  e.stopPropagation();
  // A place it fits two ways: a click chooses it, the next flips it, as a
  // fact's does for rw; the card is then played by a click on it.
  if (is.length > 1) {
    const at = String(P.choices[is[0]].span), shown = goalChoiceAt(e);
    P.idx = P.placeClicked === at ? is[(is.indexOf(shown) + 1) % is.length] : shown;
    P.placeClicked = at;
    P.hover = undefined;
    aim.moved = true;
    aim.ev = e;
    render();
    return aimUpdate();
  }
  // (as clicking the option does: it plays the card)
  P.idx = is[0];
  P.hover = undefined;
  $("goal").classList.remove("aimable");
  commit();
});

// ---------- aiming ----------
// A card picked up that acts on something — a number (induction), a fact
// (rw, exact), a place in the goal (a rule), one of the choices under it —
// is aimed: an arrow from the card follows the mouse, and near something it
// can act on it snaps there (and stays, until something else is nearer or
// the mouse goes well away). The goal shows what that would do, the arrow
// says it, and a click plays it. With one thing to act on, or one chosen
// (a fact clicked: click it again to flip it), the arrow points there
// already, and a click on the card plays it. A click far from anything puts
// the card back. Keys move the arrow from one to the next.
const aim = { x: null, y: null, ev: null, kbd: false, touch: false, t: null, armed: false, board: false, moved: true, snap: null };
const AIM_SNAP = 80, AIM_KEEP = 130;
const tableOpen = () => !$("table").classList.contains("hidden");
const aimKey = (t) => (t ? `${t.kind}:${t.name ?? t.i}` : "");
const distTo = (r, x, y) => Math.hypot(Math.max(r.left - x, 0, x - r.right), Math.max(r.top - y, 0, y - r.bottom));
const pickedCard = () => S.picking && document.querySelector(`#hand .card-slot[data-slot="${S.picking.slot}"] .card`);

// What the card can act on, where each is on the page: the numbers and facts
// in You, the choices under the card, the places in the goal.
function aimTargets() {
  const P = S.picking, out = [];
  if (!P?.choices?.length) return out;
  const cur = P.choices[P.idx];
  for (const el of $("vars").querySelectorAll(".chip[data-name]")) {
    const i = P.choices.findIndex((c) => c.var === el.dataset.name);
    if (i >= 0) out.push({ kind: "var", i, el, name: el.dataset.name });
  }
  if (factMode(P)) for (const el of $("facts").querySelectorAll(".chip[data-name]")) {
    const name = el.dataset.name;
    // (the fact's chosen option if it's the one chosen — rw's direction — else its first)
    const c = cur?.fact === name ? cur : P.choices.find((x) => x.fact === name);
    if (c) out.push({ kind: "fact", i: P.choices.indexOf(c), el, name });
  }
  for (const el of $("aimBar").querySelectorAll(".pick-opt, .pick-where button")) out.push({ kind: "option", i: +el.dataset.i, el });
  // ("Type it instead" too: snapped to, it opens the box)
  const entry = $("entryOpen");
  if (!entry.classList.contains("hidden")) out.push({ kind: "entry", i: -2, name: "entry", el: entry });
  out.push(...placeRects());
  return out.map((t) => ({ ...t, r: t.r ?? t.el.getBoundingClientRect() })).filter((t) => t.r.width > 0);
}
// (the places in the goal: measured a few times a second, not every frame —
// lining the drawing up with Lean's text takes a moment)
let placeCache = { at: 0, P: null, list: [] };
function placeRects() {
  const P = S.picking, g = goal(), now = performance.now();
  if (!P || !g) return [];
  if (placeCache.P === P && now - placeCache.at < 200) return placeCache.list;
  const list = [];
  // (a law's place: its operator, where its dot is)
  const spans = P.choices.map((ch, i) => [i, ch.op ?? ch.span ?? (!ch.at && ch.spans?.[0])]).filter(([, sp]) => sp);
  drawnRanges($("goal"), g.target, spans.map(([, sp]) => sp)).forEach((r, k) => {
    const box = r?.getBoundingClientRect();
    if (box?.width) list.push({ kind: "place", i: spans[k][0], r: box });
  });
  placeCache = { at: now, P, list };
  return list;
}

// Where the arrow points, from where the mouse is: inside something, that;
// over the goal, the place under the mouse; else the nearest within reach —
// or the one it's on still, till the mouse is well away from it.
function snapFor(ts, e) {
  const { x, y } = aim;
  const card = pickedCard()?.getBoundingClientRect();
  if (card && distTo(card, x, y) === 0) return null;
  const area = (t) => t.r.width * t.r.height;
  const inside = ts.filter((t) => t.kind !== "place" && distTo(t.r, x, y) === 0).sort((a, b) => area(a) - area(b));
  if (inside.length) return inside[0];
  if (e?.target?.closest?.("#goal")) {
    const i = goalChoiceAt(e);
    if (i >= 0) return ts.find((t) => t.kind === "place" && t.i === i) ?? { kind: "place", i, r: $("goal").getBoundingClientRect() };
  }
  let best = null, bd = Infinity;
  // (of two in the same place — a law either way round — the one chosen)
  for (const t of ts) { const d = distTo(t.r, x, y); if (d < bd || (d === bd && t.i === S.picking?.idx)) { bd = d; best = t; } }
  const keep = aim.t && aim.armed && ts.find((t) => aimKey(t) === aimKey(aim.t));
  if (keep && bd > 0 && distTo(keep.r, x, y) < AIM_KEEP) return keep;
  return bd < AIM_SNAP ? best : null;
}

// Decide what the arrow points at (aim.t), and whether a click plays it
// (aim.armed); the board previews it.
function aimUpdate() {
  const P = S.picking;
  if (!P?.choices?.length || S.busy || tableOpen()) return aimSet(null, false);
  const ts = aimTargets();
  // (an arrow only for what's on the board: the choices under the card are
  // right by it, and just light up)
  aim.board = ts.some((t) => t.kind !== "option");
  const chosen = P.choices[P.idx];
  // (typing instead is never what it points at by itself: only when snapped to)
  const cs = ts.filter((t) => t.kind !== "entry");
  // (the board's own copy of a choice before the one under the card — a
  // place in the goal is also listed there)
  const order = [...cs.filter((t) => t.kind !== "option"), ...cs.filter((t) => t.kind === "option")];
  const ofChoice = chosen ? order.find((t) => t.i === P.idx || (chosen.fact && t.kind === "fact" && t.name === chosen.fact)) : null;
  // (one thing to act on — however many places show it)
  const one = new Set(cs.map((t) => (t.kind === "fact" ? `f:${t.name}` : t.i))).size === 1;
  const shown = one ? order[0] : ofChoice;
  if (aim.kbd || aim.touch || aim.x == null) return aimSet(ofChoice ?? shown ?? null, true);
  // (snapped afresh only when the mouse has moved: over the goal, finding
  // the place under it lines the drawing up with Lean's text)
  if (aim.moved) { aim.snap = snapFor(ts, aim.ev); aim.moved = false; }
  const s = aim.snap && ts.find((t) => aimKey(t) === aimKey(aim.snap));
  if (s) return aimSet(s, true);
  // (away from them all: still pointing at the one there is, or the one
  // chosen — played by a click on the card, not by one out here)
  const card = pickedCard()?.getBoundingClientRect();
  aimSet(shown ?? null, !!card && distTo(card, aim.x, aim.y) === 0);
}
function aimSet(t, armed) {
  const before = aimKey(aim.t);
  aim.t = t;
  aim.armed = !!t && armed;
  for (const el of document.querySelectorAll(".targeted")) if (el !== t?.el) el.classList.remove("targeted");
  t?.el?.classList.add("targeted");
  $("goal").classList.toggle("aimable", t?.kind === "place" && aim.armed);
  // (the board previews it — or, unaimed, what's chosen)
  if (before !== aimKey(t) && S.picking && !aim.kbd) setHover(t && t.kind !== "entry" && t.i !== S.picking.idx ? t.i : undefined, true);
}

// The question the arrow asks before it points at anything.
function aimQuestion(P, k) {
  if (P.choices.some((c) => c.var)) return "on which number?";
  if (factMode(P)) return P.choices.some((c) => !onBoard(c)) ? "with which fact or theorem?" : "with which fact?";
  return (k.pickTitle ?? "").replace(/^\w/, (c) => c.toLowerCase()) || "choose";
}
// What it says: the card, and what it would do there.
function aimText(P, t) {
  const k = CARDS[S.level.cards[P.slot]];
  const name = `<b class="aim-card">${esc(k.name)}</b>`;
  if (!t) return `${name} <span class="aim-ask">${esc(aimQuestion(P, k))}</span>`;
  if (t.kind === "entry") return `${name} <span class="aim-ask">type it in</span>`;
  const c = P.choices[t.i];
  // (a law: what each of its letters stands for there, coloured as its side)
  const binds = t.kind === "place" && c?.binds?.length
    ? c.binds.map((b) => `<span class="aim-bind">${mathHTML(b.v, [], { tips: false })} = <span class="${b.side != null ? `side-${b.side}` : ""}">${mathHTML(b.text, [], { tips: false })}</span></span>`).join(" ")
    : null;
  const what = binds ?? (t.kind === "var" ? `on ${mathHTML(t.name, [], { tips: false })}`
    : `${t.kind === "fact" || c?.tag ? `<span class="aim-fact">${esc(t.kind === "fact" ? t.name : c.tag)}</span> ` : ""}${c?.label && c.label !== c.tag ? mathHTML(c.label, [], { tips: false }) : ""}`);
  // (a fact with another way round: say how to get it)
  const flips = t.kind === "fact" && P.choices.filter((x) => x.fact === t.name && x.at === c?.at).length > 1;
  // (a place in the goal it fits two ways: the same)
  const turns = t.kind === "place" && samePlace(P, c).length > 1;
  return `${name} ${what}${flips ? `<span class="aim-hint">click ${esc(t.name)} to flip it</span>`
    : turns ? `<span class="aim-hint">${P.placeClicked === String(c.span) ? "click again for the other way, or the card to play it" : "click to choose, again for the other way"}</span>` : ""}`;
}

// The point on a box's edge in the direction of p (and pad beyond it).
function edgeToward(r, p, pad = 0) {
  const cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2, dx = p.x - cx, dy = p.y - cy;
  const len = Math.hypot(dx, dy);
  if (!len) return { x: cx, y: cy };
  const s = Math.min(dx ? r.width / 2 / Math.abs(dx) : Infinity, dy ? r.height / 2 / Math.abs(dy) : Infinity);
  return { x: cx + dx * s + (dx / len) * pad, y: cy + dy * s + (dy / len) * pad };
}

// Draw it: a curve from the card's edge to what it points at (or the mouse),
// bowing upwards, its head along the curve; what it says just above the
// card. Solid when a click would play it; dashed when not.
function aimDraw() {
  const P = S.picking, svg = $("aimArrow"), lab = $("aimLabel"), bar = $("aimBar");
  const cardEl = pickedCard();
  const off = !P || !cardEl || S.busy || tableOpen();
  // The bar under the card: choices not on the board, and typing instead.
  const barHas = !off && (!!$("pickTitle").textContent || !!$("pickOptions").children.length || !$("entryOpen").classList.contains("hidden"));
  bar.classList.toggle("hidden", !barHas);
  const cr = cardEl?.getBoundingClientRect();
  // (what's above the card: the label goes over the bar, when that's there too)
  let above = cr?.top;
  if (barHas) {
    const h = bar.offsetHeight, w = bar.offsetWidth;
    const under = cr.bottom + 14 + h < innerHeight - 8, top = under ? cr.bottom + 14 : Math.max(8, cr.top - h - 14);
    bar.style.left = `${Math.max(8, Math.min(innerWidth - w - 8, (cr.left + cr.right) / 2 - w / 2))}px`;
    bar.style.top = `${top}px`;
    if (!under) above = top;
  }
  if (off || !P.choices?.length || !aim.board || aim.t?.kind === "option") { svg.classList.add("hidden"); lab.classList.add("hidden"); return; }
  const edge = getComputedStyle(cardEl).getPropertyValue("--edge").trim() || "var(--gold)";
  svg.style.setProperty("--edge", edge);
  lab.style.setProperty("--edge", edge);
  const centre = { x: (cr.left + cr.right) / 2, y: (cr.top + cr.bottom) / 2 };
  const t = aim.t;
  // (at what it points at from below, when the card's below it — numbers sit
  // side by side, a b : ℕ, and a side would be its neighbour's)
  // A fact is pointed at by its name (ha), not the middle of what it says,
  // which the head would cover.
  const nameR = t?.kind === "fact" ? t.el.querySelector(".name")?.getBoundingClientRect() : null;
  const at = (r) => (centre.y > r.bottom ? { x: nameR ? (nameR.left + nameR.right) / 2 : (r.left + r.right) / 2, y: r.bottom + 5 } : edgeToward(r, centre, 5));
  const tip = t ? at(t.r) : !aim.kbd && !aim.touch && aim.x != null ? { x: aim.x, y: aim.y } : null;
  // (a chip pointed at from below is come at from below: the head points
  // straight up at it, rather than dropping onto what it says)
  const fromBelow = !!t && (t.kind === "fact" || t.kind === "var") && centre.y > t.r.bottom;
  setHTML(lab, aimText(P, t));
  lab.classList.remove("hidden");
  const placeLabel = (x, y) => {
    lab.style.left = `${Math.max(6, Math.min(innerWidth - lab.offsetWidth - 6, x))}px`;
    lab.style.top = `${Math.max(6, Math.min(innerHeight - lab.offsetHeight - 6, y))}px`;
  };
  // (the mouse on the card: no arrow, the question just above the card —
  // nor for a law's place: its dot, coloured sides and the label say where,
  // and an arrow would cross them and what it'd leave, under the goal)
  if (!tip || distTo(cr, tip.x, tip.y) === 0 || (t?.kind === "place" && P.choices[t.i]?.binds)) {
    svg.classList.add("hidden");
    placeLabel(centre.x - lab.offsetWidth / 2, above - lab.offsetHeight - 12);
    return;
  }
  const a = edgeToward(cr, tip, 2), b = tip;
  const len = Math.hypot(b.x - a.x, b.y - a.y);
  let nx = -(b.y - a.y) / len, ny = (b.x - a.x) / len;
  if (ny > 0) { nx = -nx; ny = -ny; }
  const bow = Math.min(len * 0.22, 110);
  const c = fromBelow ? { x: b.x, y: Math.max(a.y, b.y + 50) } : { x: (a.x + b.x) / 2 + nx * bow, y: (a.y + b.y) / 2 + ny * bow };
  // (the head points along the curve's end; the shaft stops at its base)
  const ul = Math.hypot(b.x - c.x, b.y - c.y) || 1, ux = (b.x - c.x) / ul, uy = (b.y - c.y) / ul;
  const L = Math.min(22, len / 2), W = 11;
  const base = { x: b.x - ux * L, y: b.y - uy * L };
  svg.querySelector(".aim-shaft").setAttribute("d", `M${a.x},${a.y} Q${c.x},${c.y} ${base.x},${base.y}`);
  svg.querySelector(".aim-head").setAttribute("d", `M${b.x},${b.y} L${base.x - uy * W},${base.y + ux * W} L${base.x + uy * W},${base.y - ux * W} Z`);
  svg.classList.remove("hidden");
  svg.classList.toggle("loose", !aim.armed);
  // (the label just above the card, wherever it points: never over what
  // it's pointing at, or what's near it)
  placeLabel(centre.x - lab.offsetWidth / 2, above - lab.offsetHeight - 12);
}

// Every frame while a card is up (cards fly, the goal redraws, the page
// scrolls): what it points at, and the drawing.
let aimFrame = 0;
function aimLoop() {
  aimFrame = 0;
  if (performance.now() - marksAt > 150) drawMarks();
  aimUpdate();
  aimDraw();
  if (S.picking) aimFrame = requestAnimationFrame(aimLoop);
  else aimSet(null, false);
}
function aimStart() { aim.moved = true; if (!aimFrame) aimFrame = requestAnimationFrame(aimLoop); }
addEventListener("pointermove", (e) => {
  aim.touch = e.pointerType === "touch";
  if (aim.touch) return;
  aim.x = e.clientX; aim.y = e.clientY; aim.ev = e;
  aim.kbd = false;
  aim.moved = true;
}, { passive: true });
addEventListener("pointerdown", (e) => { aim.touch = e.pointerType === "touch"; }, { passive: true });
// A click while it's aimed — anywhere but on the thing itself (which plays
// as clicking it does), another card, or the panels and buttons — plays it.
document.addEventListener("click", (e) => {
  if (!S.picking || S.busy || tableOpen()) return;
  // (aimed from where the click is: a quick move then a click comes before
  // the next frame has seen the move)
  if (!aim.touch && !aim.kbd) { aim.x = e.clientX; aim.y = e.clientY; aim.ev = e; aim.moved = true; aimUpdate(); }
  const P = S.picking, t = aim.t;
  if (!t || !aim.armed) return;
  if (t.el?.contains(e.target) || clickedIn(e, ".card-slot.centred, .hit, #left, #aimBar, #ref, #refBtn, header, nav, a, button, input, .ref-pop, #story, #win, #quiz, #tour")) return;
  // (a place in the goal it fits two ways: the goal's own click chooses,
  // then flips — see goalChoicesAt)
  if (t.kind === "place" && e.target.closest?.("#goal") && samePlace(P, P.choices[t.i]).length > 1) return;
  e.stopPropagation();
  e.preventDefault();
  if (t.kind === "option" || t.kind === "entry") return t.el.click();
  P.idx = t.i;
  P.hover = undefined;
  commit();
}, true);
// (clicked with nothing aimed at: the question shakes)
function aimNudge() {
  if (matchMedia("(prefers-reduced-motion: reduce)").matches) return;
  $("aimLabel").animate([{ transform: "none" }, { transform: "translateX(7px)" }, { transform: "translateX(-5px)" }, { transform: "none" }], { duration: 260 });
}

// Which of `text`'s characters (by code point, as Lean counts) the mouse is
// over, in `el`, which draws that text: { c, at } — at from lineUp — or null.
function charUnder(el, text, e) {
  const at = lineUp(el, text);
  const pos = document.caretPositionFromPoint?.(e.clientX, e.clientY)
    ?? ((r) => r && { offsetNode: r.startContainer, offset: r.startOffset })(document.caretRangeFromPoint?.(e.clientX, e.clientY));
  if (!at || !pos) return null;
  // (the one whose box holds the mouse)
  const inBox = ([n, k, , len]) => {
    const r = document.createRange();
    r.setStart(n, k); r.setEnd(n, k + (len ?? 1));
    return [...r.getClientRects()].some((b) => e.clientX >= b.left && e.clientX <= b.right && e.clientY >= b.top && e.clientY <= b.bottom);
  };
  // (over a symbol drawn by CSS — lim, Σ's = 0 — it has no text: the first
  // of Lean's characters after it stands for it)
  const drawn = e.target.closest?.(".glyph");
  const c = drawn ? at.findIndex((p) => drawn.compareDocumentPosition(p[0]) & Node.DOCUMENT_POSITION_FOLLOWING)
    : at.findIndex((p) => p[0] === pos.offsetNode && (p[1] === pos.offset || p[1] === pos.offset - 1) && inBox(p));
  return c < 0 || /\s/.test([...text][c]) ? null : { c, at };
}
document.addEventListener("mousemove", (e) => {
  if (!subtermMark) return;
  // (not while a card is picked up: the goal is then for choosing where)
  const onBig = !!e.target.closest?.(".big-board");
  if (S.picking && !onBig) return clearSubterm();
  const hit = tableAt(e.target);
  if (!hit?.table?.pieces || !hit.el) return clearSubterm();
  const text = hit.table.text, under = charUnder(hit.el, text, e);
  if (!under) return clearSubterm();
  const { c, at } = under;
  // (the smallest piece with something showing: not SeqLim's hidden name alone)
  const shows = (p) => at.slice(p.s, p.e).some(([n]) => !n.parentElement?.closest(".pw-hide"));
  let best = null;
  for (const p of hit.table.pieces) if (p.s <= c && c < p.e && shows(p) && (!best || p.e - p.s < best.e - best.s)) best = p;
  if (!best) return clearSubterm();
  // (q₀ — Lean's q 0 — is one thing: its tip says what, the brace under all of it its type)
  const comp = e.target.closest?.(".compof");
  if (comp) {
    const inIt = at.map((p, i) => comp.contains(p[0]) ? i : -1).filter((i) => i >= 0);
    const lo = Math.min(...inIt), hi = Math.max(...inIt);
    best = hit.table.pieces.filter((p) => p.s <= lo && hi < p.e).reduce((a, p) => (!a || p.e - p.s < a.e - a.s ? p : a), null) ?? best;
  }
  // (widened over brackets drawn but not Lean's, till they balance: on our
  // own levels Lean's x + 1 + (x + 1) is drawn (x + 1) + (x + 1))
  const ch = (i) => at.chars[i][0].data[at.chars[i][1]];
  let i0 = at[best.s][2], i1 = at[best.e - 1][2], depth = 0, low = 0;
  for (let i = i0; i <= i1; i++) { depth += ch(i) === "(" ? 1 : ch(i) === ")" ? -1 : 0; low = Math.min(low, depth); }
  for (let need = -low; need > 0 && i0 > 0;) { i0--; if (ch(i0) === "(") need--; else if (!/\s/.test(ch(i0))) { i0++; break; } }
  for (let need = depth - low; need > 0 && i1 < at.chars.length - 1;) { i1++; if (ch(i1) === ")") need--; else if (!/\s/.test(ch(i1))) { i1--; break; } }
  while (/\s/.test(ch(i0)) && i0 < i1) i0++;
  while (/\s/.test(ch(i1)) && i1 > i0) i1--;
  const r = document.createRange();
  r.setStart(at.chars[i0][0], at.chars[i0][1]); r.setEnd(at.chars[i1][0], at.chars[i1][1] + at.chars[i1][3]);
  subtermMark.clear();
  subtermMark.add(r);
  litPiece = onBig ? [...text].slice(best.s, best.e).join("") : null;
  // Under it, its type (: ℝ) — a variable's too — unless what's under the
  // mouse explains itself in a tip just there (ε), or the piece is the whole
  // line. (A symbol whose tip is told in the left column — ∇, ↦, ![, = —
  // has the type of what it makes under it, the whole line's too: Prop.)
  const tipped = e.target.closest("[data-tip]");
  const aside = !!tipped && loreHere(tipped);
  const own = (tipped && !typeTipOnly(tipped) && !comp && !aside) || !best.type;
  const type = S.level.imported ? best.type : display(best.type);
  if (tipEl.dataset.subterm) { tipEl.hidden = true; delete tipEl.dataset.subterm; }
  // (symbols drawn in place of Lean's text — ∂ₓ for partialDeriv, ∫'s bounds —
  // belong to the piece whose characters they stand for: the next of Lean's
  // characters after them)
  // (a closing bracket drawn — f(x)'s ) — the piece before it: the last of
  // Lean's characters before it)
  const drawn = [...hit.el.querySelectorAll(".glyph")].filter((gl) => {
    let i = at.findIndex((p) => gl.compareDocumentPosition(p[0]) & Node.DOCUMENT_POSITION_FOLLOWING);
    if (i < 0) i = at.length;
    if (/^[)\]]/.test(gl.dataset.g ?? "")) i--;
    return i >= best.s && i < best.e;
  });
  showLens(r, own ? "" : `<span class="colon">:</span> ${prettyGlyphs(mathHTML(niceType(type), [], { tips: false }))}`, drawn);
});
document.addEventListener("mouseleave", clearSubterm);

// Clicking anywhere other than the card in the middle, its panel, or another
// card puts the picked-up card back.
// (The path is taken as it was at the click: choosing an option redraws the
// list, so by now the clicked button may no longer be in the page.)
// (Did a click land in any of these?)
const clickedIn = (e, sel) => e.composedPath().some((el) => el.matches?.(sel));
// (in the card holder: while a card is on its way there, growing as it
// comes from the hand, a quick second click shouldn't miss it)
function inSpot(e) {
  const spot = $("playSpot");
  if (!spot?.classList.contains("shown") || clickedIn(e, "#hand, #pick, #aimBar, button, a")) return false;
  const r = spot.getBoundingClientRect();
  return e.clientX >= r.left && e.clientX <= r.right && e.clientY >= r.top && e.clientY <= r.bottom;
}
document.addEventListener("click", (e) => {
  if (S.picking && !S.busy && inSpot(e)) return commit();
  // (Containers, not the clicked element: it may have been rebuilt — e.g. a
  // fact that starts glowing — and so no longer be inside anything.)
  const inside = clickedIn(e, ".card-slot.centred, #pick, #aimBar, #table, .hit, #facts, #vars, #ref, #refBtn");
  // (a card picked up stays: a click elsewhere only nudges it, a reminder
  // it's waiting. It goes back by being dragged to the hand, or Esc; another
  // card clicked takes its place.)
  if (S.picking && !S.busy && !inside) nudgeCard();
  else if (!S.picking && !S.busy && !inside) closePack();
});
function nudgeCard() {
  const w = pickedCard();
  if (!w) return;
  w.classList.remove("nudge");
  void w.offsetWidth;
  w.classList.add("nudge");
}

// ---------- dragging cards ----------
// A card dragged from the hand up to the middle is picked up, as a click
// picks it up; the card in the middle dragged back down to the hand is put
// back. (Short of where it's going, it slides back where it was.)
let cardDrag = null, dragEnded = false;
// The click a drag's release makes isn't one. (It comes straight after, if
// at all — so not swallowing a later, real one.)
function endedDrag() {
  dragEnded = true;
  setTimeout(() => { dragEnded = false; });
}
// (the top of the fan, where the cards rest)
const handTop = () => Math.min(...[...$("hand").querySelectorAll(".card-slot:not(.centred)")].map((x) => restRect(x).top), innerHeight - 120);
$("hand").addEventListener("pointerdown", (e) => {
  dragEnded = false;
  if (e.button !== 0 || S.busy || S.result?.solved) return;
  const up = e.target.closest(".card-slot.centred"), hit = !up && e.target.closest(".hit");
  const el = up || (hit && $("hand").querySelector(`.card-slot[data-i="${hit.dataset.i}"]`));
  if (!el || el.classList.contains("piled")) return;
  cardDrag = { el, i: +el.dataset.i, back: !!up, x0: e.clientX, y0: e.clientY, on: false, id: e.pointerId };
});
addEventListener("pointermove", (e) => {
  const d = cardDrag;
  if (!d || e.pointerId !== d.id) return;
  if (!d.on) {
    if (Math.hypot(e.clientX - d.x0, e.clientY - d.y0) < 8) return;
    d.on = true;
    // (held where it was taken: the card's middle, from where it's drawn now)
    const r = d.el.querySelector(".card").getBoundingClientRect(), box = d.el.offsetParent.getBoundingClientRect();
    d.base = { x: box.left + d.el.offsetLeft + d.el.offsetWidth / 2, y: box.top + d.el.offsetTop + d.el.offsetHeight / 2 };
    d.grab = { x: d.x0 - (r.left + r.width / 2), y: d.y0 - (r.top + r.height / 2) };
    d.el.classList.add("dragging");
    document.body.classList.add("card-dragging");
    tipEl.hidden = true;
  }
  d.el.style.setProperty("--dx", `${e.clientX - d.grab.x - d.base.x}px`);
  d.el.style.setProperty("--dy", `${e.clientY - d.grab.y - d.base.y}px`);
  // (lit when letting go here would put it there)
  d.el.classList.toggle("will-drop", d.back ? e.clientY > handTop() : e.clientY < handTop() - 20);
});
function endCardDrag(e, cancel = false) {
  const d = cardDrag;
  if (!d || e.pointerId !== d.id) return;
  cardDrag = null;
  if (!d.on) return;
  const drop = !cancel && d.el.classList.contains("will-drop");
  d.el.classList.remove("dragging", "will-drop");
  document.body.classList.remove("card-dragging");
  endedDrag();
  if (!drop) return;
  if (d.back) return unstage();
  S.picking = S.active = null;
  stage(d.i);
}
addEventListener("pointerup", (e) => endCardDrag(e));
addEventListener("pointercancel", (e) => endCardDrag(e, true));
// ---------- dragging facts ----------
// A fact (or a variable) dragged onto another fact, or onto the goal, plays
// what that means — with whichever card in the hand does it. What it's
// dropped on is what changes:
//   f : A → B onto a : A        apply f at a     (a becomes B)
//   a : A onto f : A → B        specialize f a   (f becomes B)
//   h : x = y onto a fact       rw [h] at it
//   x onto h : ∀ n, P n         specialize h x
//   a fact onto the goal        exact, apply (it ends in the goal), rw
//   ¬P and P, either way        contradiction
// Where it could go lights up as it's dragged; with more than one move
// there, a little menu asks which.
const RW_CARDS = ["rw", "rewrite"];
const SIMP_DROPS = ["simp", "norm_num", "dsimp"];
function dropMoves(src, isVar, target) {
  const g = goal();
  if (!g) return [];
  const st = playState(), typeOf = (n) => g.hyps.find((h) => h.names.includes(n))?.type ?? "";
  const word = (c) => String(c.tag ?? "").split(/\s+/);
  const out = [], seen = new Set();
  // (rw with the fact itself, either way round — not with something built
  // from it, eq_true h)
  const rwWith = (c, from) => c.fact === from && (c.move.args == null || new RegExp(`^\\[(← )?${reEsc(from)}\\]`).test(c.move.args));
  const exactHere = S.level.cards.some((id) => CARDS[id].name === "exact" && !CARDS[id].spent?.(st));
  const fits = (k, c, from, to, swapped) => {
    if (swapped && !["apply", "specialize"].includes(k.name)) return false;
    if (isVar) return k.name === "specialize" && to != null && c.fact === to && word(c)[1] === from;
    if (to == null) {
      if (c.at) return false;
      if (k.name === "exact") return c.fact === from && unparen(c.label ?? "") === unparen(g.target);
      // (apply also finishes with what's exactly the goal — when there's no exact to)
      // (…or inside it: h : P → B onto A ∧ B)
      if (k.name === "apply" && c.inside) return c.fact === from;
      if (k.name === "apply") return c.fact === from && c.tag === from
        && (canWorkBack(typeOf(from), g.target) || (!exactHere && unparen(typeOf(from)) === unparen(g.target)));
      // (simp with the fact, in the goal: simp [h])
      if (SIMP_DROPS.includes(k.name)) return c.fact === from;
      return RW_CARDS.includes(k.name) && rwWith(c, from);
    }
    if (RW_CARDS.includes(k.name)) return rwWith(c, from) && c.at === to;
    // (one fact simplified with another: simp [h] at h2)
    if (SIMP_DROPS.includes(k.name)) return c.fact === from && c.at === to;
    if (k.name === "apply") return c.at === to && c.move.args === `${from} at ${to}`;
    if (k.name === "specialize") return c.fact === to && word(c).slice(1).includes(from);
    return false;
  };
  const collect = (from, to, swapped = false) => S.level.cards.forEach((id, slot) => {
    const k = CARDS[id];
    if (k.family || k.spent?.(st)) return;
    if (!swapped && !isVar && to != null && k.name === "contradiction" && opposite(typeOf(from), typeOf(to))) {
      if (!seen.has("contradiction")) { seen.add("contradiction"); out.push({ slot, move: { card: id }, says: "contradiction", label: "" }); }
      return;
    }
    let cs;
    try { cs = k.choices?.(g, moves()) ?? []; } catch { return; }
    for (const c of cs) {
      if (!fits(k, c, from, to, swapped)) continue;
      // (inside the goal, said as the fact: the term is Lean's business)
      const key = c.move.args != null ? `${k.name} ${c.move.args}` : `${k.name} ${c.tag ?? ""}`.trim();
      const says = c.inside ? `${k.name} ${c.fact}` : key;
      // (said as what it does: exact finishes; apply leaves its premise to
      // prove; the rest, what the fact becomes)
      const note = to != null || isVar ? null : k.name === "exact" ? ["finishes it", ""]
        : c.inside ? ["leaves", c.label]
        : k.name === "apply" && unparen(typeOf(from)) === unparen(g.target) ? ["finishes it", ""]
        : k.name === "apply" ? ((p) => (p ? ["leaves", p] : ["", ""]))(!typeOf(from).startsWith("∀") && splitTop(unparen(typeOf(from)), [" → "])?.[0])
        : null;
      if (!seen.has(key)) { seen.add(key); out.push({ slot, move: c.move, says, note: note?.[0] ?? "", label: note ? note[1] : c.label ?? "" }); }
    }
  });
  collect(src, target);
  // (dropped the other way round — the fact onto the implication, with no
  // specialize to hand — what there is, the other way)
  if (!out.length && !isVar && target != null) collect(target, src, true);
  return out;
}
let factDrag = null;
for (const id of ["facts", "vars"]) $(id).addEventListener("pointerdown", (e) => {
  const chip = e.target.closest(".chip[data-name]");
  if (e.button !== 0 || !chip || chip.dataset.name === "proved" || S.busy || S.picking || S.result?.solved) return;
  factDrag = { chip, name: chip.dataset.name, isVar: id === "vars", x0: e.clientX, y0: e.clientY, on: false, id: e.pointerId };
});
const dropTargets = () => [$("goal"), ...$("facts").querySelectorAll(".chip[data-name]:not([data-name=proved])")];
const dropOver = (x, y) => document.elementFromPoint(x, y)?.closest?.("#goal, #facts .chip.drop-ok");
addEventListener("pointermove", (e) => {
  const d = factDrag;
  if (!d || e.pointerId !== d.id) return;
  if (!d.on) {
    if (Math.hypot(e.clientX - d.x0, e.clientY - d.y0) < 8) return;
    d.on = true;
    getSelection()?.removeAllRanges();
    tipEl.hidden = true;
    const r = d.chip.getBoundingClientRect();
    d.ghost = d.chip.cloneNode(true);
    d.ghost.classList.add("drag-ghost");
    const cs = getComputedStyle(d.chip);
    Object.assign(d.ghost.style, { left: `${r.left}px`, top: `${r.top}px`, fontSize: cs.fontSize, padding: cs.padding });
    document.body.append(d.ghost);
    d.chip.classList.add("drag-src");
    document.body.classList.add("fact-dragging");
    // (where it could go, worked out once)
    d.moves = new Map();
    for (const el of dropTargets()) {
      const to = el.id === "goal" ? null : el.dataset.name;
      if (to === d.name) continue;
      const ms = dropMoves(d.name, d.isVar, to);
      if (ms.length) { d.moves.set(el, ms); el.classList.add("drop-ok"); }
    }
  }
  d.ghost.style.transform = `translate(${e.clientX - d.x0}px, ${e.clientY - d.y0}px) rotate(-2deg)`;
  const over = dropOver(e.clientX, e.clientY);
  for (const el of d.moves.keys()) el.classList.toggle("drop-over", el === over);
});
function endFactDrag(e, cancel = false) {
  const d = factDrag;
  if (!d || e.pointerId !== d.id) return;
  factDrag = null;
  if (!d.on) return;
  endedDrag();
  const over = !cancel && dropOver(e.clientX, e.clientY);
  const ms = (over && d.moves.get(over)) || [];
  for (const el of d.moves.keys()) el.classList.remove("drop-ok", "drop-over");
  d.chip.classList.remove("drag-src");
  document.body.classList.remove("fact-dragging");
  if (ms.length) {
    d.ghost.remove();
    if (ms.length === 1) return resolve(ms[0].slot, ms[0].move);
    return dropMenu(ms, e.clientX, e.clientY);
  }
  // (nowhere to go: back where it came from)
  d.ghost.classList.add("going-back");
  d.ghost.style.transform = "";
  setTimeout(() => d.ghost.remove(), 220);
}
addEventListener("pointerup", (e) => endFactDrag(e));
addEventListener("pointercancel", (e) => endFactDrag(e, true));
// More than one move where it was dropped: which?
function dropMenu(ms, x, y) {
  closeDropMenu();
  const m = Object.assign(document.createElement("div"), { id: "dropMenu", className: "drop-menu" });
  m.innerHTML = ms.map((o, i) => `<button data-i="${i}"><span class="drop-says">${esc(o.says)}</span>`
    + (o.note || o.label ? `<span class="drop-label">${o.note ? `<span class="drop-note">${esc(o.note)}</span> ` : ""}${o.label ? mathHTML(o.label) : ""}</span>` : "") + "</button>").join("");
  document.body.append(m);
  const r = m.getBoundingClientRect();
  m.style.left = `${Math.max(8, Math.min(x - 12, innerWidth - r.width - 8))}px`;
  m.style.top = `${Math.max(8, Math.min(y + 10, innerHeight - r.height - 8))}px`;
  m.addEventListener("click", (e) => {
    const b = e.target.closest("button[data-i]");
    if (!b) return;
    const o = ms[+b.dataset.i];
    closeDropMenu();
    if (!S.busy) resolve(o.slot, o.move);
  });
  setTimeout(() => addEventListener("pointerdown", dropMenuAway, true));
}
function dropMenuAway(e) {
  if (!e.target.closest?.("#dropMenu")) closeDropMenu();
}
function closeDropMenu() {
  document.getElementById("dropMenu")?.remove();
  removeEventListener("pointerdown", dropMenuAway, true);
}
addEventListener("keydown", (e) => { if (e.key === "Escape") closeDropMenu(); });

addEventListener("click", (e) => {
  if (!dragEnded) return;
  dragEnded = false;
  e.stopPropagation();
  e.preventDefault();
}, true);
// Clicking an equation fact is a shortcut for the rw card: it picks rw up
// with just that fact's two directions on offer (forwards chosen), so one
// more click on the card plays it.
$("facts").addEventListener("click", (e) => {
  const chipEl = e.target.closest(".chip[data-name]");
  if (!chipEl || S.busy || S.result?.solved) return;
  const name = chipEl.dataset.name;
  const P = S.picking;
  // A fact-choosing card (rw, exact) is up: the click picks this fact —
  // or, if it's already the one, flips its direction.
  if (P && factMode(P)) {
    const mine = P.choices.filter((c) => c.fact === name);
    if (!mine.length) return;
    const cur = P.choices[P.idx];
    // again: its next option, in the same place (rw: the other way round)
    const same = cur?.fact === name ? mine.filter((c) => c.at === cur.at) : [];
    const next = same.length ? same[(same.indexOf(cur) + 1) % same.length]
      : mine.find((c) => !c.at && fitsGoal(c)) ?? mine.find((c) => !c.at) ?? mine[0];
    P.idx = P.choices.indexOf(next);
    P.hover = undefined;
    // exact asks one thing, so the fact is the answer: play it. (rw asks
    // the direction too: click again to flip, then the card.)
    if (choiceIsFinal(P)) return commit();
    return render();
  }
  // Otherwise: the rw shortcut — pick rw up with this fact, forwards.
  const fact = (goal()?.hyps ?? []).find((h) => h.names.includes(name));
  const i = hand().findIndex((c) => c.id === "rw");
  if (!fact || !isEquality(fact) || i < 0) return;
  S.picking = S.active = null;
  stage(i);
  const mine = S.picking.choices.filter((c) => c.fact === name);
  S.picking.idx = Math.max(0, S.picking.choices.indexOf(mine.find(fitsGoal) ?? mine[0]));
  render();
});
// Does a rewrite's "from" side appear in the goal? (Clicking a fact picks
// the way round that can work: h : c = a + b on a goal with a + b in it, but
// no c, means ← h.)
function fitsGoal(c) {
  const t = goal()?.target ?? "";
  return !!c.from && new RegExp(`(^|[^\\w'])${reEsc(c.from.trim())}($|[^\\w'])`, "u").test(t);
}

// Hovering a variable lights up every place it appears on the board — the
// goals, You, the card being played — so you can follow it (all variables
// share one colour). A style rule rather than classes, so it survives a
// re-render under the mouse.
const sameVar = document.head.appendChild(document.createElement("style"));
document.addEventListener("mouseover", (e) => {
  const el = !S.picking && e.target.closest(".arena .var[data-v]"), v = el?.dataset.v;
  // (a lambda's own s — bound, data-b — lights only that lambda's s: not a free s)
  const b = el?.dataset.b ? `[data-b="${CSS.escape(el.dataset.b)}"]` : ":not([data-b])";
  sameVar.textContent = v ? `.arena .var[data-v="${CSS.escape(v)}"]${b} { background: #ffd59e2e;
    box-shadow: 0 0 0 2px #ffd59e2e; border-radius: 3px; text-shadow: 0 0 8px #ffd59e99; }` : "";
});

// Numbers: with a number-choosing card up (induction), clicking one chooses
// it — which plays the card. (Hovering one aims at it: see aiming.)
$("vars").addEventListener("click", (e) => {
  const P = S.picking;
  const name = e.target.closest(".chip[data-name]")?.dataset.name;
  const i = P?.choices?.findIndex((c) => c.var === name) ?? -1;
  if (i < 0 || S.busy) return;
  P.idx = i;
  P.hover = undefined;
  commit();
});

// (While a fact-choosing card is up, hovering a fact aims at it, previewing
// it in the goal: see aiming.)

// Clicking a waiting goal makes it the one your cards act on. It's a real
// Lean move (the goals rotate), so Undo takes it back like any other.
$("queue").addEventListener("click", async (e) => {
  const box = e.target.closest(".next-goal");
  if (!box || S.busy) return;
  S.picking = S.active = null;
  const move = { card: "focus", goal: +box.dataset.goal };
  S.busy = true;
  const r = await check([...moves(), move]);
  S.busy = false;
  if (!r.ok) return;
  S.played.push({ slot: null, move });
  S.result = r;
  noteOrigins();
  render();
  $("goal").animate([{ transform: "scale(.96)", opacity: 0.5 }, { transform: "none", opacity: 1 }],
    { duration: 300, easing: "cubic-bezier(.3,.7,.3,1)" });
});

$("undoBtn").onclick = undo;
// The world's levels along the top: a dot each — solved ones filled, this
// one ringed. Click to go there; hover for its name.
function renderDots(L) {
  const nav = $("levelDots"), levels = L.world_levels ?? [];
  // (drawn again only when it changes: this level, or it's just been solved)
  const solved = solvedLevels(), key = `${L.id}|${solved.has(L.id)}`;
  if (nav.dataset.key === key) return;
  nav.dataset.key = key;
  // (a bonus level: a small star just after the level it branches off,
  // raised a little, off the line — and without a number of its own)
  // (a bonus level's star only while you're on it: one at most)
  nav.replaceChildren(...levels.map((l, i) => {
    if (l.bonus && l.id !== L.id) return null;
    const b = document.createElement("button");
    b.className = "level-dot" + (l.bonus ? " bonus" : "") + (l.id === L.id ? " here" : "") + (solved.has(l.id) ? " solved" : "");
    b.title = l.bonus ? `Bonus: ${l.title}` : `${l.n || i + 1}. ${l.title}`;
    b.setAttribute("aria-label", b.title);
    if (l.id === L.id) b.setAttribute("aria-current", "page");
    else b.onclick = () => goToLevel(l.id);
    return b;
  }).filter(Boolean));
}
$("nextBtn").onclick = () => goToLevel(S.level.next);
$("bonusBtns").onclick = (e) => { const b = e.target.closest("button[data-level]"); if (b) goToLevel(b.dataset.level); };
$("mapBtn").onclick = () => leaveTo($("world").href);
$("replayBtn").onclick = async () => {
  $("win").classList.add("hidden");
  // (the cards the win flung away, back in the hand)
  $("hand").getAnimations({ subtree: true }).forEach((a) => a.cancel());
  $("hand").style.zIndex = "";
  S.played = [];
  rawError = null;
  S.done = [];
  S.origins = {};
  S.rank = {};
  S.sel = -1;
  S.active = null;
  S.result = await check([]);
  noteOrigins();
  render();
};

// What the level is about, above the board: our own title and lines where
// we've written them (game_text.json), else the level's own sentence.
function renderHead() {
  const L = S.level, h = L.header ?? {};
  const inline = (md) => md ? proseHTML(md).replace(/^\s*<p>|<\/p>\s*$/g, "") : "";
  // (Failing that: the level's own title — unless it's just "Level n" — and
  // its sentence, or else what its world is about.)
  const own = /^Level \d+$/.test(L.title) ? "" : L.title;
  const said = L.imported ? L.task : L.learn;
  // (an imported level's own name is its title, big, as ours have theirs)
  // (ours too, now the lines under it are hidden: the story says the rest)
  $("lhTitle").textContent = h.title ?? own;
  // (and in what its authors wrote, code that's maths — `ins a xs` — is set
  // as maths, like the board; a tactic's or theorem's name stays code)
  const names = new Set([...(L.cards ?? []), ...Object.keys(L.tactic_docs ?? {}), ...(L.theorems ?? []).map((t) => t.name)]);
  const unesc = (t) => t.replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&amp;/g, "&");
  const asMaths = (html) => !L.imported ? html : html.replace(/<code>([^<]*)<\/code>/g, (m, c) => {
    const t = unesc(c).trim();
    return names.has(t) || /^[\w.']*_[\w.']*$/.test(t) ? m : `<span class="task-math">${mathHTML(t, [], { tips: false })}</span>`;
  });
  $("lhLine1").innerHTML = asMaths(inline(h.lines?.[0] ?? (said || L.world_line || "")));
  $("lhLine2").innerHTML = inline(h.lines?.[1] ?? "");
  $("varsNote").textContent = h.note ?? "";
}

// Inspect (X): what the focused card does — the game's own docs for it in
// the reference, or, for our cards, picked up to show its explanation.
function inspect() {
  const i = S.sel < 0 ? 0 : S.sel, c = hand()[i];
  if (!c) return;
  if (S.level.imported) {
    refTab = "Tactics";
    toggleRef(true);
    PROSE_READY.then(() => {
      for (const d of $("refBody").querySelectorAll("details")) d.open = d.querySelector("summary code")?.textContent === c.id;
      $("refBody").querySelector("details[open]")?.scrollIntoView({ block: "nearest" });
    });
  } else stage(i);
}

// An imported level's story: the world's introduction at its first level,
// then the level's own.
// With the world's picture, it plays in: the picture fades up and drifts,
// then the story, a paragraph at a time. A click shows the rest at once.
function showStory() {
  const L = S.level;
  // (the level's flavour: our own popup text where written, else the game's)
  const text = [L.world_intro, L.popup ?? L.introduction].filter((t) => t?.trim()).join("\n\n---\n\n");
  if (!text && !L.world_image) return;
  $("storyText").innerHTML = proseHTML(text);
  $("storyPic").classList.toggle("hidden", !L.world_image);
  if (L.world_image) $("storyImg").src = `${PROSE_BASE}/${L.world_image}`;
  const box = $("story").querySelector(".story-box");
  box.classList.toggle("pictured", !!L.world_image);
  box.classList.remove("shown");
  // each paragraph after the last, the picture first
  [...$("storyText").children].forEach((el, i) => { el.style.animationDelay = `${(L.world_image ? 1.1 : 0.2) + i * 0.9}s`; });
  $("storyGo").style.animationDelay = `${(L.world_image ? 1.1 : 0.2) + $("storyText").children.length * 0.9}s`;
  box.classList.remove("playing");
  void box.offsetWidth;  // (so the animation starts over)
  box.classList.add("playing");
  box.scrollTop = 0;
  $("story").classList.remove("hidden");
}
$("storyBtn").onclick = showStory;
// (then: once it's put away)
function whenHidden(el, then) {
  const mo = new MutationObserver(() => { if (el.classList.contains("hidden")) { mo.disconnect(); then?.(); } });
  mo.observe(el, { attributes: true, attributeFilter: ["class"] });
}
// (each paragraph scrolls into view as it appears)
$("story").querySelector(".story-box").addEventListener("animationstart", (e) => {
  if (e.animationName === "story-line" && !e.currentTarget.classList.contains("shown")) e.target.scrollIntoView({ behavior: "smooth", block: "nearest" });
});
// A click in the story: everything at once (then Let's go starts).
$("story").querySelector(".story-box").addEventListener("click", (e) => {
  if (!e.target.closest("#storyGo")) e.currentTarget.classList.add("shown");
});

// The reference drawer: Definitions, Theorems, Tactics — what the game's
// text calls its tabs. Tab opens and closes it.
let refTab = "Definitions";
function renderRef() {
  const L = S.level;
  const sections = {
    Definitions: (L.definitions ?? []).map((d) => ({ name: d.name, stmt: d.display !== d.name ? d.display : "", body: d.doc })),
    // (grouped by the game's own theorem tabs, when it has them)
    Theorems: (L.theorems ?? []).map((t) => ({ name: t.name, stmt: t.statement, body: t.doc, group: t.tab }))
      .sort((a, b) => (a.group ?? "").localeCompare(b.group ?? "")),
    Tactics: L.cards.map((t) => ({ name: t, body: L.tactic_docs?.[t] ?? "", syntax: syntaxHTML(t) })),
  };
  $("refTabs").innerHTML = Object.entries(sections).map(([k, v]) =>
    `<button data-tab="${k}" class="${k === refTab ? "on" : ""}">${k} <span>${v.length}</span></button>`).join("");
  const items = sections[refTab];
  let lastGroup;
  $("refBody").innerHTML = items.length ? items.map((it) => `${it.group && it.group !== lastGroup
      ? `<h4 class="ref-group">${esc((lastGroup = it.group))}</h4>` : ""}<details ${items.length === 1 ? "open" : ""}>
      <summary><code>${esc(it.name)}</code>${it.stmt ? ` <span class="ref-stmt">${mathHTML(it.stmt, [], { tips: false })}</span>` : ""}</summary>
      ${it.syntax ?? ""}${proseHTML(it.body || "_No description._")}</details>`).join("") : "<p>Nothing yet.</p>";
}
function toggleRef(show = $("ref").classList.contains("hidden")) {
  if (show) PROSE_READY.then(renderRef);
  $("ref").classList.toggle("hidden", !show);
}
$("refBtn").onclick = () => toggleRef();

// The game's hints: the first on asking, then one more each time. (Ones the
// game keeps back until you're stuck are marked as extra help.)
let hintsShown = 0;
function renderHints() {
  const hs = S.level.hints ?? [];
  $("hintList").innerHTML = hs.slice(0, hintsShown).map((h, i) => `<div class="hint-item ${h.hidden ? "extra" : ""}">
      <div class="hint-head">Hint ${i + 1} of ${hs.length}${h.hidden ? " · more help" : ""}</div>
      <div class="prose">${proseHTML(h.text)}</div></div>`).join("");
  $("moreHint").classList.toggle("hidden", hintsShown >= hs.length);
  $("hintList").lastElementChild?.scrollIntoView({ block: "nearest" });
}
$("hintsBtn").onclick = () => {
  const box = $("hintBox");
  if (box.classList.contains("hidden")) {
    if (!hintsShown) hintsShown = 1;
    PROSE_READY.then(renderHints);
    box.classList.remove("hidden");
  } else box.classList.add("hidden");
};
$("moreHint").onclick = () => { hintsShown++; renderHints(); };
document.addEventListener("click", (e) => {
  if ($("hintBox").classList.contains("hidden")) return;
  if (!clickedIn(e, "#hintBox, #hintsBtn")) $("hintBox").classList.add("hidden");
});
$("refTabs").addEventListener("click", (e) => {
  const b = e.target.closest("[data-tab]");
  if (b) { refTab = b.dataset.tab; renderRef(); }
});
$("storyGo").onclick = () => $("story").classList.add("hidden");
// Its only button is "Let's go", so clicking anywhere outside it does too.
$("story").addEventListener("click", (e) => {
  if (!e.target.closest(".story-box")) $("story").classList.add("hidden");
});
// Likewise the reference drawer: a click elsewhere puts it away.
document.addEventListener("click", (e) => {
  if ($("ref").classList.contains("hidden")) return;
  if (!clickedIn(e, "#ref, #refBtn")) toggleRef(false);
});

// ---------- the debug screen (Esc with nothing else open) ----------
// For trying out the game's moments without waiting for them: the loading
// deck, a slow move, the level's entrance, the win (level and world), the story.
const debug = { slowNext: 0 };
const debugOpen = () => !!$("debug") && !$("debug").classList.contains("hidden");
function toggleDebug(show = !debugOpen()) {
  let d = $("debug");
  if (!d) {
    d = Object.assign(document.createElement("div"), { id: "debug", className: "debug hidden" });
    const acts = [
      ["Loading, then the deal (4 s)", () => {
        document.body.classList.remove("ready");
        loading.start();
        setTimeout(() => { loading.done(); flipIn(); }, 4000);
      }],
      ["Slow next move (3 s)", () => { debug.slowNext = 3000; }],
      ["Replay the entrance", () => {
        document.body.classList.remove("ready");
        void document.body.offsetWidth;  // (restart the animations)
        document.body.classList.add("ready");
      }],
      ["Win: level", () => debugWin(false)],
      ["Win: world", () => debugWin(true)],
      ["Story", () => showStory()],
      ["Quiz", () => Quiz.open(S.level)],
      ["Paw tour", () => Quiz.tour()],
    ];
    d.innerHTML = `<h3>Debug <span>Esc closes</span></h3>${acts.map(([t], i) => `<button data-i="${i}">${t}</button>`).join("")}
      <p class="debug-note"></p>`;
    d.addEventListener("click", (e) => {
      const b = e.target.closest("button[data-i]");
      if (!b) return;
      e.stopPropagation();
      acts[+b.dataset.i][1]();
      d.querySelector(".debug-note").textContent = b.dataset.i === "1" ? "The next card you play waits 3 s first." : "";
      if (b.dataset.i !== "1") toggleDebug(false);
    });
    document.body.appendChild(d);
  }
  d.classList.toggle("hidden", !show);
}
const debugWin = async (world) => (await victory(world), showWin({ world, script: S.played.map((p) => JSON.stringify(p.move)).join("\n") || "(the moves played)" }));

// While the level loads: if it takes more than half a second, a deck
// shuffles in the middle of the board, saying what's happening; it fades as
// the level rises in (ready).
const loading = (() => {
  const lines = ["Shuffling the deck…", "Waking up Lean…", "Loading Mathlib: thousands of files of mathematics…",
    "Checking every card against the rules…", "Dealing your hand…"];
  let timer, cycle, k = 0;
  return {
    start() {
      timer = setTimeout(() => {
        $("loader").classList.remove("hidden");
        cycle = setInterval(() => {
          const t = $("loaderText");
          t.classList.add("swap");
          setTimeout(() => { t.textContent = lines[++k % lines.length]; t.classList.remove("swap"); }, 250);
        }, 2400);
      }, 500);
    },
    done() {
      clearTimeout(timer); clearInterval(cycle);
      document.body.classList.add("ready");
      // (no scrollbars flashing while the panels rise in: see .entering)
      document.body.classList.add("entering");
      // (and, risen, everything fitted again where it now is: measured while
      // rising, the panels were out of place — the goal sized for room it
      // hasn't, which slid the hand down)
      setTimeout(() => {
        document.body.classList.remove("entering");
        if (S.level) { document.body.classList.remove("tucked"); fitColumns(); fitGoal(); renderHand(); }
      }, 1000);
      const l = $("loader");
      if (l.classList.contains("hidden")) return;
      l.classList.add("leaving");
      setTimeout(() => { l.classList.add("hidden"); l.classList.remove("leaving"); }, 400);
    },
  };
})();

// The page for a level that can't be loaded: gone (404), or the server
// can't be reached. Not remembered as the level to carry on from.
function showMissing(res) {
  try { if (localStorage.getItem("leancards.lastLevel") === LEVEL_ID) localStorage.removeItem("leancards.lastLevel"); } catch { /* fine */ }
  // (an imported game's level, game.World.3: back to that game's map)
  const game = /^([\w-]+)\.[^.]+\.\d+$/.exec(LEVEL_ID)?.[1];
  const map = game ? `/?game=${encodeURIComponent(game)}` : "/";
  const gone = res?.status === 404;
  document.title = gone ? "No such level · Lean Cards" : "Can't reach the game · Lean Cards";
  document.body.classList.add("missing-level");
  const box = document.createElement("div");
  box.className = "missing";
  box.innerHTML = gone
    ? `<div class="missing-card" aria-hidden="true">?</div>
       <h1>There's no level here</h1>
       <p>“${esc(LEVEL_ID)}” isn't a level, or it's been taken out of the game.</p>
       <a class="missing-back" href="${map}">Back to the map ›</a>`
    : `<div class="missing-card" aria-hidden="true">!</div>
       <h1>Can't reach the game</h1>
       <p>The server didn't answer. Check it's running, then try again.</p>
       <a class="missing-back" href="${esc(location.href)}">Try again ›</a>`;
  document.body.append(box);
  loading.done();
}

(async function init() {
  if (!LEVEL_ID) return;  // (on its way to the map)
  fitInk();  // (in the background: the rules apply once the font is in)
  loading.start();
  const res = await fetch(`/api/level/${LEVEL_ID}`).catch(() => null);
  S.level = res?.ok ? await res.json() : null;
  // No such level (an old link, or one since removed), or no server: say so,
  // with a way back, rather than an empty board.
  if (!S.level) return showMissing(res);
  // (so the front page can offer to carry on from here)
  try { localStorage.setItem("leancards.lastLevel", LEVEL_ID); } catch { /* not remembered */ }
  // The board's functions, from the statement (f g : ℕ → ℕ): known before
  // the cards are first drawn, so theirs read f(x) too (render keeps it up to date)
  funNames = new Set([...(S.level.binders ?? "").matchAll(/\(([^():]+) : ([^()]* → [^()]*)\)/g)]
    .filter((m) => !/(?:^| )Prop$/.test(m[2].trim())).flatMap((m) => m[1].trim().split(/\s+/)));
  // The game's definitions (divergence, dot, …): their docs, on hover in the maths.
  for (const d of S.level.definitions ?? []) if (d.doc?.trim()) {
    const say = { name: d.display || d.name, doc: d.doc.trim(), sig: d.signature, unfolds: d.unfolds, plain: PLAIN_DEFS[d.name]?.tip };
    defDocs.set(d.name, say);
    if (d.display) defDocs.set(d.display, say);
  }
  // Rule and theorem cards are built from what they state.
  for (const [id, info] of Object.entries(S.level.lemmas)) CARDS[id] = lemmaCard(info);
  for (const [id, info] of Object.entries(S.level.scripts)) CARDS[id] = scriptCard(id, info);
  // An imported game deals its tactics: cards made from them here.
  let storyDue = false;
  if (S.level.imported) {
    PROSE_BASE = `/game-assets/${encodeURIComponent(S.level.game)}`;
    for (const t of S.level.cards) CARDS[t] = importedCard(t, S.level);
    // (a family's card, where two or more of its members are dealt: see hand)
    for (const f of Object.keys(FAMILIES)) {
      if (FAMILIES[f].members.filter((m) => S.level.cards.includes(m)).length < 2) continue;
      CARDS[`fam:${f}`] = familyCard(f, S.level, CARDS);
      S.level.cards.push(`fam:${f}`);
    }
    // (A level's introduction doesn't pop up — the header says what's
    // needed, and Story has the rest — but a world's opening plays once,
    // the first time you're there: unless the level has a quiz, which
    // stands in for it.)
    $("storyBtn").classList.toggle("hidden", !((S.level.popup ?? S.level.introduction) || S.level.world_intro || S.level.world_image));
    let seen = true;
    try { seen = !!localStorage.getItem(`leancards.story.${LEVEL_ID}`); localStorage.setItem(`leancards.story.${LEVEL_ID}`, "1"); } catch { /* shown every time */ seen = false; }
    storyDue = S.level.number === 1 && (S.level.world_intro || S.level.world_image) && !seen;
    $("refBtn").classList.remove("hidden");
  }
  // Before you start: the level's quiz (the first time), else the world's
  // opening; then, on a first level, the paw's tour of the board. (Once the
  // Markdown and maths readers are here.)
  PROSE_READY.then(() => Quiz.begin(S.level, storyDue ? (after) => { showStory(); whenHidden($("story"), after); } : null));
  // Our own levels' one hint joins the same Hint link.
  if (!S.level.hints?.length && S.level.hint) S.level.hints = [{ text: S.level.hint, hidden: false }];
  $("hintsBtn").classList.toggle("hidden", !S.level.hints?.length);
  PROSE_READY.then(renderHead);
  // Mathlib's Lean wakes now, in the background, while you read and look —
  // the known routes answer without it meanwhile. Without Lean installed,
  // they're all there is: say so.
  if (S.level.broken) {
    $("status").textContent = "This level's own solution doesn't check on this version of Lean, so it may not be solvable here.";
    $("status").title = S.level.broken;
    $("status").classList.remove("hidden");
  } else if (S.level.lean === false) {
    $("status").textContent = "Lean isn't installed here: the moves the game knows work, others can't be checked.";
    $("status").classList.remove("hidden");
  } else if (S.level.mathlib) {
    fetch("/api/warm", { method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ level: LEVEL_ID }) }).catch(() => {});
  }
  S.result = await check([]);
  noteOrigins();
  S.start = S.result.goals?.[0]?.target;
  S.startHyps = S.result.goals?.[0]?.hyps ?? [];
  render();
  // (the header again, now the board has said what its objects are: xs in
  // the task line is a variable, as on the board)
  PROSE_READY.then(renderHead);
  // (the level's header and panels rise in now they have something in them)
  loading.done();
  flipIn();
  // (where cards are played: outlined once the deal has landed)
  setTimeout(() => placeSpot(hand().length), 60 + hand().length * 90 + 900);
})().catch((e) => { loading.done(); throw e; });  // (failed: show what there is)

// ---------- controllers (Steam Deck) ----------
// The pad's buttons are the keys the footer already names: ← → choose a
// card (or an option, once one is picked up), A plays, X inspects, B undoes
// or puts the card back. Y opens the reference (or, with a card picked up
// that takes typing, its box); View shows the story, LT a hint, Menu goes
// back to the map. (gamepad.js reads the pad; this says what its buttons do.)
// (the facts and numbers on the big card are clicked to put their names in)
window.padExtra = "#bigYou [data-name]";
window.padButton = (name) => {
  const key = (k) => { document.dispatchEvent(new KeyboardEvent("keydown", { key: k, bubbles: true, cancelable: true })); return true; };
  // The big card, for typing: the highlight moves between its keys, names
  // and pieces (gamepad.js), A presses one; Y plays what's typed, B closes.
  if (!$("table").classList.contains("hidden")) {
    if (name === "B") { unstage(); return true; }
    if (name === "Y" || name === "MENU") { $("pickEntry").requestSubmit(); return true; }
    if (name === "LB" || name === "RB") { $("entryInput").focus(); return true; }
    return false;
  }
  // (the reference drawer: moved through like any page; B or Y closes it)
  if (!$("ref").classList.contains("hidden")) {
    if (name === "B" || name === "Y") { toggleRef(false); return true; }
    return false;
  }
  // (the paw's tour: A on, B away; the quiz: moved through like any page)
  if (Quiz.tourOpen()) return name === "A" ? key("Enter") : name === "B" ? key("Escape") : true;
  if (Quiz.isOpen()) return name === "B" ? key("Escape") : false;
  if (!$("story").classList.contains("hidden") || !$("win").classList.contains("hidden")) {
    // (A: the button the highlight is on, if it's been moved to one; else Next)
    if (name === "A") return document.querySelector("#win .pad-on, #story .pad-on") ? false : key("Enter");
    if (name === "B" && !$("story").classList.contains("hidden")) return key("Escape");
    return false;
  }
  if (debugOpen()) return name === "B" ? key("Escape") : false;
  switch (name) {
    case "LEFT": case "LB": return key("ArrowLeft");
    case "RIGHT": case "RB": return key("ArrowRight");
    case "UP": return key(S.picking ? "ArrowUp" : "Enter");
    case "DOWN": return S.picking ? key("ArrowDown") : true;
    case "A": return key("Enter");
    case "B": return key("b");
    case "X": return key("x");
    case "Y":
      if (S.picking && !$("entryOpen").classList.contains("hidden")) { $("entryOpen").click(); return true; }
      if (S.level?.imported) toggleRef(true);
      return true;
    case "VIEW": if (!$("storyBtn").classList.contains("hidden")) showStory(); return true;
    case "LT": if (!$("hintsBtn").classList.contains("hidden")) $("hintsBtn").click(); return true;
    case "MENU": $("world").click(); return true;
  }
  return true;
};

// Slow motion, for looking closely at how things move: ?slowmo=100 plays
// every CSS transition (the hand's moves, their delays too) 100 times
// slower. (Not the deal or other animations: they'd take minutes.)
const SLOWMO = +new URLSearchParams(location.search).get("slowmo") || 0;
if (SLOWMO > 0) addEventListener("transitionrun", (e) => {
  for (const a of e.target.getAnimations()) if (a instanceof CSSTransition && a.playbackRate === 1) a.playbackRate = 1 / SLOWMO;
}, true);
