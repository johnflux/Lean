// Lean Cards client. All proof checking happens on the server, in real Lean.
const LEVEL_ID = new URLSearchParams(location.search).get("level");
if (!LEVEL_ID) location.replace("/"); // no level: go to the map
const goToLevel = (id) => id && (location.search = `?level=${encodeURIComponent(id)}`);

// Cards (CARDS, isEquality) are defined in cards.js.

const S = {
  level: null,
  played: [],     // [{slot, move}] — slot is the index into level.cards
  result: null,   // server result for the moves played so far
  sel: -1,        // focused card: index into the current hand, -1 for none
  mouse: false,   // last input was the mouse (vs keyboard)
  picking: null,  // {slot, choices, idx} while choosing a fact for a card
  active: null,   // slot of the card being played: it sits in the centre
  busy: false,
};

const $ = (id) => document.getElementById(id);
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));


// Lean takes ~0.5s per check, so results are cached by move list, and every
// move you could make next is checked in the background (see prefetch) so a
// play usually has its answer ready before the card finishes moving.
const checks = new Map();
function check(moves, { prefetch = false } = {}) {
  const key = JSON.stringify(moves);
  if (!checks.has(key)) {
    const p = fetchCheck(moves, prefetch);
    checks.set(key, p);
    // A skipped look-ahead (Lean asleep) isn't an answer: forget it.
    p.then((r) => { if (r.skipped) checks.delete(key); });
  }
  return checks.get(key);
}

// Cards with no choices are checked straight away; for the rest, only the
// focused (or being-played) card's choices, to keep Lean's load sensible.
function prefetch() {
  const g = goal();
  if (!g || S.result?.solved) return;
  // Mathlib's Lean sleeps when idle. Don't wake it just to look ahead: wait
  // until a real play has woken it.
  if (!S.warm) return;
  const focused = S.picking ? S.picking.slot : hand()[S.sel]?.slot;
  for (const c of hand()) {
    const k = CARDS[c.id];
    if (!k.choices) check([...moves(), { card: c.id }], { prefetch: true });
    else if (c.slot === focused) for (const opt of k.choices(g).slice(0, 12)) check([...moves(), opt.move], { prefetch: true });
  }
}

// Mathlib worlds share a Lean process that sleeps when idle; waking it takes
// a few seconds, so say so if a check is slow.
let slowChecks = 0;
async function fetchCheck(moves, prefetch) {
  // Only a real play shows the waking-up note; look-aheads are silent. Each
  // request only takes down a note it put up itself.
  let shown = false;
  const slow = prefetch ? null : setTimeout(() => { shown = true; slowChecks++; $("status").classList.remove("hidden"); }, 900);
  const r = await fetch("/api/check", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ level: LEVEL_ID, moves, prefetch }),
  }).then((res) => res.json()).finally(() => {
    clearTimeout(slow);
    if (shown && --slowChecks === 0) $("status").classList.add("hidden");
  });
  if ("warm" in r) S.warm = r.warm;
  // Prettify once here so everything shown (and matched for highlights) agrees.
  for (const g of r.goals || []) {
    g.target = display(g.target);
    for (const h of g.hyps) h.type = display(h.type);
  }
  return r;
}

// HTML for `text` with every occurrence of `needle` wrapped in a highlight.
// Plain text matching, not Lean's: good enough to show what a swap will hit.
// Names only match whole, so `y` doesn't light up inside `y'` or `xy`.
function highlight(text, needle) {
  if (!needle) return esc(text);
  const re = new RegExp(`(?<![\\w'])${needle.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?![\\w'])`, "g");
  let out = "", last = 0;
  for (const m of text.matchAll(re)) {
    out += esc(text.slice(last, m.index)) + `<mark>${esc(m[0])}</mark>`;
    last = m.index + m[0].length;
  }
  return out + esc(text.slice(last));
}

// HTML for `text` with the given [start, end) ranges highlighted (overlapping
// ranges merge, so a piece inside another just lights up the bigger one).
function highlightRanges(text, ranges) {
  const on = new Array(text.length).fill(false);
  for (const [s, e] of ranges) for (let i = s; i < e; i++) on[i] = true;
  let out = "";
  for (let i = 0; i < text.length; ) {
    let j = i;
    while (j < text.length && on[j] === on[i]) j++;
    out += on[i] ? `<mark>${esc(text.slice(i, j))}</mark>` : esc(text.slice(i, j));
    i = j;
  }
  return out;
}

const moves = () => S.played.map((p) => p.move);
// Cards are reusable: the hand is always every card the level deals.
const hand = () => S.level.cards.map((id, slot) => ({ id, slot }));
const goal = () => S.result?.goals?.[0];

// ---------- rendering ----------

function render() {
  const L = S.level;
  $("world").textContent = `‹ ${L.world}`;
  $("levelTitle").textContent = `${L.number}/${L.total}: ${L.title}`;
  $("prevLevel").disabled = !L.prev;
  $("nextLevel").disabled = !L.next;
  $("quest").innerHTML = S.result?.solved ? "" : `${esc(L.learn)} <span class="hint">💡 <i>${esc(L.hint)}</i></span>`;
  $("enemyTitle").textContent = L.theorem ? `Theorem ${L.theorem}` : "Prove this";

  const g = goal();
  // Once solved there are no goals left; keep showing the last known facts.
  if (g) S.hyps = g.hyps;
  const hyps = S.hyps || [];
  // Facts: purple name tag, then the statement.
  // Sequences (ℕ → ℝ) print with subscripts: a n → aₙ.
  const seqs = hyps.filter((h) => h.type === "ℕ → ℝ").flatMap((h) => h.names);
  const chip = (n, t, cls = "") => `<span class="chip ${cls}"><span class="name">${esc(n)}</span><span class="colon">:</span><span>${mathHTML(t, seqs)}</span></span>`;
  // Numbers: the name, with a fainter blue ": ℕ".
  const num = (n, t) => `<span class="chip num"><b>${esc(n)}</b><span class="type"> : ${esc(t)}</span></span>`;
  $("varsTitle").classList.toggle("hidden", !hyps.some(isThing));
  $("vars").innerHTML = hyps.filter(isThing).flatMap((h) => h.names.map((n) => num(n, h.type))).join("");
  // What lights up depends on the focused card: rw → your facts (the one being
  // used, once picking), rfl → the goal; while picking a swap, the parts of the
  // goal it would replace.
  const P = S.picking;
  const card = P ? CARDS[S.level.cards[P.slot]] : S.busy ? null : CARDS[hand()[S.sel]?.id];
  const choice = P && P.choices[P.idx];
  const factGlow = (n) => (choice?.fact ? (choice.fact === n ? "glow" : "") : card?.usesFacts ? "glow" : "");
  $("factsTitle").classList.toggle("hidden", !hyps.some((h) => !isThing(h)));
  $("facts").innerHTML = hyps.filter((h) => !isThing(h)).flatMap((h) => h.names.map((n) => chip(n, h.type, factGlow(n)))).join("");

  // The goal: whole thing glows for cards that act on all of it (rfl, symm,
  // exact); otherwise the parts the card would change light up — the chosen
  // one while picking, or every possible spot while a card is just focused.
  $("goal").classList.toggle("glow", !!g && !!card?.glowGoal);
  let html = "…";
  if (S.result?.solved) html = `<span class="defeated">✓</span>`;
  else if (g && choice?.span) html = highlightRanges(g.target, [choice.span]);
  else if (g && choice?.from) html = highlight(g.target, choice.from);
  else if (g && card?.pickTitle === "Where?" && !P) html = highlightRanges(g.target, card.choices(g).map((c) => c.span));
  else if (g) html = mathHTML(g.target, seqs);
  $("goal").dataset.html = html;
  // Goals still to come after this one (induction makes two).
  const rest = S.result?.goals?.slice(1) ?? [];
  $("queue").innerHTML = rest.length
    ? `<div class="queue-title">Then:</div>` + rest.map((q) => `<div class="queue-goal">${mathHTML(q.target, seqs)}</div>`).join("")
    : "";

  fitGoal();
  renderPick();
  renderHand();
  prefetch();
}

// Long goals must stay inside the Prove this box. In order of preference:
// one line at full size; one line a bit smaller; split at "=" onto two lines
// (as big as fits); smaller still; and finally ordinary wrapping.
const GOAL_MAX_PX = 40, GOAL_SPLIT_BELOW_PX = 30, GOAL_MIN_PX = 18;
function fitGoal() {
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
  if (px < GOAL_SPLIT_BELOW_PX && el.dataset.html.includes(" = ")) {
    el.innerHTML = el.dataset.html.replace(" = ", "<br>= ");
    px = fits();
  }
  el.style.fontSize = `${Math.max(GOAL_MIN_PX, px)}px`;
  if (px < GOAL_MIN_PX) el.style.whiteSpace = "normal";
}

function renderPick() {
  const P = S.picking;
  $("pick").classList.toggle("hidden", !P);
  if (!P) return;
  $("pickTitle").textContent = CARDS[S.level.cards[P.slot]].pickTitle || "Choose";
  const tag = (t) => t.startsWith("← ") ? `<span class="rev">←</span>${esc(t.slice(2))}` : esc(t);
  $("pickOptions").innerHTML = P.choices
    .map((c, i) => `<button class="pick-opt ${i === P.idx ? "selected" : ""}" data-i="${i}">
        ${c.tag ? `<span class="name">${tag(c.tag)}</span>` : ""}<span>${mathHTML(c.label)}</span></button>`)
    .join("");
}

// Where a played card goes, relative to a card's home spot at the bottom
// centre of the hand: centred across the screen, and centred vertically in
// the playing area — from the top of the panels down to the tops of the
// resting hand cards.
function centreOffset() {
  const hand = $("hand").getBoundingClientRect();
  const arena = $("you").parentElement.getBoundingClientRect();
  const handTop = hand.bottom - 20 - 260; // .card-slot: bottom 20px, height 260px
  const homeY = handTop + 130;
  // Keep the (1.2× scaled, 312px tall) card from poking above the panels.
  const y = Math.max((arena.top + handTop) / 2, arena.top + 156);
  return { x: 0, y: y - homeY };
}
addEventListener("resize", () => { if (S.level) { fitGoal(); renderHand(); } });

function renderHand() {
  const cards = hand();
  if (S.sel >= cards.length) S.sel = cards.length - 1;
  const el = $("hand");
  // Keep existing card elements so CSS transitions animate between layouts.
  const keep = new Map([...el.querySelectorAll(".card-slot")].map((c) => [c.dataset.slot, c]));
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
  // Bigger hands fan tighter so they stay on screen.
  const step = Math.min(170, (innerWidth * 0.7 - 190) / Math.max(1, fanned.length - 1));
  const centre = centreOffset();
  cards.forEach((c, i) => {
    const fi = fanned.indexOf(c);
    let w = keep.get(String(c.slot));
    keep.delete(String(c.slot));
    if (!w) {
      const k = CARDS[c.id];
      w = document.createElement("div");
      w.className = "card-slot";
      w.dataset.slot = c.slot;
      w.innerHTML = `<div class="card card-${esc(c.id)} kind-${k.kind}">
          <div class="card-name ${k.name.length > 5 ? "long" : ""}">${esc(k.name)}</div>
          <div class="card-title">${esc(k.title)}</div>
          <div class="card-art ${k.small ? "small" : ""}">${mathHTML(k.art)}</div>
          <div class="card-text">${esc(k.text)}</div>
        </div>`;
      el.insertBefore(w, hits);
    }
    const off = fi < 0 ? 0 : fi - mid;
    const hit = hits.children[i];
    hit.dataset.i = i;
    hit.style.transform = `translate(${off * step}px, ${off * off * 5 * (step / 170) ** 2}px) rotate(${off * 5 * (step / 170)}deg)`;
    hit.style.zIndex = 10 + i;
    hit.hidden = S.active === c.slot;
    // The focused card leans a little towards the middle.
    const lean = i === S.sel ? -Math.sign(off) * 30 : 0;
    w.style.setProperty("--x", `${off * step + lean}px`);
    // Tighter fans curve less, so the outer cards don't sink off screen.
    const curve = step / 170;
    w.style.setProperty("--rot", `${off * 5 * curve}deg`);
    w.style.setProperty("--y", `${off * off * 5 * curve * curve}px`);
    w.style.zIndex = i === S.sel ? 100 : 10 + i;
    w.classList.toggle("selected", i === S.sel);
    w.classList.toggle("aiming", !!S.picking && S.picking.slot === c.slot);
    // The card being played leaves the hand for the middle of the board.
    w.classList.toggle("centred", S.active === c.slot);
    w.style.setProperty("--cx", `${centre.x}px`);
    w.style.setProperty("--cy", `${centre.y}px`);
    if (S.active === c.slot) w.style.zIndex = 150;
    w.dataset.i = i;
  });
  for (const w of keep.values()) w.remove();
}

// ---------- playing ----------

function startPlay() {
  if (S.busy || S.picking || S.result?.solved) return;
  const c = hand()[S.sel];
  if (!c) return;
  const card = CARDS[c.id];
  if (!card.choices) return resolve(c.slot, { card: c.id });
  const choices = card.choices(goal());
  if (!choices.length) return fizzle(c.slot);
  if (choices.length === 1) return resolve(c.slot, choices[0].move); // nothing to choose
  S.picking = { slot: c.slot, choices, idx: 0 };
  S.active = c.slot;
  render();
}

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
    // It doesn't work: shake and go back. No explanation — that's the puzzle.
    await shakeBack(w, path);
    S.busy = false;
    S.active = null;
    render();
    return;
  }
  await finishFlight(w, path);
  w.remove();
  S.active = null;
  hit();
  S.played.push({ slot, move });
  S.result = r;
  S.busy = false;
  if (S.mouse) S.sel = -1;
  render();
  if (r.solved) {
    markSolved(LEVEL_ID);
    await sleep(700);
    $("winScript").textContent = r.tactics.join("\n");
    $("nextBtn").classList.toggle("hidden", !S.level.next);
    $("nextBtn").textContent = S.level.world_end ? "Next world →" : "Next level →";
    $("winTitle").textContent = S.level.world_end ? "World complete!" : "Proved it!";
    $("winUnlock").textContent = S.level.theorem ? `New card: ${S.level.theorem}` : "";
    $("win").classList.remove("hidden");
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
  const w = $("hand").querySelector(`[data-slot="${slot}"]`);
  await toCentre(slot);
  await shakeBack(w, await lunge(w));
  S.busy = false;
  S.active = null;
  render();
}

function hit() {
  $("enemy").animate(
    [{ transform: "translateX(0)" }, { transform: "translateX(14px)" }, { transform: "translateX(-10px)" }, { transform: "translateX(0)" }],
    { duration: 300 },
  );
  $("goal").animate([{ filter: "brightness(2.5)" }, { filter: "none" }], { duration: 400 });
}

async function undo() {
  if (S.busy || S.picking || !S.played.length) return;
  S.busy = true;
  S.played.pop();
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
  if (!$("win").classList.contains("hidden")) {
    if (e.key === "Enter" && S.level.next) goToLevel(S.level.next);
    return;
  }
  const k = e.key.toLowerCase();
  const P = S.picking;
  if (P) {
    // Options sit in a 2-wide grid: ←/→ step along, ↑/↓ move a row.
    const n = P.choices.length;
    if (k === "arrowleft") P.idx = (P.idx + n - 1) % n;
    else if (k === "arrowright") P.idx = (P.idx + 1) % n;
    else if (k === "arrowup") P.idx = (P.idx + n - 2) % n;
    else if (k === "arrowdown") P.idx = (P.idx + 2) % n;
    else if (k === "enter" || k === "a" || k === " ") return resolve(P.slot, P.choices[P.idx].move);
    else if (k === "escape" || k === "b" || k === "backspace") S.picking = S.active = null;
    else return;
    e.preventDefault();
    return render();
  }
  const n = hand().length;
  S.mouse = false;
  if (k === "arrowleft" || k === "l") select(S.sel < 0 ? n - 1 : (S.sel + n - 1) % n);
  else if (k === "arrowright" || k === "r") select(S.sel < 0 ? 0 : (S.sel + 1) % n);
  else if (k === "enter" || k === "a" || k === " ") startPlay();
  else if (k === "b" || k === "backspace") undo();
  else return;
  e.preventDefault();
});

// Hovering a card focuses it; anywhere else, nothing is focused.
document.addEventListener("mouseover", (e) => {
  S.mouse = true;
  const w = e.target.closest(".hit");
  select(w ? +w.dataset.i : -1);
});
$("hand").addEventListener("click", (e) => {
  // While choosing, clicking the card in the middle (or the hand) puts it back.
  if (S.picking && e.target.closest(".hit, .card-slot.centred")) { S.picking = S.active = null; render(); return; }
  const w = e.target.closest(".hit");
  if (!w) return;
  select(+w.dataset.i);
  startPlay();
});
$("pickOptions").addEventListener("click", (e) => {
  const b = e.target.closest(".pick-opt");
  if (b) resolve(S.picking.slot, S.picking.choices[+b.dataset.i].move);
});
$("pickOptions").addEventListener("mouseover", (e) => {
  const b = e.target.closest(".pick-opt");
  if (b && S.picking.idx !== +b.dataset.i) { S.picking.idx = +b.dataset.i; render(); }
});
$("undoBtn").onclick = undo;
$("prevLevel").onclick = () => goToLevel(S.level.prev);
$("nextLevel").onclick = () => goToLevel(S.level.next);
$("nextBtn").onclick = () => goToLevel(S.level.next);
$("mapBtn").onclick = () => { location.href = "/"; };
$("replayBtn").onclick = async () => {
  $("win").classList.add("hidden");
  S.played = [];
  S.sel = -1;
  S.active = null;
  S.result = await check([]);
  render();
};

(async function init() {
  S.level = await fetch(`/api/level/${LEVEL_ID}`).then((r) => r.json());
  // Rule and theorem cards are built from what they state.
  for (const [id, info] of Object.entries(S.level.lemmas)) CARDS[id] = lemmaCard(info);
  for (const [id, info] of Object.entries(S.level.scripts)) CARDS[id] = scriptCard(id, info);
  S.result = await check([]);
  render();
})();
