// Lean Cards client. All proof checking happens on the server, in real Lean.
const LEVEL_ID = new URLSearchParams(location.search).get("level") || "tutorial-1";
const goToLevel = (id) => id && (location.search = `?level=${encodeURIComponent(id)}`);

const isEquality = (h) => h.type.includes(" = ");

// Each card: what it says, and which choices you pick from when you play it.
const CARDS = {
  rw: {
    name: "rw",
    title: "Swap",
    art: "▲ ⇄ ●",
    text: "Swap something for what it equals.",
    // Every equality fact, both ways round.
    choices: (goal) =>
      goal.hyps.filter(isEquality).flatMap((h) => {
        const [lhs, rhs] = h.type.split(" = ");
        return h.names.flatMap((n) => [
          { fact: n, from: lhs, label: `${lhs} → ${rhs}`, move: { card: "rw", hyp: n } },
          { fact: n, from: rhs, label: `${rhs} → ${lhs}`, move: { card: "rw", hyp: n, reverse: true } },
        ]);
      }),
  },
  rfl: {
    name: "rfl",
    title: "Finish",
    art: "■ = ■",
    text: "Use when both sides are exactly the same.",
    choices: null,
  },
};

const S = {
  level: null,
  played: [],     // [{slot, move}] — slot is the index into level.hand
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

// Lean prints multiplication as `*`; show the proper times sign.
const pretty = (s) => s.replace(/ \* /g, " × ");

// Lean takes ~0.5s per check, so results are cached by move list, and every
// move you could make next is checked in the background (see prefetch) so a
// play usually has its answer ready before the card finishes moving.
const checks = new Map();
function check(moves) {
  const key = JSON.stringify(moves);
  if (!checks.has(key)) checks.set(key, fetchCheck(moves));
  return checks.get(key);
}

function prefetch() {
  const g = goal();
  if (!g || S.result?.solved) return;
  for (const c of hand())
    for (const opt of CARDS[c.id].choices?.(g) ?? [{ move: { card: c.id } }])
      check([...moves(), opt.move]);
}

async function fetchCheck(moves) {
  const r = await fetch("/api/check", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ level: LEVEL_ID, moves }),
  }).then((res) => res.json());
  // Prettify once here so everything shown (and matched for highlights) agrees.
  for (const g of r.goals || []) {
    g.target = pretty(g.target);
    for (const h of g.hyps) h.type = pretty(h.type);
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

const moves = () => S.played.map((p) => p.move);
const hand = () => S.level.hand.map((id, slot) => ({ id, slot })).filter((c) => !S.played.some((p) => p.slot === c.slot));
const goal = () => S.result?.goals?.[0];

// ---------- rendering ----------

function render() {
  const L = S.level;
  $("world").textContent = L.world;
  $("levelTitle").textContent = `${L.number}/${L.total}: ${L.title}`;
  $("prevLevel").disabled = !L.prev;
  $("nextLevel").disabled = !L.next;
  const step = S.result?.solved ? null : L.steps ? L.steps[S.played.length] : L.quest;
  $("quest").innerHTML = step ? `${esc(step)} <span class="hint">💡 <i>${esc(L.hint)}</i></span>` : "";

  const g = goal();
  // Once solved there are no goals left; keep showing the last known facts.
  if (g) S.hyps = g.hyps;
  const hyps = S.hyps || [];
  // Facts: purple name tag, then the statement.
  const chip = (n, t, cls = "") => `<span class="chip ${cls}"><span class="name">${esc(n)}</span><span class="colon">:</span><span>${esc(t)}</span></span>`;
  // Numbers: the name, with a fainter blue ": ℕ".
  const num = (n, t) => `<span class="chip num"><b>${esc(n)}</b><span class="type"> : ${esc(t)}</span></span>`;
  $("vars").innerHTML = hyps.filter((h) => !isEquality(h)).flatMap((h) => h.names.map((n) => num(n, h.type))).join("");
  // What lights up depends on the focused card: rw → your facts (the one being
  // used, once picking), rfl → the goal; while picking a swap, the parts of the
  // goal it would replace.
  const focus = S.busy ? null : hand()[S.sel]?.id;
  const P = S.picking;
  const choice = P && P.choices[P.idx];
  const factGlow = (n) => (choice ? (choice.fact === n ? "glow" : "") : focus === "rw" ? "glow" : "");
  $("facts").innerHTML = hyps.filter(isEquality).flatMap((h) => h.names.map((n) => chip(n, h.type, factGlow(n)))).join("");

  $("goal").classList.toggle("glow", !P && focus === "rfl" && !!g);
  $("goal").dataset.html = S.result?.solved
    ? `<span class="defeated">✓</span>`
    : g ? highlight(g.target, choice?.from) : "…";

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
  $("pickTitle").textContent = "Swap which way?";
  $("pickOptions").innerHTML = P.choices
    .map((c, i) => `<button class="pick-opt ${i === P.idx ? "selected" : ""}" data-i="${i}">
        <span class="name">${c.move.reverse ? `<span class="rev">←</span>` : ""}${esc(c.fact)}</span><span>${esc(c.label)}</span></button>`)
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
  const keep = new Map([...el.children].map((c) => [c.dataset.slot, c]));
  const fanned = cards.filter((c) => c.slot !== S.active);
  const mid = (fanned.length - 1) / 2;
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
      w.innerHTML = `<div class="card card-${esc(c.id)}">
          <div class="card-name">${esc(k.name)}</div>
          <div class="card-title">${esc(k.title)}</div>
          <div class="card-art">${esc(k.art)}</div>
          <div class="card-text">${esc(k.text)}</div>
        </div>`;
      el.appendChild(w);
    }
    const off = fi < 0 ? 0 : fi - mid;
    // The focused card leans a little towards the middle.
    const lean = i === S.sel ? -Math.sign(off) * 30 : 0;
    w.style.setProperty("--x", `${off * 170 + lean}px`);
    w.style.setProperty("--rot", `${off * 5}deg`);
    w.style.setProperty("--y", `${Math.abs(off) * Math.abs(off) * 10}px`);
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
    await sleep(700);
    $("winScript").textContent = r.tactics.join("\n");
    $("nextBtn").classList.toggle("hidden", !S.level.next);
    $("winTitle").textContent = S.level.next ? "Proved it!" : "World complete!";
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
  const w = e.target.closest(".card-slot");
  select(w ? +w.dataset.i : -1);
});
$("hand").addEventListener("click", (e) => {
  const w = e.target.closest(".card-slot");
  if (!w) return;
  if (S.picking) { S.picking = S.active = null; render(); return; }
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
  S.result = await check([]);
  render();
})();
