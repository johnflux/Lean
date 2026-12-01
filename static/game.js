// Lean Cards client. All proof checking happens on the server, in real Lean.
const LEVEL_ID = new URLSearchParams(location.search).get("level") || "tutorial-2";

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
    fail: "Nothing to swap there.",
  },
  rfl: {
    name: "rfl",
    title: "Finish",
    art: "■ = ■",
    text: "Use when both sides are exactly the same.",
    choices: null,
    fail: "The two sides aren't the same yet.",
  },
};

const S = {
  level: null,
  played: [],     // [{slot, move}] — slot is the index into level.hand
  result: null,   // server result for the moves played so far
  sel: 0,         // index into the current hand (cards not yet played)
  picking: null,  // {slot, choices, idx} while choosing a fact for a card
  busy: false,
};

const $ = (id) => document.getElementById(id);
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

// Lean prints multiplication as `*`; show the proper times sign.
const pretty = (s) => s.replace(/ \* /g, " × ");

async function check(moves) {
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
  const step = L.steps[S.played.length];
  $("quest").innerHTML = step ? `${esc(step)} <span class="hint">💡 <i>${esc(L.hint)}</i></span>` : "";

  const g = goal();
  // Once solved there are no goals left; keep showing the last known facts.
  if (g) S.hyps = g.hyps;
  const hyps = S.hyps || [];
  // Facts: purple name tag, then the statement.
  const chip = (n, t, cls = "") => `<span class="chip ${cls}"><span class="name">${esc(n)}</span> ${esc(t)}</span>`;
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
  $("goal").innerHTML = S.result?.solved
    ? `<span class="defeated">✓</span>`
    : g ? highlight(g.target, choice?.from) : "…";

  renderPick();
  renderHand();
}

function renderPick() {
  const P = S.picking;
  $("pick").classList.toggle("hidden", !P);
  if (!P) return;
  $("pickTitle").textContent = "Swap which way?";
  $("pickOptions").innerHTML = P.choices
    .map((c, i) => `<button class="pick-opt ${i === P.idx ? "selected" : ""}" data-i="${i}">
        <span class="name">${c.move.reverse ? "← " : ""}${esc(c.fact)}</span> ${esc(c.label)}</button>`)
    .join("");
}

function renderHand() {
  const cards = hand();
  S.sel = Math.min(S.sel, Math.max(0, cards.length - 1));
  const el = $("hand");
  // Keep existing card elements so CSS transitions animate between layouts.
  const keep = new Map([...el.children].map((c) => [c.dataset.slot, c]));
  const mid = (cards.length - 1) / 2;
  cards.forEach((c, i) => {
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
    const off = i - mid;
    w.style.setProperty("--x", `${off * 170}px`);
    w.style.setProperty("--rot", `${off * 5}deg`);
    w.style.setProperty("--y", `${Math.abs(off) * Math.abs(off) * 10}px`);
    w.style.zIndex = i === S.sel ? 100 : 10 + i;
    w.classList.toggle("selected", i === S.sel);
    w.classList.toggle("aiming", !!S.picking && S.picking.slot === c.slot);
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
  if (!choices.length) return toast("You have no facts to swap with.");
  S.picking = { slot: c.slot, choices, idx: 0 };
  render();
}

async function resolve(slot, move) {
  S.busy = true;
  S.picking = null;
  render();
  const w = $("hand").querySelector(`[data-slot="${slot}"]`);
  const id = S.level.hand[slot];

  // Fly the card at the enemy while Lean checks the move.
  const [r] = await Promise.all([check([...moves(), move]), flyAt(w)]);

  if (!r.ok) {
    await flyBack(w);
    S.busy = false;
    toast(CARDS[id].fail, r.error);
    return;
  }
  w.remove();
  hit();
  S.played.push({ slot, move });
  S.result = r;
  S.busy = false;
  render();
  if (r.solved) {
    await sleep(700);
    $("winScript").textContent = r.tactics.join("\n");
    $("win").classList.remove("hidden");
  }
}

function flyAt(w) {
  const card = w.querySelector(".card");
  const a = card.getBoundingClientRect();
  const b = $("goal").getBoundingClientRect();
  const dx = b.left + b.width / 2 - (a.left + a.width / 2);
  const dy = b.top + b.height / 2 - (a.top + a.height / 2);
  w.classList.add("flying");
  return card.animate(
    [
      { transform: "translate(0,0) scale(1)", opacity: 1 },
      { transform: `translate(${dx * 0.15}px, ${dy * 0.15 - 60}px) scale(1.1)`, opacity: 1, offset: 0.35 },
      { transform: `translate(${dx}px, ${dy}px) scale(0.3) rotate(20deg)`, opacity: 0 },
    ],
    { duration: 550, easing: "ease-in", fill: "forwards" },
  ).finished;
}

async function flyBack(w) {
  const card = w.querySelector(".card");
  card.getAnimations().forEach((a) => a.cancel());
  await card.animate(
    [{ transform: "translateY(-120px) scale(0.6)", opacity: 0 }, { transform: "none", opacity: 1 }],
    { duration: 350, easing: "ease-out" },
  ).finished;
  w.classList.remove("flying");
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

function toast(msg, detail) {
  const t = $("toast");
  t.textContent = msg;
  t.title = detail || "";
  t.classList.remove("hidden");
  clearTimeout(toast.timer);
  toast.timer = setTimeout(() => t.classList.add("hidden"), 3000);
}

// ---------- input ----------

function select(i) {
  if (S.picking || S.busy || i === S.sel) return;
  S.sel = i;
  render();
}

document.addEventListener("keydown", (e) => {
  if (!$("win").classList.contains("hidden")) return;
  const k = e.key.toLowerCase();
  const P = S.picking;
  if (P) {
    if (k === "arrowup" || k === "arrowleft") P.idx = (P.idx + P.choices.length - 1) % P.choices.length;
    else if (k === "arrowdown" || k === "arrowright") P.idx = (P.idx + 1) % P.choices.length;
    else if (k === "enter" || k === "a" || k === " ") return resolve(P.slot, P.choices[P.idx].move);
    else if (k === "escape" || k === "b" || k === "backspace") S.picking = null;
    else return;
    e.preventDefault();
    return render();
  }
  const n = hand().length;
  if (k === "arrowleft" || k === "l") select((S.sel + n - 1) % n);
  else if (k === "arrowright" || k === "r") select((S.sel + 1) % n);
  else if (k === "enter" || k === "a" || k === " ") startPlay();
  else if (k === "b" || k === "backspace") undo();
  else return;
  e.preventDefault();
});

$("hand").addEventListener("mouseover", (e) => {
  const w = e.target.closest(".card-slot");
  if (w) select(+w.dataset.i);
});
$("hand").addEventListener("click", (e) => {
  const w = e.target.closest(".card-slot");
  if (!w) return;
  if (S.picking) { S.picking = null; render(); return; }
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
$("replayBtn").onclick = async () => {
  $("win").classList.add("hidden");
  S.played = [];
  S.sel = 0;
  S.result = await check([]);
  render();
};

(async function init() {
  S.level = await fetch(`/api/level/${LEVEL_ID}`).then((r) => r.json());
  S.result = await check([]);
  render();
})();
