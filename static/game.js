// Lean Cards client. All proof checking happens on the server, in real Lean.
const LEVEL_ID = new URLSearchParams(location.search).get("level") || "tutorial-2";

const CARDS = {
  rw: {
    name: "rw",
    art: "a = b  ⟶  a′ = b′",
    text: "Rewrite using an equality.",
    sub: "Choose h or ← h from assumptions.",
    // One option per equality assumption, each direction.
    options: (goal) =>
      goal.hyps
        .filter((g) => g.type.includes(" = "))
        .flatMap((g) => g.names)
        .flatMap((n) => [
          { label: `use ${n}`, move: { card: "rw", hyp: n } },
          { label: `use ← ${n}`, move: { card: "rw", hyp: n, reverse: true } },
        ]),
  },
  rfl: {
    name: "rfl",
    art: "A = A",
    text: "Close goals of the form A = A.",
    sub: "",
    options: () => [{ label: "play rfl", move: { card: "rfl" } }],
  },
};

const S = {
  level: null,
  moves: [],      // card plays accepted so far
  result: null,   // server result for S.moves
  cardIdx: 0,
  optIdx: 0,
  previews: new Map(), // JSON(moves) -> server result
  busy: false,
};

const $ = (id) => document.getElementById(id);
const esc = (s) => s.replace(/[&<>]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;" })[c]);

async function check(moves) {
  const key = JSON.stringify(moves);
  if (!S.previews.has(key)) {
    S.previews.set(key, fetch("/api/check", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ level: LEVEL_ID, moves }),
    }).then((r) => r.json()));
  }
  return S.previews.get(key);
}

function currentGoal() {
  return S.result && S.result.goals && S.result.goals[0];
}

function currentOptions() {
  const goal = currentGoal();
  if (!goal) return [];
  return CARDS[S.level.hand[S.cardIdx]].options(goal);
}

function render() {
  const L = S.level;
  $("world").textContent = L.world;
  $("levelTitle").textContent = `${L.number}/${L.total}: ${L.title}`;
  $("hint").textContent = L.hint;
  $("steps").innerHTML = L.steps
    .map((s, i) => `<li class="${i < S.moves.length ? "done" : i === S.moves.length ? "now" : ""}">${esc(s)}</li>`)
    .join("");

  const goal = currentGoal();
  const hyps = goal ? goal.hyps : [];
  const chip = (n, t) => `<span class="chip"><b>${esc(n)}</b> : ${esc(t)}</span>`;
  $("vars").innerHTML = hyps.filter((h) => !h.type.includes(" ")).flatMap((h) => h.names.map((n) => chip(n, h.type))).join("");
  $("assumptions").innerHTML = hyps.filter((h) => h.type.includes(" ")).flatMap((h) => h.names.map((n) => chip(n, h.type))).join("");
  $("script").textContent = S.result ? S.result.tactics.join("\n") || "(nothing yet)" : "";

  $("goal").innerHTML = S.result?.solved
    ? `<span class="solved">No goals — proof complete ✓</span>`
    : goal ? esc(goal.target) : "…";
  if (S.result && S.result.goals && S.result.goals.length > 1) {
    $("goal").innerHTML += `<div class="more-goals">+${S.result.goals.length - 1} more goal(s)</div>`;
  }

  // Hand
  $("hand").innerHTML = L.hand
    .map((id, i) => {
      const c = CARDS[id];
      return `<div class="card ${i === S.cardIdx ? "selected" : ""}" data-i="${i}">
        <div class="card-name">${c.name}</div>
        <div class="card-art">${esc(c.art)}</div>
        <div class="card-text">${esc(c.text)}</div>
        <div class="card-sub">${esc(c.sub)}</div>
      </div>`;
    })
    .join("");

  // Choices for the selected card
  const opts = currentOptions();
  S.optIdx = Math.min(S.optIdx, Math.max(0, opts.length - 1));
  $("choicesLabel").textContent = `${CARDS[L.hand[S.cardIdx]].name} choices`;
  $("choices").innerHTML = opts
    .map((o, i) => `<button class="choice ${i === S.optIdx ? "selected" : ""}" data-i="${i}">${esc(o.label)}</button>`)
    .join("");
  renderPreview();
}

async function renderPreview() {
  const opt = currentOptions()[S.optIdx];
  const el = $("preview");
  if (!opt) { el.textContent = ""; return; }
  el.textContent = "checking with Lean…";
  el.className = "preview-goal";
  const want = JSON.stringify([...S.moves, opt.move]);
  const r = await check([...S.moves, opt.move]);
  // Ignore stale answers if the selection moved on.
  const now = currentOptions()[S.optIdx];
  if (!now || JSON.stringify([...S.moves, now.move]) !== want) return;
  if (!r.ok) { el.textContent = "✗ " + r.error.split("\n")[0]; el.className = "preview-goal bad"; }
  else if (r.solved) { el.textContent = "✓ closes the goal"; el.className = "preview-goal good"; }
  else { el.textContent = r.goals[0].target; }
}

async function play() {
  const opt = currentOptions()[S.optIdx];
  if (!opt || S.busy) return;
  S.busy = true;
  const r = await check([...S.moves, opt.move]);
  S.busy = false;
  if (!r.ok) return toast(r.error);
  S.moves.push(opt.move);
  S.result = r;
  S.optIdx = 0;
  render();
  if (r.solved) {
    $("winScript").textContent = r.tactics.join("\n");
    $("win").classList.remove("hidden");
  }
}

async function undo() {
  if (!S.moves.length || S.busy) return;
  S.moves.pop();
  S.result = await check(S.moves);
  render();
}

function toast(msg) {
  const t = $("toast");
  t.textContent = msg;
  t.classList.remove("hidden");
  clearTimeout(toast.timer);
  toast.timer = setTimeout(() => t.classList.add("hidden"), 5000);
}

function scrollHand(d) {
  const n = S.level.hand.length;
  S.cardIdx = (S.cardIdx + d + n) % n;
  S.optIdx = 0;
  render();
}

function moveChoice(d) {
  const n = currentOptions().length;
  if (!n) return;
  S.optIdx = (S.optIdx + d + n) % n;
  render();
}

document.addEventListener("keydown", (e) => {
  if (!$("win").classList.contains("hidden")) return;
  const k = e.key.toLowerCase();
  if (k === "arrowleft" || k === "l") scrollHand(-1);
  else if (k === "arrowright" || k === "r") scrollHand(1);
  else if (k === "arrowup") moveChoice(-1);
  else if (k === "arrowdown") moveChoice(1);
  else if (k === "a" || k === "enter" || k === " ") play();
  else if (k === "b" || k === "backspace") undo();
  else return;
  e.preventDefault();
});

$("hand").addEventListener("click", (e) => {
  const c = e.target.closest(".card");
  if (!c) return;
  const i = +c.dataset.i;
  if (i === S.cardIdx) return play();
  S.cardIdx = i; S.optIdx = 0; render();
});
$("choices").addEventListener("click", (e) => {
  const b = e.target.closest(".choice");
  if (!b) return;
  S.optIdx = +b.dataset.i; render();
});
$("playBtn").onclick = play;
$("backBtn").onclick = undo;
$("scrollBtn").onclick = () => scrollHand(1);
$("choiceBtn").onclick = () => moveChoice(1);
$("replayBtn").onclick = async () => {
  $("win").classList.add("hidden");
  S.moves = [];
  S.cardIdx = 0;
  S.result = await check([]);
  render();
};

(async function init() {
  S.level = await fetch(`/api/level/${LEVEL_ID}`).then((r) => r.json());
  S.result = await check([]);
  render();
})();
