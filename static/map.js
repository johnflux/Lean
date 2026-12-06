// The map: first every game, dealt out as cards; then a game's worlds,
// laid out by what builds on what, each opening into its levels. Progress
// lives in this browser only (see progress.js). The front page is our own
// game, Lean Cards; ?game=… picks another, and ?others lists the rest (the
// imported games, not yet tested with cards).

const $ = (id) => document.getElementById(id);
const esc = (s) => String(s ?? "").replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const play = (id) => `play.html?level=${encodeURIComponent(id)}`;
const asset = (g, path) => `/game-assets/${encodeURIComponent(g.id)}/${path.split("/").map(encodeURIComponent).join("/")}`;
// A game's cover: ours is one of our own files; the others come from the game
// — a copy the size it's shown (some are thousands of pixels wide, megabytes;
// 720 is the card's width on a sharp screen).
const coverURL = (g) => g.id === "leancards" ? `/${g.cover}` : `${asset(g, g.cover)}?w=720`;
const calm = matchMedia("(prefers-reduced-motion: reduce)").matches;
const store = {
  get: (k) => { try { return localStorage.getItem(k); } catch { return null; } },
  set: (k, v) => { try { localStorage.setItem(k, v); } catch { /* not remembered */ } },
};
// Each game has a colour of its own, picked from its name.
const ACCENTS = ["#eac66e", "#7cc4f5", "#b69cff", "#6fd68a", "#f39c7a", "#5fd6c8", "#f0a5d0", "#9fd36b"];
const accent = (id) => id === "leancards" ? ACCENTS[0] : ACCENTS[1 + [...id].reduce((h, c) => (h * 31 + c.charCodeAt(0)) >>> 0, 7) % (ACCENTS.length - 1)];

let GAMES = null;

// (the starfield behind everything: stars.js)

// ---------- choosing a game ----------

function showHome() {
  document.title = "Lean Cards";
  document.body.classList.remove("game-open");
  $("gameView").classList.add("hidden");
  $("home").classList.remove("hidden");
  closePanel();
  const solved = solvedLevels();
  const deck = $("deck");
  deck.classList.remove("leaving");
  const others = GAMES.filter((g) => g.id !== "leancards");
  deck.innerHTML = others.map((g, i) => {
    const done = g.levels.filter((id) => solved.has(id)).length;
    // The cover whole, never cropped; a blurred copy of it fills any space
    // its shape leaves.
    const art = g.cover
      ? `<img class="fill" src="${coverURL(g)}" alt="" loading="lazy"><img class="main" src="${coverURL(g)}" alt="" loading="lazy">`
      : `<div class="glyph">∀</div>`;
    return `<a class="game-card ${g.id === "leancards" ? "ours" : ""}" href="?game=${encodeURIComponent(g.id)}" data-game="${esc(g.id)}"
        style="--i:${i}; --accent:${accent(g.id)}">
        <div class="game-art">${art}</div>
        <div class="game-body">
          <div class="game-name">${esc(g.title)}</div>
          <div class="game-cap">${esc(g.caption)}</div>
          <div class="game-foot">
            <span>${g.worlds} worlds · ${g.levels.length} levels</span>
            ${g.id === "leancards" ? `<span class="badge">our own</span>` : ""}
          </div>
          <div class="bar" title="${done} of ${g.levels.length} solved"><i data-w="${100 * done / g.levels.length}"></i></div>
        </div>
      </a>`;
  }).join("");
  requestAnimationFrame(() => deck.querySelectorAll(".bar i").forEach((b) => { b.style.width = `${b.dataset.w}%`; }));

  // Pick up where you left off.
  const last = store.get("leancards.lastLevel");
  const r = $("resume");
  const g = last && others.find((x) => x.levels.includes(last));
  r.classList.toggle("hidden", !g);
  if (g) {
    r.href = play(last);
    r.innerHTML = `Continue playing<span>${esc(g.title)}</span>`;
  }
}

// Cards lean towards the mouse, with a shine where it is.
document.addEventListener("pointermove", (e) => {
  const card = e.target.closest?.(".game-card");
  document.querySelectorAll(".game-card.tilted").forEach((c) => {
    if (c !== card) { c.classList.remove("tilted"); c.style.setProperty("--rx", "0deg"); c.style.setProperty("--ry", "0deg"); }
  });
  if (!card || calm || $("deck").classList.contains("leaving")) return;
  const r = card.getBoundingClientRect();
  const x = (e.clientX - r.left) / r.width, y = (e.clientY - r.top) / r.height;
  card.classList.add("tilted");
  card.style.animation = "none"; // (dealt already: let the tilt take over)
  card.style.setProperty("--ry", `${(x - .5) * 16}deg`);
  card.style.setProperty("--rx", `${(.5 - y) * 12}deg`);
  // the sheen slides the other way, like light on a tilting card
  card.style.setProperty("--sx", `${(1 - x) * 100}%`);
  card.style.setProperty("--sy", `${(1 - y) * 100}%`);
});

// Choosing one: it comes forward, the others fall away, then its worlds.
document.addEventListener("click", (e) => {
  const card = e.target.closest(".game-card");
  if (!card || e.metaKey || e.ctrlKey) return;
  e.preventDefault();
  const deck = $("deck");
  const r = card.getBoundingClientRect();
  card.style.setProperty("--tx", `${innerWidth / 2 - (r.left + r.width / 2)}px`);
  card.style.setProperty("--ty", `${innerHeight / 2 - (r.top + r.height / 2)}px`);
  card.classList.add("chosen");
  deck.classList.add("leaving");
  setTimeout(() => go(card.dataset.game), calm ? 0 : 520);
});

// (null: the list of other games; ours is the front page, "/")
function go(gameId) {
  history.pushState({}, "", gameId === "leancards" ? "/" : gameId ? `?game=${encodeURIComponent(gameId)}` : "?others");
  route();
}
addEventListener("popstate", route);
$("backHome").addEventListener("click", (e) => { e.preventDefault(); go(null); });
$("othersLink").addEventListener("click", (e) => { e.preventDefault(); go(null); });
$("homeBack").addEventListener("click", (e) => { e.preventDefault(); go("leancards"); });

// ---------- a game's worlds ----------

let GAME = null;
let NUMBER = {};    // world id -> its number on the map
let SELECTED = null; // the world shown in the bar along the bottom
let STATES = {};    // world id -> {n, done, broken, complete}

async function showGame(gameId) {
  GAME = await fetch(`/api/levels?game=${encodeURIComponent(gameId)}`).then((r) => r.json());
  if (GAME.error) return go("leancards");
  // (ours: a way to the others; theirs: back to the list of them)
  $("backHome").classList.toggle("hidden", gameId === "leancards");
  $("othersLink").classList.toggle("hidden", gameId !== "leancards");
  store.set("leancards.lastGame", gameId);
  PROSE_BASE = gameId === "leancards" ? "" : `/game-assets/${encodeURIComponent(gameId)}`;
  document.title = `${GAME.title} · Lean Cards`;
  document.documentElement.style.setProperty("--accent", accent(gameId));
  $("home").classList.add("hidden");
  $("gameView").classList.remove("hidden");
  document.body.classList.add("game-open");
  scrollTo(0, 0);
  $("gameTitle").textContent = GAME.title;
  $("gameIntro").innerHTML = proseHTML(GAME.summary || GAME.caption_long || GAME.caption || "");
  const pill = $("prereqPill");
  pill.textContent = GAME.prereq || "";
  pill.classList.toggle("hidden", !GAME.prereq);
  drawEmblem(GAME.emblem ?? { glyph: GAME.title[0], orbit: "" });
  fillAbout();

  const solved = solvedLevels();
  const all = GAME.worlds.flatMap(mainLevels);
  $("gameProgress").textContent = `${all.filter((l) => solved.has(l.id)).length} / ${all.length} solved`;
  SELECTED = null;
  drawMap({ centre: true });
}

// The game's emblem: its glyph, ringed, with characters in orbit.
function drawEmblem({ glyph, orbit }) {
  const chars = [...(orbit ?? "")];
  const rings = [19, 26, 33, 40, 47, 54].map((r, i) =>
    `<circle r="${r}" fill="none" stroke="var(--gold)" stroke-opacity="${(0.35 - i * 0.04).toFixed(2)}"/>`).join("");
  const around = chars.map((c, i) => {
    const a = (i / chars.length) * 2 * Math.PI - Math.PI / 2;
    return `<text x="${(43 * Math.cos(a)).toFixed(1)}" y="${(43 * Math.sin(a) + 3.5).toFixed(1)}" style="--k:${i}">${esc(c)}</text>`;
  }).join("");
  const size = [...glyph].length > 1 ? 26 : 40;
  $("emblem").innerHTML = `${rings}<g class="orbit">${around}</g>
    <text class="glyph" y="${size * 0.34}" font-size="${size}">${esc(glyph)}</text>`;
}

// ---------- the constellation ----------

// A world's symbol: the one we gave it, else one from its name, else its number.
const SYMBOLS = [[/lecture|pset|problem/i, null], [/tutorial|rules?\b/i, "="], [/adv.*add|cancel/i, "a+b"], [/addition|\badd\b|sum\b/i, "+"],
  [/adv.*mul/i, "a·b"], [/multipl/i, "×"], [/power|expon/i, "xⁿ"], [/implic|\bimp/i, "⇒"], [/\bor\b/i, "∨"],
  [/\band\b/i, "∧"], [/\bnot\b|negat/i, "¬"], [/iff|equival/i, "↔"], [/less|order|≤/i, "≤"], [/subset/i, "⊆"],
  [/union/i, "∪"], [/intersect/i, "∩"], [/complement/i, "ᶜ"], [/divis|divid/i, "∣"], [/congru|mod/i, "≡"],
  [/gcd|euclid/i, "gcd"], [/prime/i, "p"], [/induct/i, "n+1"], [/limit|converg|sequen/i, "lim"],
  [/series/i, "∑"], [/triple/i, "∭"], [/double/i, "∬"], [/integral|integr/i, "∫"], [/stokes|green|gauss|path/i, "∮"],
  [/partial|deriv/i, "∂"], [/gradient|mountain/i, "∇"], [/optimi/i, "max"], [/vector|space/i, "v⃗"],
  [/curve/i, "γ"], [/coordinat|polar/i, "θ"], [/field/i, "F⃗"], [/surface/i, "S"], [/landscape|multivar/i, "f(x,y)"],
  [/quantif|forall/i, "∀"], [/exist/i, "∃"], [/function|map/i, "f"], [/inverse/i, "f⁻¹"], [/matri/i, "[ ]"],
  [/linear/i, "λ"], [/inner|product/i, "⟨,⟩"], [/independ|span|basis/i, "span"], [/set/i, "∈"],
  [/logic|proposition/i, "P"], [/real/i, "ℝ"], [/complet|cauchy/i, "ε"], [/continu/i, "δ"],
  [/knight|knave|island/i, "♞"], [/behavior|behaviour|machine|automat/i, "⟳"], [/specif/i, "{P}"],
  [/propert|invariant/i, "∀"], [/verif/i, "✓"], [/refine/i, "⊑"], [/betweenness|between/i, "A*B"], [/plane|separat/i, "ℓ"]];
function worldSymbol(w) {
  const meta = GAME.world_meta?.[w.id];
  if (meta?.symbol) return meta.symbol;
  const name = `${w.id} ${w.world}`;
  for (const [re, sym] of SYMBOLS) if (re.test(name)) return sym ?? String(NUMBER[w.id]);
  return String(NUMBER[w.id]);
}
// …and a line saying what it's about: ours, else the start of its introduction.
function worldSubtitle(w) {
  const meta = GAME.world_meta?.[w.id];
  if (meta?.subtitle) return meta.subtitle;
  const plain = (w.blurb || w.introduction || "").replace(/[#*_`>$]/g, "").replace(/\[([^\]]*)\]\([^)]*\)/g, "$1")
    .replace(/\s+/g, " ").trim();
  const m = plain.match(/^.{12,140}?[.!?](\s|$)/);
  return m ? m[0].trim() : plain.slice(0, 120) + (plain.length > 120 ? "…" : "");
}

// Worlds go in columns, left to right: each one after every world it builds
// on. A world alone in its column sways up and down, so a chain of worlds
// winds across like a path. (A game without arrows is one long chain.)
const COL = 200, ROW = 150;
function layout() {
  const worlds = GAME.worlds;
  let edges = GAME.dependencies ?? [];
  if (!edges.length) edges = worlds.slice(1).map((w, i) => [worlds[i].id, w.id]);
  // (a world that says nothing about what it builds on — say a problem set —
  // follows the world before it, so it doesn't pile up at the start)
  edges = [...edges, ...worlds.slice(1).filter((w) => !edges.some(([, b]) => b === w.id))
    .map((w) => [worlds[worlds.indexOf(w) - 1].id, w.id])];
  // (a game with side worlds: the main road in a row, each side world just
  // off the world it branches from, above or below by turns)
  if (GAME.side?.length) return sideLayout(worlds, edges);
  const col = {};
  const colOf = (id, seen = new Set()) => {
    if (col[id] !== undefined) return col[id];
    if (seen.has(id)) return 0; // (a cycle: shouldn't happen)
    seen.add(id);
    const before = edges.filter(([, b]) => b === id).map(([a]) => colOf(a, seen) + 1);
    return (col[id] = Math.max(0, ...before));
  };
  worlds.forEach((w) => colOf(w.id));
  const cols = [...new Set(Object.values(col))].sort((a, b) => a - b).map((c) => worlds.filter((w) => col[w.id] === c));
  // Within a column, each world sits level with the worlds it builds on (the
  // average of their places), so paths cross as little as they can.
  const place = {};
  cols.forEach((ws) => {
    const pull = (w) => {
      const ps = edges.filter(([, b]) => b === w.id).map(([a]) => place[a]).filter((x) => x !== undefined);
      return ps.length ? ps.reduce((x, y) => x + y, 0) / ps.length : 0;
    };
    ws.sort((a, b) => pull(a) - pull(b));
    ws.forEach((w, i) => { place[w.id] = i - (ws.length - 1) / 2; });
  });
  const tallest = Math.max(...cols.map((ws) => ws.length));
  const height = Math.max($("worldMap").clientHeight, tallest * ROW + 140);
  const mid = height / 2 - 14;
  const sway = Math.min(70, (height - 200) / 3);
  const pos = {};
  cols.forEach((ws, ci) => ws.forEach((w) => {
    const wave = ws.length === 1 ? Math.sin(ci * 1.35) * sway : 0;
    pos[w.id] = { x: 130 + ci * COL, y: mid + place[w.id] * ROW + wave, col: ci };
  }));
  const number = Object.fromEntries(cols.flat().map((w, i) => [w.id, i + 1]));
  return { edges, pos, number, width: 260 + (cols.length - 1) * COL, height };
}

function sideLayout(worlds, edges) {
  const side = new Set(GAME.side), core = worlds.filter((w) => !side.has(w.id));
  const height = Math.max($("worldMap").clientHeight, 2.4 * ROW + 140), mid = height / 2 - 30;
  const sway = Math.min(30, (height - 200) / 5);
  const pos = {}, number = {};
  core.forEach((w, ci) => { pos[w.id] = { x: 130 + ci * COL, y: mid + Math.sin(ci * 1.35) * sway, col: ci }; });
  let flip = -1;
  worlds.filter((w) => side.has(w.id)).forEach((w) => {
    const from = pos[edges.find(([, b]) => b === w.id)?.[0]] ?? pos[core[0].id];
    pos[w.id] = { x: from.x + COL / 2, y: from.y + flip * ROW * 0.8, col: from.col + 0.5 };
    flip = -flip;
  });
  // (numbered along the road, a side world just after the one it leaves from)
  [...worlds].sort((a, b) => pos[a.id].col - pos[b.id].col).forEach((w, i) => { number[w.id] = i + 1; });
  return { edges, pos, number, width: 260 + (core.length - 1) * COL, height };
}

// (bonus levels are optional: not counted, and never the one to do next)
function mainLevels(w) { return w.levels.filter((l) => !l.bonus); }
function worldState(w, solved) {
  const main = mainLevels(w);
  const n = main.length, done = main.filter((l) => solved.has(l.id)).length;
  const broken = main.filter((l) => l.broken).length;
  return { n, done, broken, complete: n > 0 && done + broken >= n && done > 0 };
}

function drawMap({ centre = false } = {}) {
  const solved = solvedLevels();
  const { edges, pos, number, width, height } = layout();
  NUMBER = number;
  STATES = Object.fromEntries(GAME.worlds.map((w) => [w.id, worldState(w, solved)]));
  // The world to do next: the first unfinished one whose foundations are done.
  const ready = (w) => edges.filter(([, b]) => b === w.id).every(([a]) => STATES[a]?.complete);
  const nextWorld = GAME.worlds.find((w) => !STATES[w.id].complete && ready(w)) ?? GAME.worlds.find((w) => !STATES[w.id].complete);
  if (!SELECTED) SELECTED = (nextWorld ?? GAME.worlds[0]).id;
  $("mapCanvas").style.width = `${width}px`;
  $("mapCanvas").style.height = `${height}px`;
  $("nodes").innerHTML = GAME.worlds.map((w) => {
    const s = STATES[w.id], p = pos[w.id], sym = worldSymbol(w);
    const cls = [s.complete ? "complete" : "", w === nextWorld ? "next" : "", s.broken === s.n ? "unavailable" : "",
      w.id === SELECTED ? "selected" : ""].join(" ");
    const fit = [...sym].length > 3 ? "long" : [...sym].length > 1 ? "mid" : "";
    return `<button class="world-node ${cls}" data-world="${esc(w.id)}" style="left:${p.x}px; top:${p.y}px; --d:${p.col * 90 + 120}ms; --p:${s.n ? 100 * s.done / s.n : 0}">
        <span class="orb"><span class="sym ${fit}">${esc(sym)}</span></span>
        <span class="wname">${esc(w.world)}</span>
        <span class="wcount">${s.done} / ${s.n}</span>
      </button>`;
  }).join("");
  // Paths between them; once a world is done, its paths light up in gold.
  const svg = $("paths");
  svg.setAttribute("width", width);
  svg.setAttribute("height", height);
  svg.innerHTML = `<defs><filter id="glow" x="-20%" y="-50%" width="140%" height="200%"><feGaussianBlur stdDeviation="3" result="b"/>
      <feMerge><feMergeNode in="b"/><feMergeNode in="SourceGraphic"/></feMerge></filter></defs>` +
    edges.filter(([a, b]) => pos[a] && pos[b]).map(([a, b]) => {
      const p = pos[a], q = pos[b], dx = (q.x - p.x) * 0.5;
      const d = `M${p.x},${p.y} C${p.x + dx},${p.y} ${q.x - dx},${q.y} ${q.x},${q.y}`;
      const lit = STATES[a].complete ? (STATES[b].complete ? "lit both" : "lit") : "";
      return `<path d="${d}" class="${lit}" data-col="${p.col}" ${lit ? 'filter="url(#glow)"' : ""}></path>`;
    }).join("");
  if (!calm) {
    svg.querySelectorAll("path").forEach((path) => {
      path.style.setProperty("--len", path.getTotalLength());
      path.style.setProperty("--d", `${path.dataset.col * 90 + 60}ms`);
      path.classList.add("draw");
      path.addEventListener("animationend", () => path.classList.remove("draw"), { once: true });
    });
  }
  showWorld(SELECTED, { centre, smooth: !centre });
}

// The selected world: its node lit, the bar along the bottom saying what it
// is, and the map turned to it.
function showWorld(id, { centre = true, smooth = true } = {}) {
  const w = GAME.worlds.find((x) => x.id === id);
  if (!w) return;
  SELECTED = id;
  document.querySelectorAll(".world-node").forEach((n) => n.classList.toggle("selected", n.dataset.world === id));
  const s = STATES[id] ?? worldState(w, solvedLevels());
  const solved = solvedLevels();
  const next = mainLevels(w).find((l) => !solved.has(l.id) && !l.broken);
  $("wbTitle").textContent = w.world;
  $("wbSub").textContent = worldSubtitle(w);
  $("wbProgress").textContent = `${s.done} / ${s.n}`;
  const b = $("wbBegin");
  const first = next ?? w.levels.find((l) => !l.broken) ?? w.levels[0];
  b.href = first ? play(first.id) : "#";
  b.textContent = s.complete ? "Play again ›" : s.done ? "Continue ›" : "Begin world ›";
  b.classList.toggle("hidden", !first);
  if (centre) centreOn(id, smooth);
}

function centreOn(id, smooth) {
  const node = document.querySelector(`.world-node[data-world="${CSS.escape(id)}"]`);
  const map = $("worldMap");
  if (!node) return;
  const x = parseFloat(node.style.left), y = parseFloat(node.style.top);
  map.scrollTo({ left: x - map.clientWidth / 2, top: y - map.clientHeight / 2, behavior: smooth && !calm ? "smooth" : "auto" });
}

// Pan by dragging (a click without a drag still picks a world), or scroll
// sideways with the wheel.
(function pan() {
  const map = $("worldMap");
  let drag = null;
  map.addEventListener("pointerdown", (e) => {
    if (e.button !== 0) return;
    drag = { x: e.clientX, y: e.clientY, left: map.scrollLeft, top: map.scrollTop, moved: false };
  });
  addEventListener("pointermove", (e) => {
    if (!drag) return;
    const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
    if (!drag.moved && Math.hypot(dx, dy) < 5) return;
    drag.moved = true;
    map.classList.add("panning");
    map.scrollLeft = drag.left - dx;
    map.scrollTop = drag.top - dy;
  });
  addEventListener("pointerup", () => {
    if (drag?.moved) setTimeout(() => map.classList.remove("panning"), 0);
    map.dataset.dragged = drag?.moved ? "1" : "";
    drag = null;
  });
  map.addEventListener("wheel", (e) => {
    // (a plain wheel turns the map sideways, when it can't scroll down)
    if (Math.abs(e.deltaX) < Math.abs(e.deltaY) && map.scrollHeight <= map.clientHeight + 1) {
      map.scrollLeft += e.deltaY;
      e.preventDefault();
    }
  }, { passive: false });
})();

let resizeTimer;
addEventListener("resize", () => {
  clearTimeout(resizeTimer);
  resizeTimer = setTimeout(() => { if (GAME && !$("gameView").classList.contains("hidden")) drawMap({ centre: true }); }, 150);
});

$("wbLevels").addEventListener("click", () => openPanel(SELECTED));

// About the game: everything past the header — what to know first, and the
// game's own full introduction and info, one click away.
function fillAbout() {
  const intro = GAME.summary || GAME.caption_long || GAME.caption || "";
  const before = GAME.before || GAME.prerequisites || "";
  const more = [GAME.introduction, GAME.info].filter((t) => t && t.trim());
  $("aboutBody").innerHTML = `
    <h2 class="about-title">${esc(GAME.title)}</h2>
    <div class="about-lead prose">${proseHTML(intro)}</div>
    ${before ? `<h3 class="about-sec">Before you begin</h3><div class="about-before prose">${proseHTML(before)}</div>` : ""}
    ${more.length ? `<details class="about-more"><summary>More from the game</summary>
      <div class="prose">${more.map((t) => proseHTML(t)).join("<hr>")}</div></details>` : ""}`;
}
function openAbout() {
  $("aboutPanel").classList.add("open");
  $("aboutPanel").setAttribute("aria-hidden", "false");
  $("aboutPanel").scrollTop = 0;
  $("scrim").classList.add("on");
}
$("aboutBtn").addEventListener("click", openAbout);
$("closeAbout").addEventListener("click", closePanel);

// ---------- a world's panel ----------

// Clicking a world picks it (clicking the picked one again shows its levels).
$("nodes").addEventListener("click", (e) => {
  const n = e.target.closest(".world-node");
  if (!n || $("worldMap").dataset.dragged) return;
  if (n.dataset.world === SELECTED) openPanel(SELECTED);
  else showWorld(n.dataset.world);
});

function openPanel(worldId) {
  const w = GAME.worlds.find((x) => x.id === worldId);
  if (!w) return;
  const solved = solvedLevels();
  const s = worldState(w, solved);
  const next = mainLevels(w).find((l) => !solved.has(l.id) && !l.broken);
  $("panelTitle").textContent = w.world;
  $("panelNum").textContent = s.complete ? "✓" : worldSymbol(w);
  $("panelRing").style.setProperty("--p", s.n ? 100 * s.done / s.n : 0);
  // Bonus levels aren't listed: each one solved is a blue star on the level it branches off
  const stars = starsWon(), bonusOf = new Map();
  let parent = null;
  for (const l of w.levels) {
    if (!l.bonus) { parent = l; bonusOf.set(l, []); } else if (parent) bonusOf.get(parent).push(l);
  }
  const main = mainLevels(w);
  const gold = main.reduce((t, l) => t + (solved.has(l.id) ? stars[l.id] || 0 : 0), 0);
  const blue = w.levels.filter((l) => l.bonus && solved.has(l.id)).length;
  $("panelProgress").textContent = `${s.done} of ${s.n} levels solved` + (gold ? ` · ${gold} ★` : "")
    + (blue ? ` · ${Math.round(100 * blue / w.levels.filter((l) => l.bonus).length)}% bonus` : "") + (s.broken ? ` · ${s.broken} can't run here` : "");
  const pb = $("panelPlay");
  pb.classList.toggle("hidden", !next);
  if (next) {
    pb.href = play(next.id);
    pb.innerHTML = s.done ? `Continue: ${esc(next.title)}` : `Start: ${esc(next.title)}`;
  }
  $("panelLevels").innerHTML = main.map((l, i) => {
    const n = solved.has(l.id) ? stars[l.id] || 0 : 0;
    const extra = (bonusOf.get(l) || []).filter((b) => solved.has(b.id));
    const gl = n ? [1, 2, 3].map((k) => `<i class="${k <= n ? "on" : ""}">★</i>`).join("") : "";
    const bl = extra.map((b) => `<i class="bonus" title="Bonus: ${esc(b.title)}">★</i>`).join("");
    const won = gl || bl ? `<span class="lstars"${n ? ` title="Best: ${n} of 3 stars"` : ""}>${gl}${bl}</span>` : "";
    const cls = solved.has(l.id) ? "solved" : l === next ? "next" : l.broken ? "broken" : "";
    const title = l.broken ? `Can't be checked on this version of Lean: ${l.broken}` : l.learn;
    return `<a class="level-step ${cls}" href="${play(l.id)}" title="${esc(title)}" style="--i:${i}">
        <span class="dot">${solved.has(l.id) ? "✓" : l.number}</span>
        <span class="lt">${esc(l.title)}${l.theorem ? `<small>proves ${esc(l.theorem)}</small>` : ""}</span>
        ${won}
      </a>`;
  }).join("");
  $("panelIntro").innerHTML = proseHTML(w.introduction || w.blurb || "");
  $("worldPanel").classList.add("open");
  $("worldPanel").setAttribute("aria-hidden", "false");
  $("worldPanel").scrollTop = 0;
  $("scrim").classList.add("on");
}

function closePanel() {
  $("aboutPanel").classList.remove("open");
  $("aboutPanel").setAttribute("aria-hidden", "true");
  $("worldPanel").classList.remove("open");
  $("worldPanel").setAttribute("aria-hidden", "true");
  $("scrim").classList.remove("on");
}
$("closePanel").addEventListener("click", closePanel);
$("scrim").addEventListener("click", closePanel);
addEventListener("keydown", (e) => { if (e.key === "Escape") closePanel(); });

// ---------- which screen ----------

async function route() {
  if (!GAMES) GAMES = await fetch("/api/games").then((r) => r.json());
  await PROSE_READY;
  const q = new URLSearchParams(location.search);
  if (q.has("others")) showHome(); else showGame(q.get("game") || "leancards");
}
route();
