// The map: first every game, dealt out as cards; then a game's worlds,
// laid out by what builds on what, each opening into its levels. Progress
// lives in this browser only (see progress.js). ?game=… picks the game.

const $ = (id) => document.getElementById(id);
const esc = (s) => String(s ?? "").replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const play = (id) => `play.html?level=${encodeURIComponent(id)}`;
const asset = (g, path) => `/game-assets/${encodeURIComponent(g.id)}/${path.split("/").map(encodeURIComponent).join("/")}`;
// A game's cover: ours is one of our own files; the others come from the game.
const coverURL = (g) => g.id === "leancards" ? `/${g.cover}` : asset(g, g.cover);
const calm = matchMedia("(prefers-reduced-motion: reduce)").matches;
const store = {
  get: (k) => { try { return localStorage.getItem(k); } catch { return null; } },
  set: (k, v) => { try { localStorage.setItem(k, v); } catch { /* not remembered */ } },
};
// Each game has a colour of its own, picked from its name.
const ACCENTS = ["#e8c76a", "#7cc4f5", "#b69cff", "#6fd68a", "#f39c7a", "#5fd6c8", "#f0a5d0", "#9fd36b"];
const accent = (id) => id === "leancards" ? ACCENTS[0] : ACCENTS[1 + [...id].reduce((h, c) => (h * 31 + c.charCodeAt(0)) >>> 0, 7) % (ACCENTS.length - 1)];

let GAMES = null;

// ---------- the starfield behind everything ----------
(function stars() {
  const c = $("stars"), ctx = c.getContext("2d");
  let pts = [];
  const resize = () => {
    c.width = innerWidth * devicePixelRatio;
    c.height = innerHeight * devicePixelRatio;
    pts = Array.from({ length: Math.round(innerWidth * innerHeight / 5000) }, () => ({
      x: Math.random(), y: Math.random(), r: Math.random() * 1.3 + .2, t: Math.random() * 6.3, s: .3 + Math.random(),
    }));
  };
  resize();
  addEventListener("resize", resize);
  const frame = (now) => {
    ctx.clearRect(0, 0, c.width, c.height);
    for (const p of pts) {
      const a = calm ? .6 : .35 + .35 * Math.sin(p.t + now / 900 * p.s);
      const y = calm ? p.y : (p.y + now / 4e6 * p.s) % 1; // a very slow drift
      ctx.fillStyle = `rgba(220,230,255,${a})`;
      ctx.beginPath();
      ctx.arc(p.x * c.width, y * c.height, p.r * devicePixelRatio, 0, 6.3);
      ctx.fill();
    }
    if (!calm) requestAnimationFrame(frame);
  };
  requestAnimationFrame(frame);
})();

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
  deck.innerHTML = GAMES.map((g, i) => {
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
  const g = last && GAMES.find((x) => x.levels.includes(last));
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

function go(gameId) {
  history.pushState({}, "", gameId ? `?game=${encodeURIComponent(gameId)}` : "/");
  route();
}
addEventListener("popstate", route);
$("backHome").addEventListener("click", (e) => { e.preventDefault(); go(null); });

// ---------- a game's worlds ----------

let GAME = null;
let NUMBER = {}; // world id -> its number on the map

async function showGame(gameId) {
  GAME = await fetch(`/api/levels?game=${encodeURIComponent(gameId)}`).then((r) => r.json());
  if (GAME.error) return go(null);
  store.set("leancards.lastGame", gameId);
  PROSE_BASE = gameId === "leancards" ? "" : `/game-assets/${encodeURIComponent(gameId)}`;
  const meta = GAMES.find((g) => g.id === gameId) ?? {};
  document.title = `${GAME.title} · Lean Cards`;
  document.documentElement.style.setProperty("--accent", accent(gameId));
  $("home").classList.add("hidden");
  $("gameView").classList.remove("hidden");
  scrollTo(0, 0);
  $("gameName").textContent = GAME.title;
  $("gameTitle").textContent = GAME.title;
  $("gameCaption").textContent = GAME.caption ?? "";
  if (meta.cover) $("gameCover").src = coverURL(meta); else $("gameCover").removeAttribute("src");
  // The game's picture beside its title (ours has none: the ∀ card instead).
  const art = $("heroArt");
  art.classList.toggle("glyph-art", !meta.cover);
  if (meta.cover) art.src = coverURL(meta);
  else art.src = "data:image/svg+xml," + encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 140"><defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#f3dc8f"/><stop offset="1" stop-color="#c99a35"/></linearGradient></defs><rect width="100" height="140" rx="10" fill="url(#g)"/><text x="50" y="92" font-size="72" text-anchor="middle" fill="#2a1d05" font-family="Cambria Math, Georgia, serif">∀</text></svg>`);
  fillAbout();
  document.body.classList.add("game-open");

  const solved = solvedLevels();
  const all = GAME.worlds.flatMap((w) => w.levels.map((l) => ({ ...l, world: w.world })));
  const done = all.filter((l) => solved.has(l.id)).length;
  $("gameProgress").textContent = `${done} / ${all.length} solved`;
  const next = all.find((l) => !solved.has(l.id) && !l.broken);
  const c = $("continue");
  c.classList.toggle("hidden", !next);
  if (next) {
    c.href = play(next.id);
    c.innerHTML = done ? `Continue <span>${esc(next.world)} ${next.number}: ${esc(next.title)}</span>`
      : `Start <span>${esc(next.world)} 1: ${esc(next.title)}</span>`;
  }
  drawMap();
  fitArt();
}

// The picture stands as tall as the title, subtitle and button beside it
// (or taller): its width follows from its own shape.
function fitArt() {
  const art = $("heroArt"), text = art.nextElementSibling;
  if (innerWidth <= 600) { art.style.height = ""; return; }
  // (twice: the picture's width changes how the text beside it wraps)
  for (let k = 0; k < 2; k++) art.style.height = `${Math.max(190, text.offsetHeight)}px`;
}
addEventListener("resize", fitArt);
$("heroArt").addEventListener("load", fitArt);

// About the game: a few sentences on what it is and what to know first —
// our own words where we've written them (game_text.json), else the game's
// shorter description. The game's full introduction and info stay one
// click away. Wide screens keep this docked beside the map; narrow ones
// open it from "About this game".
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

// Worlds go in rows: each one below every world it builds on. Arrows join
// them. (A game without arrows is a path, world after world.)
function layout() {
  const worlds = GAME.worlds;
  let edges = GAME.dependencies ?? [];
  if (!edges.length) edges = worlds.slice(1).map((w, i) => [worlds[i].id, w.id]);
  const row = {};
  const rowOf = (id, seen = new Set()) => {
    if (row[id] !== undefined) return row[id];
    if (seen.has(id)) return 0; // (a cycle: shouldn't happen)
    seen.add(id);
    const before = edges.filter(([, b]) => b === id).map(([a]) => rowOf(a, seen) + 1);
    return (row[id] = Math.max(0, ...before));
  };
  worlds.forEach((w) => rowOf(w.id));
  // Wide rows wrap onto more rows, so nothing runs off the screen.
  const width = $("worldMap").clientWidth - 32;
  const perRow = Math.max(2, Math.floor(width / 150));
  // Within a row, each world sits under the worlds it builds on (the
  // average of their places), so paths cross as little as they can.
  const rows = [], place = {};
  for (const r of [...new Set(Object.values(row))].sort((a, b) => a - b)) {
    const here = worlds.filter((w) => row[w.id] === r);
    const pull = (w) => {
      const ps = edges.filter(([, b]) => b === w.id).map(([a]) => place[a]).filter((x) => x !== undefined);
      return ps.length ? ps.reduce((x, y) => x + y, 0) / ps.length : worlds.indexOf(w) / worlds.length;
    };
    here.sort((a, b) => pull(a) - pull(b));
    for (let k = 0; k < here.length; k += perRow) {
      const chunk = here.slice(k, k + perRow);
      chunk.forEach((w, i) => { place[w.id] = (i + 1) / (chunk.length + 1); });
      rows.push(chunk);
    }
  }
  const pos = {};
  // (A world alone in its row sways left and right, so a chain of worlds
  // winds down the page like a path.)
  rows.forEach((ws, ri) => ws.forEach((w, i) => {
    const sway = ws.length === 1 ? Math.sin(ri * 1.3) * Math.min(width * 0.28, 240) : 0;
    pos[w.id] = { x: 16 + width * (i + 1) / (ws.length + 1) + sway, y: 50 + ri * 160, row: ri };
  }));
  // (numbered in the order they're shown)
  const number = Object.fromEntries(rows.flat().map((w, i) => [w.id, i + 1]));
  return { edges, pos, number, height: rows.length * 160 + 40 };
}

function worldState(w, solved) {
  const n = w.levels.length, done = w.levels.filter((l) => solved.has(l.id)).length;
  const broken = w.levels.filter((l) => l.broken).length;
  return { n, done, broken, complete: n > 0 && done + broken >= n && done > 0 };
}

function drawMap() {
  const solved = solvedLevels();
  const { edges, pos, number, height } = layout();
  NUMBER = number;
  const states = Object.fromEntries(GAME.worlds.map((w) => [w.id, worldState(w, solved)]));
  // The world to do next: the first unfinished one whose foundations are done.
  const ready = (w) => edges.filter(([, b]) => b === w.id).every(([a]) => states[a]?.complete);
  const nextWorld = GAME.worlds.find((w) => !states[w.id].complete && ready(w)) ?? GAME.worlds.find((w) => !states[w.id].complete);
  $("nodes").style.height = `${height}px`;
  $("nodes").innerHTML = GAME.worlds.map((w, i) => {
    const s = states[w.id], p = pos[w.id];
    const cls = [s.complete ? "complete" : "", w === nextWorld ? "next" : "", s.broken === s.n ? "unavailable" : ""].join(" ");
    return `<button class="world-node ${cls}" data-world="${esc(w.id)}" style="left:${p.x}px; top:${p.y - 38}px; --d:${p.row * 110 + 150}ms">
        <span class="ring" style="--p:${s.n ? 100 * s.done / s.n : 0}"><span>${s.complete ? "✓" : number[w.id]}</span></span>
        <span class="wname">${esc(w.world)}</span>
        <span class="wcount">${s.done}/${s.n}</span>
      </button>`;
  }).join("");
  // Arrows: from a world's bottom to the top of the one building on it.
  const svg = $("paths");
  svg.setAttribute("height", height);
  svg.innerHTML = edges.filter(([a, b]) => pos[a] && pos[b]).map(([a, b]) => {
    const p = pos[a], q = pos[b];
    const y1 = p.y + 64, y2 = q.y - 44, m = (y1 + y2) / 2;
    const d = `M${p.x},${y1} C${p.x},${m} ${q.x},${m} ${q.x},${y2}`;
    return `<path d="${d}" class="${states[a].complete ? "done" : ""}" data-row="${q.row}"></path>`;
  }).join("");
  // …which draw themselves in, row by row.
  if (!calm) {
    svg.querySelectorAll("path").forEach((path) => {
      const len = path.getTotalLength();
      const flowing = !path.classList.contains("done");
      path.style.setProperty("--len", len);
      path.style.setProperty("--d", `${path.dataset.row * 110 + 100}ms`);
      path.classList.add("draw");
      // once drawn, undone paths go back to flowing
      if (flowing) path.addEventListener("animationend", () => path.classList.remove("draw"), { once: true });
    });
  }
}

let resizeTimer;
addEventListener("resize", () => {
  clearTimeout(resizeTimer);
  resizeTimer = setTimeout(() => { if (GAME && !$("gameView").classList.contains("hidden")) drawMap(); }, 150);
});

// ---------- a world's panel ----------

$("nodes").addEventListener("click", (e) => {
  const n = e.target.closest(".world-node");
  if (n) openPanel(n.dataset.world);
});

function openPanel(worldId) {
  const w = GAME.worlds.find((x) => x.id === worldId);
  if (!w) return;
  const solved = solvedLevels();
  const s = worldState(w, solved);
  const next = w.levels.find((l) => !solved.has(l.id) && !l.broken);
  $("panelTitle").textContent = w.world;
  $("panelNum").textContent = s.complete ? "✓" : NUMBER[w.id];
  $("panelRing").style.setProperty("--p", s.n ? 100 * s.done / s.n : 0);
  $("panelProgress").textContent = `${s.done} of ${s.n} levels solved` + (s.broken ? ` · ${s.broken} can't run here` : "");
  const pb = $("panelPlay");
  pb.classList.toggle("hidden", !next);
  if (next) {
    pb.href = play(next.id);
    pb.innerHTML = s.done ? `Continue: ${esc(next.title)}` : `Start: ${esc(next.title)}`;
  }
  $("panelLevels").innerHTML = w.levels.map((l, i) => {
    const cls = solved.has(l.id) ? "solved" : l === next ? "next" : l.broken ? "broken" : "";
    const title = l.broken ? `Can't be checked on this version of Lean: ${l.broken}` : l.learn;
    return `<a class="level-step ${cls}" href="${play(l.id)}" title="${esc(title)}" style="--i:${i}">
        <span class="dot">${solved.has(l.id) ? "✓" : l.number}</span>
        <span class="lt">${esc(l.title)}${l.theorem ? `<small>proves ${esc(l.theorem)}</small>` : ""}</span>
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
  const gameId = new URLSearchParams(location.search).get("game");
  if (gameId) showGame(gameId); else showHome();
}
route();
