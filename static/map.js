// The map: the games, then the chosen game's worlds and levels — which you've
// solved, and where to go next. Progress lives in this browser only (see
// progress.js). The game shown is ?game=… (Lean Cards by default).

const $ = (id) => document.getElementById(id);
const esc = (s) => String(s ?? "").replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const play = (id) => `play.html?level=${encodeURIComponent(id)}`;
const GAME = new URLSearchParams(location.search).get("game") || "leancards";
const asset = (g, path) => `/game-assets/${encodeURIComponent(g.id)}/${path.split("/").map(encodeURIComponent).join("/")}`;

(async function () {
  const [games, game] = await Promise.all([
    fetch("/api/games").then((r) => r.json()),
    fetch(`/api/levels?game=${encodeURIComponent(GAME)}`).then((r) => r.json()),
    PROSE_READY,
  ]);
  const solved = solvedLevels();

  // Every game, as a tile; the one shown is marked.
  $("games").innerHTML = games.map((g) => `<a class="game-tile ${g.id === GAME ? "current" : ""}" href="/?game=${encodeURIComponent(g.id)}">
        ${g.cover ? `<img src="${asset(g, g.cover)}" alt="">` : `<span class="game-glyph">∀</span>`}
        <span class="game-name">${esc(g.title)}</span>
        <span class="game-caption">${esc(g.caption)}</span>
      </a>`).join("");

  $("gameTitle").textContent = game.title;
  document.title = game.title === "Lean Cards" ? "Lean Cards" : `${game.title} · Lean Cards`;
  $("gameIntro").innerHTML = game.introduction ? proseHTML(game.introduction) : `<p>${esc(game.caption)}</p>`;

  const worlds = game.worlds;
  const all = worlds.flatMap((w) => w.levels.map((l) => ({ ...l, world: w.world })));
  const next = all.find((l) => !solved.has(l.id));
  if (next) {
    const c = $("continue");
    c.href = play(next.id);
    c.innerHTML = all.some((l) => solved.has(l.id))
      ? `Continue <span>${esc(next.world)} ${next.number}: ${esc(next.title)}</span>`
      : `Start <span>${esc(next.world)} 1: ${esc(next.title)}</span>`;
    c.classList.remove("hidden");
  }

  $("worlds").innerHTML = worlds.map((w) => {
    const done = w.levels.filter((l) => solved.has(l.id)).length;
    const tiles = w.levels.map((l) => {
      const cls = solved.has(l.id) ? "solved" : l.id === next?.id ? "next" : "";
      return `<a class="tile ${cls}" href="${play(l.id)}" title="${esc(l.learn)}">
          <span class="tile-num">${solved.has(l.id) ? "✓" : l.number}</span>
          <span class="tile-title">${esc(l.title)}</span>
          ${l.theorem ? `<span class="tile-thm">${esc(l.theorem)}</span>` : ""}
        </a>`;
    }).join("");
    return `<section class="world-card ${done === w.levels.length ? "complete" : ""}">
        <div class="world-head">
          <h2>${esc(w.world)}</h2>
          <span class="world-progress">${done}/${w.levels.length}</span>
        </div>
        <div class="world-blurb">${proseHTML(w.blurb)}</div>
        <div class="tiles">${tiles}</div>
      </section>`;
  }).join("");
})();
