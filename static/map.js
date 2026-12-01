// The map: every world and level, which you've solved, and where to go next.
// Progress lives in this browser only (see progress.js).

const $ = (id) => document.getElementById(id);
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const play = (id) => `play.html?level=${encodeURIComponent(id)}`;

(async function () {
  const worlds = await fetch("/api/levels").then((r) => r.json());
  const solved = solvedLevels();
  const all = worlds.flatMap((w) => w.levels.map((l) => ({ ...l, world: w.world })));
  const next = all.find((l) => !solved.has(l.id));

  if (next) {
    const c = $("continue");
    c.href = play(next.id);
    c.innerHTML = solved.size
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
        <p class="world-blurb">${esc(w.blurb)}</p>
        <div class="tiles">${tiles}</div>
      </section>`;
  }).join("");
})();
