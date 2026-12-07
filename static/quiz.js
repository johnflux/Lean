// Before a level: a few quick questions, quiz-show style (four answers, one
// of them silly), in place of a wall of text. Then, the first time you play,
// a cat's paw walks you round the board. Both are written per level in
// stories/<game>.json (docs/stories.md): the level's "quiz" and "tour".
//
// A quiz step: { q, a: [right, wrong, wrong, silly], show?, right?, then?, gate? }
//   q     the question (Markdown-ish: **bold**, `code`, $board maths$)
//   a     the four answers, the right one first (they're shuffled)
//   show  a big expression above the question, in the board's maths (or `code`)
//   right what to say when it's answered right (else a little cheer)
//   then  the send-off before the level ("Then prove it!")
//   gate  a world's check: answered wrong, this says what the world assumes,
//         with a way back to the map

const Quiz = (() => {
  const box = () => $("quiz");
  const seenKey = (id) => `leancards.quiz.${id}`;
  const TOUR_KEY = "leancards.tour";
  const store = {
    get(k) { try { return localStorage.getItem(k); } catch { return null; } },
    set(k) { try { localStorage.setItem(k, "1"); } catch { /* asked again next time */ } },
  };

  // The board's maths, drawn as the board draws it (the goal's own pipeline).
  function maths(t) {
    if (/^`[^`]*`$/.test(t.trim())) return `<code>${esc(t.trim().slice(1, -1))}</code>`;
    let html = mathHTML(boardText(t, S.level?.imported), [], { tips: false });
    try { html = prettyGlyphs(prettyPowers(`<span class="gs groot">${goalTree(html)}</span>`)); } catch { /* plain */ }
    return `<span class="quiz-math kern-root">${html}</span>`;
  }
  // A line of text: **bold**, `code`, $maths$.
  function line(md) {
    const keep = [];
    const hold = (h) => `\u0000${keep.push(h) - 1}\u0000`;
    let t = String(md ?? "")
      .replace(/\$([^$]+)\$/g, (_, m) => hold(maths(m)))
      .replace(/`([^`]+)`/g, (_, c) => hold(`<code>${esc(c)}</code>`));
    t = esc(t).replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>");
    return t.replace(/\u0000(\d+)\u0000/g, (_, i) => keep[+i]);
  }
  // (after drawing: the board's finishing touches — powers, ink, brackets)
  function polish(root) {
    const go = () => { try { fitPowers(root); kernInk(root); tallBrackets(root); } catch { /* fine as is */ } };
    go();
    // (again once the maths fonts are in: powers are spaced by their ink)
    Promise.resolve(document.fonts?.ready).then(() => document.fonts?.load("italic 40px KaTeX_Math")).then(go, go);
  }
  const shuffle = (xs) => {
    const a = [...xs];
    for (let i = a.length; i-- > 1;) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; }
    return a;
  };

  let steps = [], k = 0, done = null, answered = false;

  function open(level, after) {
    steps = level.quiz ?? [];
    if (!steps.length) return after?.();
    k = 0; done = after;
    box().classList.remove("hidden");
    draw();
  }
  function close() {
    box().classList.add("hidden");
    store.set(seenKey(LEVEL_ID));
    const d = done; done = null;
    d?.();
  }

  function draw() {
    const s = steps[k];
    answered = false;
    const order = shuffle(s.a.map((text, i) => ({ text, right: i === 0 })));
    const el = box().querySelector(".quiz-box");
    el.innerHTML = `
      <div class="quiz-top"><span class="quiz-count">${steps.length > 1 ? `${k + 1} / ${steps.length}` : ""}</span>
        <button class="quiz-skip" type="button">Skip</button></div>
      ${s.show ? `<div class="quiz-show">${maths(s.show)}</div>` : ""}
      <div class="quiz-q">${line(s.q)}</div>
      <div class="quiz-answers">${order.map((o, i) => `
        <button type="button" class="quiz-a" data-right="${o.right ? 1 : 0}">
          <span class="quiz-letter">${"ABCD"[i]}</span><span class="quiz-text">${line(o.text)}</span></button>`).join("")}
      </div>
      <div class="quiz-after"></div>`;
    el.classList.remove("in"); void el.offsetWidth; el.classList.add("in");
    el.querySelector(".quiz-skip").onclick = close;
    el.querySelectorAll(".quiz-a").forEach((b) => { b.onclick = () => choose(b); });
    polish(el);
  }

  function choose(b) {
    if (answered) return;
    answered = true;
    const s = steps[k], el = box().querySelector(".quiz-box");
    const all = [...el.querySelectorAll(".quiz-a")];
    all.forEach((x) => { x.disabled = true; });
    b.classList.add("is-locked");
    // (a moment's suspense, then the reveal)
    setTimeout(() => {
      const right = b.dataset.right === "1";
      all.forEach((x) => x.classList.add(x.dataset.right === "1" ? "is-right" : x === b ? "is-wrong" : "is-out"));
      const after = el.querySelector(".quiz-after");
      const last = k === steps.length - 1;
      let say, buttons;
      if (!right && s.gate) {
        say = `<p class="quiz-warn">${line(s.gate)}</p>`;
        buttons = `<button type="button" class="quiz-map">Back to the map</button>
          <button type="button" class="quiz-go primary">Play anyway</button>`;
      } else {
        const cheer = right ? (s.right ?? pick(["Right!", "Correct!", "Spot on.", "Yes!"])) : "Not quite: it's the green one.";
        say = `<p class="quiz-say ${right ? "good" : ""}">${line(cheer)}</p>`
          + (last && s.then ? `<p class="quiz-then">${line(s.then)}</p>` : "");
        buttons = `<button type="button" class="quiz-go primary">${last ? (s.then ? "Let's go" : "Start") : "Next"}</button>`;
      }
      after.innerHTML = `${say}<div class="quiz-buttons">${buttons}</div>`;
      polish(after);
      after.querySelector(".quiz-go").onclick = next;
      const map = after.querySelector(".quiz-map");
      if (map) map.onclick = () => { store.set(seenKey(LEVEL_ID)); location.href = "/"; };
      after.querySelector(".quiz-go").focus({ preventScroll: true });
    }, 650);
  }
  const pick = (xs) => xs[Math.floor(Math.random() * xs.length)];
  function next() {
    if (++k < steps.length) draw();
    else close();
  }

  // Keys: 1–4 or A–D answer, Enter goes on, Escape skips.
  function key(e) {
    if (box().classList.contains("hidden")) return false;
    const el = box().querySelector(".quiz-box");
    const i = "1234".indexOf(e.key) >= 0 ? "1234".indexOf(e.key) : "abcd".indexOf(e.key.toLowerCase());
    if (!answered && e.key.length === 1 && i >= 0) el.querySelectorAll(".quiz-a")[i]?.click();
    else if (e.key === "Enter" && answered) el.querySelector(".quiz-go")?.click();
    else if (e.key === "Escape") close();
    else return true;
    e.preventDefault();
    return true;
  }
  const isOpen = () => !box().classList.contains("hidden");

  // ---------- the paw ----------
  // Tutorial spotlight: the screen dims, one thing at a time is lit (the
  // goal, a card, the middle of the table, Undo), an orange cat's arm reaches
  // in to it, and a warm note says what it is, a dashed line tying it there.
  // A click anywhere goes on; Escape stops.
  const TOUR = [
    { at: () => $("goal"), say: "**⊢** is your goal. Make it true." },
    { at: () => tourCard(), hold: true, say: "These cards are your moves." },
    { at: () => spot(), hold: true, drag: true, say: "Drag a card here. **Click** to play, **drag back** to cancel." },
    { at: () => $("undoBtn"), lift: true, say: "Wrong move? **Undo** takes it back." },
  ];
  // (where a picked-up card goes: the faint outline in the middle — or, with
  // no room for it on a small screen, raised where it is, as the game does)
  function spot() {
    const s = $("playSpot");
    if (s?.style.top && roomToPlay()) return s;
    const c = tourCard().getBoundingClientRect(), up = c.height * 0.45;
    return { getBoundingClientRect: () => ({ left: c.left, right: c.right, top: c.top - up, bottom: c.bottom - up, width: c.width, height: c.height }) };
  }

  // (the card the paw shows you: the middle one of the hand)
  function tourCard() {
    const slots = [...$("hand").querySelectorAll(".card-slot:not(.centred):not(.piled)")];
    return slots[Math.floor((slots.length - 1) / 2)]?.querySelector(".card") ?? $("hand");
  }

  let tourAt = -1, ghost = null, lifted = null;
  // (a small thing the hand may overlap, Undo: raised over everything while
  // it's lit)
  const unlift = () => { lifted?.classList.remove("tour-lift"); lifted = null; };
  // A copy of that card, carried by the paw from the hand to the middle.
  // Returns where it ends up.
  function dragGhost(to) {
    // (its own size, untilted: the card on the table may be turned a little)
    const card = tourCard(), b = card.getBoundingClientRect(), cw = card.offsetWidth || b.width, ch = card.offsetHeight || b.height;
    const from = { left: (b.left + b.right) / 2 - cw / 2, top: (b.top + b.bottom) / 2 - ch / 2 };
    ghost = Object.assign(document.createElement("div"), { className: "tour-ghost" });
    ghost.appendChild(card.cloneNode(true));
    Object.assign(ghost.style, { left: `${from.left}px`, top: `${from.top}px`, width: `${cw}px`, height: `${ch}px` });
    $("tour").querySelector(".tour-spot").after(ghost);
    void ghost.offsetWidth;
    const r = to.getBoundingClientRect();
    const w = Math.max(cw, Math.min(r.width, cw * 1.2)), h = ch * (w / cw);
    const end = { left: (r.left + r.right) / 2 - w / 2, top: (r.top + r.bottom) / 2 - h / 2, width: w, height: h };
    Object.assign(ghost.style, { left: `${end.left}px`, top: `${end.top}px`, width: `${w}px`, height: `${h}px` });
    return { ...end, right: end.left + w, bottom: end.top + h };
  }
  const dropGhost = () => { ghost?.remove(); ghost = null; };
  function tour(force) {
    if (!force && store.get(TOUR_KEY)) return;
    store.set(TOUR_KEY);
    let layer = $("tour");
    if (!layer) {
      layer = Object.assign(document.createElement("div"), { id: "tour", className: "tour" });
      layer.innerHTML = `<div class="tour-spot"></div>
        <svg class="tour-link" aria-hidden="true"><path/><circle r="4.5"/></svg>
        <div class="paw-arm"><div class="paw-fur"></div>${PAW_SVG}</div>
        <div class="tour-bubble" role="status"><p class="tour-say"></p><p class="tour-foot"></p></div>`;
      document.body.appendChild(layer);
      layer.addEventListener("click", () => stepTour());
      addEventListener("resize", () => tourAt >= 0 && placeTour());
    }
    layer.classList.remove("hidden");
    tourAt = -1;
    stepTour();
  }
  function stepTour() {
    dropGhost();
    unlift();
    if (++tourAt >= TOUR.length) return endTour();
    const layer = $("tour"), bub = layer.querySelector(".tour-bubble");
    layer.querySelector(".tour-say").innerHTML = line(TOUR[tourAt].say);
    layer.querySelector(".tour-foot").textContent = `${tourAt + 1} / ${TOUR.length} · click to ${tourAt === TOUR.length - 1 ? "play" : "go on"}`;
    bub.classList.remove("pop"); void bub.offsetWidth; bub.classList.add("pop");
    placeTour();
  }
  function endTour() {
    tourAt = -1;
    dropGhost();
    unlift();
    $("tour")?.classList.add("hidden");
  }
  function placeTour() {
    const layer = $("tour"), arm = layer.querySelector(".paw-arm"), bub = layer.querySelector(".tour-bubble");
    const step = TOUR[tourAt], target = step.at();
    const W = innerWidth, H = innerHeight;
    if (step.lift && target?.classList) (lifted = target).classList.add("tour-lift");
    let r = target?.getBoundingClientRect?.() ?? { left: W / 2, right: W / 2, top: H / 2, bottom: H / 2 };
    // (the card being carried: lit where it's going, not where it is)
    if (step.drag && !ghost) dragGhost(target);
    if (step.drag && ghost) {
      const g = { left: parseFloat(ghost.style.left), top: parseFloat(ghost.style.top), width: parseFloat(ghost.style.width), height: parseFloat(ghost.style.height) };
      r = { ...g, right: g.left + g.width, bottom: g.top + g.height };
    }
    // the spotlight: a padded hole in the dimmed screen
    const pad = 12;
    const S = { left: r.left - pad, top: r.top - pad, right: r.right + pad, bottom: r.bottom + pad };
    Object.assign(layer.querySelector(".tour-spot").style, {
      left: `${S.left}px`, top: `${S.top}px`, width: `${S.right - S.left}px`, height: `${S.bottom - S.top}px` });

    const cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2;
    // the paw: in from the side away from it, low down, like a cat under the
    // table; for something low on the screen, from just above it
    const fromLeft = cx > W * 0.4;
    const ox = fromLeft ? -40 : W + 40;
    const oy = step.hold ? Math.min(H - 30, cy + 150) : cy > H * 0.6 ? Math.max(80, r.top - 90) : Math.min(H + 30, Math.max(cy + 140, H * 0.62));
    // (to the nearest point of it, stopping just short — or, holding a card,
    // its middle)
    const tx = step.hold ? cx : Math.max(r.left, Math.min(ox, r.right));
    const ty = step.hold ? cy + (r.bottom - r.top) * 0.15 : Math.max(r.top, Math.min(oy, r.bottom));
    const ang = Math.atan2(ty - oy, tx - ox);
    // (pointing, it stops outside the lit edge, so it covers nothing it shows)
    const len = Math.max(80, Math.hypot(tx - ox, ty - oy) - (step.hold ? 6 : pad + 10));
    Object.assign(arm.style, { left: `${ox}px`, top: `${oy}px`, width: `${len}px`, transform: `translateY(-50%) rotate(${ang}rad)` });

    // the note: above the spotlight, else below, else beside it (away from
    // the paw), a gap between for the line that ties them
    const bw = Math.min(300, W - 32);
    bub.style.width = `${bw}px`;
    const bh = bub.offsetHeight || 90, gap = 56, m = 16;
    const midX = Math.min(W - bw - m, Math.max(m, cx - bw / 2)), midY = Math.min(H - bh - m, Math.max(64, cy - bh / 2));
    const spots = [
      { x: midX, y: S.top - gap - bh },
      { x: midX, y: S.bottom + gap },
      ...(fromLeft ? [{ x: S.right + gap, y: midY }, { x: S.left - gap - bw, y: midY }]
                   : [{ x: S.left - gap - bw, y: midY }, { x: S.right + gap, y: midY }]),
    ];
    const fits = (p) => p.x >= m && p.x + bw <= W - m && p.y >= 64 && p.y + bh <= H - m;
    const at = spots.find(fits) ?? { x: midX, y: Math.min(H - bh - m, S.bottom + 16) };
    bub.style.left = `${at.x}px`;
    bub.style.top = `${at.y}px`;

    // the line: from the note's nearest edge to the spotlight's
    const B = { left: at.x, top: at.y, right: at.x + bw, bottom: at.y + bh };
    const near = (R, x, y) => [Math.max(R.left, Math.min(x, R.right)), Math.max(R.top, Math.min(y, R.bottom))];
    const [sx, sy] = near(S, (B.left + B.right) / 2, (B.top + B.bottom) / 2);
    const [bx, by] = near(B, sx, sy);
    const link = layer.querySelector(".tour-link");
    link.querySelector("path").setAttribute("d", `M${bx} ${by} L${sx} ${sy}`);
    link.querySelector("circle").setAttribute("cx", sx);
    link.querySelector("circle").setAttribute("cy", sy);
  }
  const tourOpen = () => tourAt >= 0;
  function tourKey(e) {
    if (!tourOpen()) return false;
    if (e.key === "Escape") endTour();
    else if (e.key === "Enter" || e.key === " " || e.key === "ArrowRight") stepTour();
    else return true;
    e.preventDefault();
    return true;
  }

  // A paw, pointing right: a pad and four toe beans.
  const PAW_SVG = `<svg class="paw" viewBox="0 0 120 110" aria-hidden="true">
    <path d="M10 22 C 40 6, 78 4, 96 26 C 116 50, 112 80, 92 94 C 70 108, 34 104, 10 88 Z" fill="#ffd9b0" stroke="#e39a5a" stroke-width="4"/>
    <ellipse cx="54" cy="56" rx="20" ry="17" fill="#f6a5a0"/>
    <ellipse cx="86" cy="30" rx="9" ry="8" fill="#f6a5a0"/>
    <ellipse cx="98" cy="52" rx="8.5" ry="8" fill="#f6a5a0"/>
    <ellipse cx="94" cy="75" rx="8.5" ry="8" fill="#f6a5a0"/>
    <ellipse cx="74" cy="90" rx="8" ry="7" fill="#f6a5a0"/></svg>`;

  return {
    // Before a level: its quiz (the first time), then the tour where the level
    // asks for one (the first time ever).
    begin(level, story) {
      const fresh = !store.get(seenKey(LEVEL_ID));
      const then = () => { if (level.tour) waitReady(() => tour()); };
      // (a level with a quiz never pops its story up: the quiz replaces it,
      // and Story still has it)
      if (level.quiz?.length) fresh ? open(level, then) : then();
      else if (story) story(then);
      else then();
    },
    open: (level) => open(level),
    tour: () => tour(true),
    isOpen, key, tourKey, tourOpen,
  };
  // (the tour waits for the board to have risen in, and the hand to have
  // been dealt: its cards still for a moment)
  function waitReady(f) {
    let last = "", still = 0, tries = 0;
    const poll = () => {
      // (and Lean's first answer in: before it, the cards wait face down)
      const r = document.body.classList.contains("ready") && S.result && $("hand").querySelector(".card-slot")
        ? JSON.stringify([...$("hand").querySelectorAll(".card-slot")].map((x) => { const b = x.getBoundingClientRect(); return [Math.round(b.left), Math.round(b.top)]; }))
        : "";
      // (nor any card still being dealt or turned over)
      const dealing = document.getAnimations?.().some((x) => x.playState === "running" && $("hand").contains(x.effect?.target)
        && x.effect.getTiming().iterations !== Infinity);
      still = r && r === last && !dealing ? still + 1 : 0;
      last = r;
      if (still >= 3 || ++tries > 60) f();
      else setTimeout(poll, 200);
    };
    poll();
  }
})();
