// The starfield behind every page (home, world map, play): stars twinkling
// and drifting very slowly. Parallax: scrolling — the page, or panning the
// world map — and moving the mouse shift them a little, the bigger (nearer)
// stars more than the faint far ones, so what's in front seems to float.
(function stars() {
  const c = document.getElementById("stars");
  if (!c) return;
  const ctx = c.getContext("2d");
  // Still — drawn once, no twinkle, drift or parallax — with reduced motion,
  // and on the play page (data-still): a sky moving all the while you
  // think is no good.
  const calm = matchMedia("(prefers-reduced-motion: reduce)").matches || "still" in c.dataset;
  let pts = [];
  const resize = () => {
    c.width = innerWidth * devicePixelRatio;
    c.height = innerHeight * devicePixelRatio;
    pts = Array.from({ length: Math.round(innerWidth * innerHeight / 5000) }, () => ({
      x: Math.random(), y: Math.random(), r: Math.random() * 1.3 + .2, t: Math.random() * 6.3, s: .3 + Math.random(),
    }));
  };
  resize();
  addEventListener("resize", () => { resize(); if (calm) requestAnimationFrame(frame); });
  // how far things have scrolled: the page, and the world map when it shows
  const scrolled = () => {
    const map = document.getElementById("worldMap");
    const onMap = map && map.offsetParent !== null;
    return { x: onMap ? map.scrollLeft : 0, y: scrollY + (onMap ? map.scrollTop : 0) };
  };
  // the mouse: eased towards, so the sky glides rather than jumps
  const mouse = { x: 0, y: 0 }, eased = { x: 0, y: 0 };
  addEventListener("pointermove", (e) => {
    mouse.x = e.clientX - innerWidth / 2;
    mouse.y = e.clientY - innerHeight / 2;
  }, { passive: true });
  const wrap = (v, n) => ((v % n) + n) % n;
  const frame = (now) => {
    ctx.clearRect(0, 0, c.width, c.height);
    eased.x += (mouse.x - eased.x) * .05;
    eased.y += (mouse.y - eased.y) * .05;
    const sc = scrolled(), dpr = devicePixelRatio;
    const sx = sc.x + (calm ? 0 : eased.x * .25), sy = sc.y + (calm ? 0 : eased.y * .25);
    for (const p of pts) {
      const a = calm ? .6 : .35 + .35 * Math.sin(p.t + now / 900 * p.s);
      const y = calm ? p.y : (p.y + now / 4e6 * p.s) % 1; // a very slow drift
      const depth = .05 + p.r * .12;  // (how much of the shift a star follows)
      ctx.fillStyle = `rgba(220,230,255,${a})`;
      ctx.beginPath();
      ctx.arc(wrap(p.x * c.width - sx * depth * dpr, c.width), wrap(y * c.height - sy * depth * dpr, c.height), p.r * dpr, 0, 6.3);
      ctx.fill();
    }
    if (!calm) requestAnimationFrame(frame);
  };
  requestAnimationFrame(frame);
  // (still, with reduced motion: drawn again only when something scrolls —
  // captured, so the world map's own scrolling counts too)
  if (calm) addEventListener("scroll", () => requestAnimationFrame(frame), { passive: true, capture: true });
})();
