// Controllers: a Steam Deck's own buttons, or any pad the browser knows
// (Xbox, PlayStation, Switch Pro…), read through the Gamepad API's
// "standard" layout.
//
// A page may take the buttons itself — the play page turns them into the
// keys it already knows (← → A X B …) — by setting window.padButton(name),
// which returns true when it has handled the press. Whatever it leaves goes
// to the default: the d-pad / left stick moves a highlight between the
// page's links and buttons, A presses the highlighted one, B is Escape.
(() => {
  const NAMES = { 0: "A", 1: "B", 2: "X", 3: "Y", 4: "LB", 5: "RB", 6: "LT", 7: "RT", 8: "VIEW", 9: "MENU", 12: "UP", 13: "DOWN", 14: "LEFT", 15: "RIGHT" };
  const DIRS = new Set(["UP", "DOWN", "LEFT", "RIGHT"]);
  // (held: a direction repeats after a moment, then quickly)
  const FIRST = 380, AGAIN = 110;
  const down = new Map();  // name → { at, next }
  let polling = false;

  // ----- the default: a highlight that moves between things to press -----
  // (a page may add things that are clicked but aren't buttons: window.padExtra)
  const FOCUSABLE = "a[href], button:not([disabled]), input:not([type=hidden]), select, textarea, summary, [tabindex]:not([tabindex='-1'])";
  const targets = () => FOCUSABLE + (window.padExtra ? `, ${window.padExtra}` : "");
  const shown = (el) => {
    if (el.closest(".hidden, [hidden], [inert]")) return false;
    const r = el.getBoundingClientRect();
    // (a panel slid off the side isn't there; below the fold still is — the page scrolls to it)
    return r.width > 0 && r.height > 0 && r.right > 0 && r.left < innerWidth && getComputedStyle(el).visibility !== "hidden";
  };
  // (an open overlay keeps the highlight inside it)
  const scope = () => [...document.querySelectorAll("dialog[open], .table:not(.hidden), .ref:not(.hidden), .win:not(.hidden), .open[aria-hidden=false]")].pop() ?? document;
  function move(dir) {
    const all = [...scope().querySelectorAll(targets())].filter(shown);
    if (!all.length) return;
    const cur = document.activeElement;
    // (arriving: the first thing to press — not a close button)
    if (!cur || cur === document.body || !all.includes(cur)) return land(all.find((el) => !/^(×|✕)$/.test(el.textContent.trim()) && el.title !== "Close") ?? all[0]);
    const a = cur.getBoundingClientRect(), ax = a.left + a.width / 2, ay = a.top + a.height / 2;
    // (ahead in that direction — within a cone, failing that anywhere ahead;
    // nearer, and more nearly in line, wins)
    const pick = (cone) => {
      let best = null, score = Infinity;
      for (const el of all) {
        if (el === cur) continue;
        const b = el.getBoundingClientRect(), dx = b.left + b.width / 2 - ax, dy = b.top + b.height / 2 - ay;
        const [along, across] = dir === "LEFT" ? [-dx, dy] : dir === "RIGHT" ? [dx, dy] : dir === "UP" ? [-dy, dx] : [dy, dx];
        if (along <= 1 || Math.abs(across) > along * cone) continue;
        const s = along + 2.5 * Math.abs(across);
        if (s < score) { score = s; best = el; }
      }
      return best;
    };
    const best = pick(2.5) ?? pick(Infinity);
    if (best) land(best);
  }
  const dist = (el, r) => { const b = el.getBoundingClientRect(); return Math.hypot(b.left + b.width / 2 - r.left - r.width / 2, b.top + b.height / 2 - r.top - r.height / 2); };
  function land(el) {
    if (!el.matches(FOCUSABLE)) el.tabIndex = -1;  // (so it can hold the highlight)
    // (ringed by a class, not :focus — which a window without focus loses)
    document.querySelectorAll(".pad-on").forEach((x) => x.classList.remove("pad-on"));
    el.classList.add("pad-on");
    el.focus({ preventScroll: true });
    el.scrollIntoView({ block: "nearest", inline: "nearest" });
  }
  function fallback(name) {
    if (DIRS.has(name)) return move(name);
    const el = document.activeElement;
    if (name === "A") {
      if (!el || el === document.body || !el.matches(targets())) return move("DOWN");
      // Pressed: the highlight stays where it was — on the same thing, or if
      // that was redrawn, whatever is now nearest there — rather than
      // following the focus wherever the click sent it (a typing box takes
      // it back with each key). Unless the press opened or closed something.
      const r = el.getBoundingClientRect(), before = scope();
      el.click();
      requestAnimationFrame(() => {
        // (something opened: the highlight starts at its first button)
        if (scope() !== before && scope() !== document) return move("DOWN");
        if (scope() !== before || document.activeElement === el) return;
        const all = [...before.querySelectorAll(targets())].filter(shown);
        const near = all.includes(el) ? el : all.sort((p, q) => dist(p, r) - dist(q, r))[0];
        if (near) land(near);
      });
    } else if (name === "B") {
      (el && el !== document.body ? el : document).dispatchEvent(new KeyboardEvent("keydown", { key: "Escape", bubbles: true }));
    }
  }

  function press(name) {
    document.body.classList.add("pad");
    if (window.padButton?.(name)) return;
    fallback(name);
  }

  function poll(now) {
    const pads = [...(navigator.getGamepads?.() ?? [])].filter(Boolean);
    if (!pads.length) { polling = false; down.clear(); return; }
    const on = new Set();
    for (const p of pads) {
      p.buttons.forEach((b, i) => { if (NAMES[i] && (b.pressed || b.value > 0.5)) on.add(NAMES[i]); });
      // (the left stick, like the d-pad)
      const [x = 0, y = 0] = p.axes;
      if (x < -0.55) on.add("LEFT"); else if (x > 0.55) on.add("RIGHT");
      if (y < -0.55) on.add("UP"); else if (y > 0.55) on.add("DOWN");
    }
    for (const name of on) {
      const d = down.get(name);
      if (!d) { down.set(name, { next: now + FIRST }); press(name); }
      else if (DIRS.has(name) && now >= d.next) { d.next = now + AGAIN; press(name); }
    }
    for (const name of [...down.keys()]) if (!on.has(name)) down.delete(name);
    requestAnimationFrame(poll);
  }
  const start = () => { if (!polling) { polling = true; requestAnimationFrame(poll); } };
  addEventListener("gamepadconnected", start);
  // (a pad already connected before the page loaded shows up on first press)
  if ([...(navigator.getGamepads?.() ?? [])].some(Boolean)) start();
  // The mouse (or the Deck's touchscreen / trackpad) back in use: no highlight.
  addEventListener("pointermove", (e) => { if (e.movementX || e.movementY) document.body.classList.remove("pad"); }, { passive: true });

  // For testing without a pad: padPress("A").
  window.padPress = press;
})();
