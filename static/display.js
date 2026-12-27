// The board's maths, drawn from Lean's text: lining the page up with Lean's
// characters (for hover), powers as superscripts, and small notation as
// maths (↦, vectors, lim, Σ, ∫). Every one of Lean's characters stays on the
// page, in order — hidden or restyled — so the board can always be lined
// up with Lean's text and its table of pieces. Pure functions of HTML and
// text: used by game.js, and checked over every stored goal by
// tools/check_display.py.
// Line up the drawn text with Lean's, character by character: where each of
// Lean's characters is on the page. Spaces may differ (long facts are split
// into lines), × is drawn for *, and brackets Lean leaves out may be drawn.
// Null if they don't line up.
// Lean's character and the one drawn for it: the same, or × for *, − for -.
// (the board's own text has × for * already; either may be drawn ·: timesDots)
const sameChar = (lean, drawn) => drawn === lean || ((lean === "*" || lean === "×") && (drawn === "×" || drawn === "·")) || (lean === "-" && drawn === "−");
// (why, if given, is told where it failed: { at, want, got } — for
// tools/check_display.py; and left, drawn text not Lean's after the end)
function lineUp(el, text, why) {
  const chars = [];
  const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
  // ([node, offset, index among the drawn characters, length]: by code point,
  // as Lean counts — 𝓝 is one character, two of JavaScript's)
  for (let n; (n = walker.nextNode());) {
    for (let k = 0; k < n.data.length;) {
      const len = n.data.codePointAt(k) > 0xffff ? 2 : 1;
      chars.push([n, k, chars.length, len]);
      k += len;
    }
  }
  const chr = (e) => e && e[0].data.slice(e[1], e[1] + e[3]);
  const at = [];  // per character of Lean's text (by code point, as Lean counts)
  at.chars = chars;
  let j = 0;
  for (const ch of text) {
    while (j < chars.length && /[\s​]/.test(chr(chars[j])) && !/\s/.test(ch)) j++;
    const here = chr(chars[j]);
    if (sameChar(ch, here)) { at.push(chars[j]); j++; continue; }
    // (a space not drawn; a / — a stacked fraction draws a line, not the /;
    // or a bracket — ∀ (x : ℝ), is drawn ∀ x : ℝ,)
    if (/[\s/()]/.test(ch)) { at.push(chars[j] ?? chars[chars.length - 1]); continue; }
    // (a bracket drawn that Lean's text doesn't have — skip it, and its
    // spaces; our own levels once drew every bracket, (x + 1) + (x + 1)
    // for Lean's x + 1 + (x + 1), and they no longer do: cards.js, show)
    let k = j;
    while (k < chars.length && /[()\s]/.test(chr(chars[k]))) k++;
    if (k > j && chars[k] && sameChar(ch, chr(chars[k]))) {
      j = k; at.push(chars[j]); j++; continue;
    }
    if (why) Object.assign(why, { at: at.length, want: ch, got: here ?? "(end)" });
    return null;
  }
  if (why) why.left = chars.slice(j).map(chr).join("").replace(/[\s()\u200b]/g, "");
  return at;
}
// Powers drawn as maths: x ^ 2 as x², (a + b) ^ (n + 1) as (a + b)ⁿ⁺¹.
// Every character stays on the page — the ^, its spaces and the brackets
// round the exponent are hidden, the exponent raised — so hovering, a card's
// highlights and Lean's table still line up with the text. Only short
// exponents (5 characters, brackets aside), one level: x ^ y ^ z stays as
// it is. Where the pieces are comes from Lean's table; none, no change.
function prettyPowers(html, table) {
  // (already raised from its own parse: ownPowers, cards.js)
  if (!table?.text?.includes("^") || !table.pieces || html.includes('class="pw-done"')) return html;
  const text = [...table.text], role = new Array(text.length).fill(0);  // 1 hide, 2 raise
  const powers = [];
  text.forEach((c, i) => {
    if (c !== "^" || text[i - 1] !== " " || text[i + 1] !== " ") return;
    let p = null;  // the power: the smallest piece holding its ^
    for (const q of table.pieces) if (q.s < i && i < q.e && (!p || q.e - q.s < p.e - p.s)) p = q;
    if (!p) return;
    // (a piece may take in the brackets round it — Lean's (s ^ 2) — whose
    // ) isn't the exponent's: unmatched ones off its end)
    let e = p.e;
    const open = (k) => text.slice(i + 2, k).filter((c) => c === "(").length - text.slice(i + 2, k).filter((c) => c === ")").length;
    while (e > i + 2 && text[e - 1] === ")" && open(e) < 0) e--;
    powers.push({ at: i, s: i + 2, e });
  });
  for (const w of powers) {
    const exp = text.slice(w.s, w.e).join("");
    if (exp.includes("^")) continue;  // (its exponent has a power of its own)
    if (powers.some((o) => o !== w && o.s <= w.at && w.at < o.e)) continue;  // (it's in another's exponent)
    const bracketed = exp.startsWith("(") && exp.endsWith(")");
    if ((bracketed ? exp.length - 2 : exp.length) > 5) continue;
    role[w.at - 1] = role[w.at] = role[w.at + 1] = 1;
    for (let k = w.s; k < w.e; k++) role[k] = 2;
    if (bracketed) role[w.s] = role[w.e - 1] = 1;
  }
  if (!role.some(Boolean)) return html;
  // Walk the HTML's text alongside Lean's (as lineUp does the page's: spaces
  // may differ, × is drawn for *, our levels draw extra brackets).
  const parts = html.split(/(<[^>]*>|&[#\w]+;)/);
  let out = "", i = 0, open = 0;
  const close = () => { if (open) { out += "</span>"; open = 0; } };
  const decode = (e) => new DOMParser().parseFromString(e, "text/html").body.textContent;
  for (const part of parts) {
    if (!part) continue;
    if (part[0] === "<") { close(); out += part; continue; }
    const units = part[0] === "&" && part.endsWith(";") ? [[part, decode(part)]] : [...part].map((c) => [c, c]);
    for (const [raw, c] of units) {
      const want = text[i];
      const same = want !== undefined && sameChar(want, c);
      if (!same) {
        if (/[\s​()]/.test(c) && i < text.length) { close(); out += raw; continue; }  // (drawn, not Lean's)
        if (/[\s/()]/.test(want ?? "")) { i++; while (/[\s/()]/.test(text[i] ?? "") && !sameChar(text[i], c)) i++; }  // (Lean's spaces, a fraction's /, brackets, not drawn)
        else return html;  // (they don't line up: leave it as it was)
        if (!sameChar(text[i], c)) return html;
      }
      const r = role[i++];
      if (r !== open) { close(); if (r) { out += `<span class="${r === 1 ? "pw-hide" : "pw-sup"}">`; open = r; } }
      out += raw;
    }
  }
  close();
  // (Lean's brackets and spaces at the very end, not drawn — the ) of a
  // (n + 1), drawn aₙ₊₁ — line up too)
  while (/[\s/()]/.test(text[i] ?? "")) i++;
  return i >= text.length ? out : html;
}

// A power's room from its base, by their ink. A fixed margin can't be right
// for both x² (italic x's ink runs out to its box's edge, by the 2) and 2ⁿ
// (the 2 is widest at its foot, well below the n): what matters is how
// close the inks come where they're level. So both are drawn on a canvas in
// their real fonts and compared scanline by scanline (rows a little apart
// counting too, for diagonals), and the power is moved so the closest they
// come is the same for every power: x²'s, with the CSS margin (.pw-sup) at
// the board's size, as tuned by eye.
const INK = { profiles: new Map(), gap: null, ready: false, SCALE: 4, NEAR: 0.04 };
document.fonts?.ready.then(() => Promise.all(["italic 40px KaTeX_Math", "40px KaTeX_Main"].map((f) => document.fonts.load(f))))
  .then(() => { INK.ready = true; fitPowers(); kernInk(); }).catch(() => {});
// A character's ink, row by row from its baseline: leftmost and rightmost,
// from its origin (raster pixels, SCALE per CSS pixel).
function inkProfile(ch, el) {
  const cs = getComputedStyle(el, el.matches(".glyph[data-g]") ? "::before" : null);  // (a glyph's character is its ::before)
  const size = parseFloat(cs.fontSize), S = INK.SCALE;
  const font = `${cs.fontStyle} ${cs.fontWeight} ${size * S}px ${cs.fontFamily}`;
  const key = font + "|" + ch;
  if (!INK.profiles.has(key)) {
    const W = Math.ceil(size * S * 3), H = Math.ceil(size * S * 2.4), X = Math.ceil(size * S), Y = Math.ceil(size * S * 1.5);
    const ctx = Object.assign(document.createElement("canvas"), { width: W, height: H }).getContext("2d", { willReadFrequently: true });
    ctx.font = font;
    ctx.fillText(ch, X, Y);
    const ascent = ctx.measureText(ch).fontBoundingBoxAscent / S;
    const data = ctx.getImageData(0, 0, W, H).data, rows = new Map();
    for (let y = 0; y < H; y++) {
      let l = -1, r = -1;
      for (let x = 0; x < W; x++) if (data[(y * W + x) * 4 + 3] > 64) { if (l < 0) l = x; r = x; }
      if (l >= 0) rows.set(y - Y, [l - X, r + 1 - X]);
    }
    INK.profiles.set(key, { rows, ascent, size });
  }
  return INK.profiles.get(key);
}
// (a profile drawn at another size — the arrow's probe, at 100px — at this one)
function scaled(p, k) {
  if (!k || k === 1) return p;
  const rows = new Map();
  for (const [y, [l, r]] of p.rows) {
    const yy = Math.round(y * k), had = rows.get(yy);
    rows.set(yy, had ? [Math.min(had[0], l * k), Math.max(had[1], r * k)] : [l * k, r * k]);
  }
  return { rows, ascent: p.ascent * k, size: p.size * k };
}
// The closest two characters' inks come, in CSS pixels, as laid out now:
// a ends at its box's right, b starts at its box's left.
function inkGap(a, b) {
  const pa = scaled(inkProfile(a.ch, a.el), a.scale), pb = scaled(inkProfile(b.ch, b.el), b.scale), S = INK.SCALE;
  const shift = Math.round(((b.rect.top + pb.ascent) - (a.rect.top + pa.ascent)) * S);  // (b's baseline below a's)
  const dx = (b.rect.left - a.rect.left) * S, near = Math.round(INK.NEAR * Math.max(pa.size, pb.size) * S);
  let gap = Infinity;
  for (const [y, [, ra]] of pa.rows) for (let d = -near; d <= near; d++) {
    const rb = pb.rows.get(y + d - shift);
    if (rb) gap = Math.min(gap, (dx + rb[0] - ra) / S);
  }
  return gap;
}
// A vector's arrow (v⃗: .var.vec's ::after, style.css) is ink too, wider
// than most letters and drawn by CSS, so neither the letter's box nor its
// profile has it: where it sits — its left and top, from the letter's box,
// in em — is measured once on a copy made of real spans.
let vecArrow = null;
function arrowOf(x) {
  const v = x.el.closest?.(".var.vec:not(.of)");
  if (!v) return null;
  if (!vecArrow) {
    const probe = document.createElement("span");
    probe.className = "var";
    probe.style.cssText = "position:absolute;left:0;top:0;visibility:hidden;font-size:100px";
    probe.innerHTML = 'p<span style="position:absolute;left:50%;top:-.42em;transform:translateX(-38%);font:normal .62em/1 var(--math)">→</span>';
    document.body.append(probe);
    const r = probe.getBoundingClientRect(), a = probe.lastChild.getBoundingClientRect();
    vecArrow = { el: probe.lastChild, left: (a.left - r.left - r.width / 2) / 100, top: (a.top - r.top) / 100 };
  }
  const r = v.getBoundingClientRect(), size = parseFloat(getComputedStyle(v).fontSize);
  // (the probe's arrow is drawn at 100px: its profile is scaled to this size)
  return { ch: "→", el: vecArrow.el, scale: size / 100, rect: { left: r.left + r.width / 2 + vecArrow.left * size, top: r.top + vecArrow.top * size } };
}
// The closest two characters' inks come, a vector's arrow counted in.
function inkGapAll(a, b) {
  let gap = inkGap(a, b);
  const aa = arrowOf(a), ab = arrowOf(b);
  if (aa) gap = Math.min(gap, inkGap(aa, b));
  if (ab) gap = Math.min(gap, inkGap(a, ab));
  return gap;
}
// A character's box: a text node's character (by a range), or a glyph's own.
function charBox(node, k) {
  if (node.nodeType === 1) return node.getBoundingClientRect();
  const r = document.createRange();
  r.setStart(node, k); r.setEnd(node, k + 1);
  return r.getBoundingClientRect();
}
// The visible character just before a node: { ch, el (its style), rect }.
// Null if a space comes first (then it isn't a power's base).
function charBefore(node) {
  const walker = document.createTreeWalker(node.closest(".goal-box, .chip, .card-art, td, #goal, #enemyTitle, .title-stmt") ?? document.body,
    NodeFilter.SHOW_TEXT | NodeFilter.SHOW_ELEMENT);
  walker.currentNode = node;
  for (let n = walker.previousNode(); n; n = walker.previousNode()) {
    if (n.nodeType === 1) {
      if (n.closest(".pw-hide")) continue;
      if (n.classList.contains("glyph") && n.dataset.g && !n.contains(node)) return { ch: [...n.dataset.g].pop(), el: n, rect: n.getBoundingClientRect() };
      continue;
    }
    if (n.parentElement.closest(".pw-hide") || !n.data) continue;
    const k = n.data.length - 1;
    if (/\s/.test(n.data[k])) return null;
    return { ch: n.data[k], el: n.parentElement, rect: charBox(n, k) };
  }
  return null;
}
function firstChar(sup) {
  const walker = document.createTreeWalker(sup, NodeFilter.SHOW_TEXT);
  for (let n = walker.nextNode(); n; n = walker.nextNode()) {
    const k = n.data.search(/\S/);
    if (k >= 0 && !n.parentElement.closest(".pw-hide")) return { ch: n.data[k], el: n.parentElement, rect: charBox(n, k) };
  }
  return null;
}
// A card in the hand is tilted, and flies in from the deck shrunk: boxes
// measured on it then are wrong. So its maths is spaced on a copy laid flat,
// out of sight, and the spacing it's given there copied back.
// (todo: what the pass hasn't spaced yet, as a selector)
function spaceFlat(root, todo, pass) {
  for (const slot of root.querySelectorAll(".card-slot")) {
    if (!slot.offsetParent || slot.closest("[data-flat]") || !slot.querySelector(todo)) continue;
    const copy = slot.cloneNode(true);
    copy.dataset.flat = "";
    const still = "transform:none;translate:none;scale:none;rotate:none;perspective:none;transition:none;animation:none;";
    copy.style.cssText += still + "visibility:hidden";
    const card = copy.querySelector(".card");
    if (card) card.style.cssText += still;
    slot.after(copy);
    pass(copy);
    const from = copy.querySelectorAll("*"), to = slot.querySelectorAll("*");
    from.forEach((e, i) => {
      for (const side of ["marginLeft", "marginRight"]) if (to[i].style[side] !== e.style[side]) to[i].style[side] = e.style[side];
      for (const k of ["fit", "kern"]) if (k in e.dataset) to[i].dataset[k] = "";
    });
    copy.remove();
  }
}
function fitPowers(root = document) {
  if (!INK.ready) return;
  spaceFlat(root, ".pw-sup:not([data-fit])", fitPowers);
  const sups = [...root.querySelectorAll(".pw-sup:not([data-fit])")].filter((e) => e.offsetParent);
  if (!sups.length) return;
  // (the gap to keep: x²'s at the board's size, with the CSS margin)
  if (INK.gap === null) {
    const probe = document.createElement("span");
    probe.style.cssText = "position:absolute;left:0;top:0;visibility:hidden;font-size:32px;font-family:KaTeX_Main";
    probe.innerHTML = '<span class="var">x</span><span class="pw-sup">2</span>';
    document.body.append(probe);
    const x = probe.firstChild, two = probe.lastChild;
    INK.gap = inkGap({ ch: "x", el: x, rect: charBox(x.firstChild, 0) }, { ch: "2", el: two, rect: charBox(two.firstChild, 0) }) / 32;
    probe.remove();
  }
  for (const sup of sups) {
    sup.dataset.fit = "";
    const a = charBefore(sup), b = firstChar(sup);
    if (!a || !b) continue;
    const gap = inkGapAll(a, b);
    if (!isFinite(gap)) continue;  // (no rows level with each other)
    const size = parseFloat(getComputedStyle(a.el).fontSize), own = parseFloat(getComputedStyle(sup).fontSize);
    const margin = parseFloat(getComputedStyle(sup).marginLeft) + INK.gap * size - gap;
    sup.style.marginLeft = `${(Math.max(-0.05 * size, margin) / own).toFixed(3)}em`;
  }
}

// Optical kerning, scanline by scanline: where an italic letter meets a
// bracket or another letter — f(, x), (y, V : — the two are moved so their
// inks come TARGET apart, wherever they're level (as fitPowers does for a
// power). Only on one line of maths: nothing in a stack (∫'s and Σ's
// bounds, a fraction's top and bottom, a power or index) is kerned against
// what's beside it; nor spaced glyphs ( · , = ), nor letters inside one word.
// The font is trusted: a pair is pulled in by TIGHTEN at most, and pushed
// apart by LOOSEN at most.
const KERN = { TARGET: 0.15, TIGHTEN: 0.04, LOOSEN: 0.08,
  ROOTS: ".goal-box, .chip, .card-art, #goal, #enemyTitle, .title-stmt, .kern-root",
  LANES: ".leib-n, .leib-d, .evsub, .int-lims, .frac > span, .sum-sub, .sum-sup, sub, sup, .pw-sup, .bigint, .bigsum, .fact-note, .seg-label" };
// (each visible character of a root, in order: null where a space or a
// different lane comes between; a glyph's character is its ::before's)
function kernAtoms(root) {
  const out = [];
  const lane = (el) => el.closest(KERN.LANES);
  const visit = (node) => {
    for (const c of node.childNodes) {
      if (c.nodeType === 3) {
        if (c.parentElement.closest(".pw-hide")) continue;
        const chars = [...c.data];
        let at = 0;
        chars.forEach((ch, k) => {
          const i = at; at += ch.length;
          if (/\s/.test(ch)) { out.push(null); return; }
          out.push({ ch, text: c, i, k, n: chars.length, el: c.parentElement, lane: lane(c.parentElement) });
        });
        continue;
      }
      if (c.nodeType !== 1 || c.classList.contains("pw-hide")) continue;
      if (c.matches(".glyph[data-g]")) {
        const g = c.dataset.g, after = getComputedStyle(c, "::after").content;
        // (spaced — " · " — or two-part — dx — or big: a fixed space of its own)
        if (/^\s|\s$/.test(g) || [...g].length !== 1 || (after && after !== "none") || c.matches(".int-sym, .sum-sym")) { out.push(null); continue; }
        out.push({ ch: g, glyph: c, el: c, lane: lane(c) });
        continue;
      }
      visit(c);
    }
  };
  visit(root);
  return out;
}
// (an atom's box: a glyph's is its ::before's, past its padding)
function kernRect(a) {
  if (!a.glyph) return charBox(a.text, a.i);
  const r = a.glyph.getBoundingClientRect(), cs = getComputedStyle(a.glyph);
  return { left: r.left + parseFloat(cs.paddingLeft), top: r.top, right: r.right - parseFloat(cs.paddingRight) };
}
// (what may move: an element that starts at b, else one that ends at a — never
// a root, and never half a text: "2)" stays as the font set it)
function kernHandle(a, b, root) {
  const starts = (x) => x.glyph ?? (x.k === 0 && x.el !== root && x.el.firstChild === x.text ? x.el : null);
  const ends = (x) => x.glyph ?? (x.k === x.n - 1 && x.el !== root && x.el.lastChild === x.text ? x.el : null);
  const el = starts(b);
  if (el) return [el, "marginLeft"];
  const e = ends(a);
  return e ? [e, "marginRight"] : null;
}
function kernInk(scope = document) {
  if (!INK.ready) return;
  spaceFlat(scope, ".card-art:not([data-kern])", kernInk);
  const roots = [...scope.querySelectorAll(KERN.ROOTS)].filter((r) => !r.dataset.kern && r.offsetParent && !r.querySelector(KERN.ROOTS));
  const moves = [];
  for (const root of roots) {
    root.dataset.kern = "";
    const list = kernAtoms(root);
    for (let i = 1; i < list.length; i++) {
      const a = list[i - 1], b = list[i];
      if (!a || !b || a.lane !== b.lane) continue;
      if (a.text && a.text === b.text) continue;  // (inside one text: the font's own spacing)
      const italic = (x) => x.el.closest(".var") || x.glyph?.matches(".var");
      const bracket = (x) => /[()[\]]/.test(x.ch);
      // (an italic letter by a bracket or another letter: where the font's
      // spacing, made for upright text, goes wrong)
      if (!((italic(a) || italic(b)) && (bracket(a) || bracket(b) || (italic(a) && italic(b))))) continue;
      if (!/[\p{L}\p{N}()[\]]/u.test(a.ch) || !/[\p{L}\p{N}()[\]]/u.test(b.ch)) continue;
      const h = kernHandle(a, b, root);
      if (!h) continue;
      const gap = inkGapAll({ ch: a.ch, el: a.el, rect: kernRect(a) }, { ch: b.ch, el: b.el, rect: kernRect(b) });
      if (!isFinite(gap)) continue;
      const em = parseFloat(getComputedStyle(b.el).fontSize);
      const move = Math.max(-KERN.TIGHTEN * em, Math.min(KERN.LOOSEN * em, KERN.TARGET * em - gap));
      if (Math.abs(move) >= 0.3) moves.push([...h, move]);
    }
  }
  // (all measured first, then all moved: one layout, not one per pair)
  for (const [el, side, move] of moves) el.style[side] = `${((parseFloat(getComputedStyle(el)[side]) || 0) + move).toFixed(2)}px`;
}

// Small notation, drawn as maths (all of Lean's characters stay on the
// page, hidden or restyled, so hover and highlights line up as before; a
// replacement glyph is drawn by CSS, so it isn't text):
//   fun x y => e   as  x y ↦ e
//   ↑n           with the ↑ faint (a cast: the same number, another type)
//   Real.cos x   as  cos x, Real.pi as π
//   ZMod 7       as  ℤ₇
//   ∑ k ∈ range n, f k   as  Σ with "k < n" underneath; Ico a b as
//   k ∈ [a, b), Icc a b as k ∈ [a, b]; any other ∑ x ∈ S, … or ∑ i, …
//   gets Σ with what it ranges over underneath
// A whole number as written (not part of a name, nor a decimal)
const NUMERAL = /(?<![\p{L}\p{N}_.'₀-₉])\d+(?![\p{L}\p{N}_.'])/gu;
// Each number in Lean's text, in order: its clock's size when its type is
// ZMod n (n ≠ 10), else null. Null if there are none.
function clockNumbers(table) {
  if (!table?.pieces?.some((q) => q.type?.startsWith("ZMod "))) return null;
  const t = table.text;
  const out = [...t.matchAll(NUMERAL)].map((m) => {
    const s = [...t.slice(0, m.index)].length, e = s + m[0].length;  // (pieces count code points)
    const z = table.pieces.find((q) => q.s === s && q.e === e)?.type?.match(/^ZMod (\d+)$/);
    return z && z[1] !== "10" ? z[1] : null;
  });
  return out.some(Boolean) ? out : null;
}
let evalIds = 0;  // (each derivative's lambda: its own, page-wide, so its bound s isn't another's)
function prettyGlyphs(html, table) {
  const clocks = clockNumbers(table);
  const funs = typeof funNames !== "undefined" && funNames.size ? [...funNames].filter((n) => /^[\p{L}_][\p{L}\p{N}_'₀-₉]*$/u.test(n)) : [];
  if (!clocks && !funs.length && !/\p{Lu}[\p{L}\p{N}_']*(?:<\/span>)? \(/u.test(html) && !/=&gt;|!\[|↑|Real\.|∑|SeqLim|TendsTo|∫|partial[XY]|deriv|dot|cross|divergence|curl|gradient|length|var vec|Vec|Fin [23]|⬝ᵥ|ZMod|Function\.|class="def/.test(html)) return html;
  // (worked on in a document of its own, thrown away after: the Ranges used
  // here would otherwise live on in the page's, each one updated on every
  // change to the page until it's collected — slower and slower)
  const doc = document.implementation.createHTMLDocument("");
  const box = doc.createElement("div");
  box.innerHTML = html;
  const chars = [];
  const walker = doc.createTreeWalker(box, NodeFilter.SHOW_TEXT);
  for (let n; (n = walker.nextNode());) for (let k = 0; k < n.data.length; k++) chars.push([n, k]);
  const text = chars.map(([n, k]) => n.data[k]).join("");
  const jobs = [];  // [index, class, glyph?] — done last to first, so earlier places stay put
  // (one change per character: the first to claim it — SeqLim's lambda, say,
  // before the plain fun ↦ rule)
  const claimed = new Set();
  const evals = [];  // (each derivative drawn with its bar: bigEvals, after)
  const glyph = (i, g, gcls = "glyph") => { if (!claimed.has(i)) { claimed.add(i); jobs.push([i, "pw-hide", g, gcls]); } };
  const hide = (i) => { if (!claimed.has(i)) { claimed.add(i); jobs.push([i, "pw-hide"]); } };
  const insert = (i, g, cls = "glyph") => jobs.push([i, null, g, cls]);  // (a glyph before character i, hiding nothing)
  // SeqLim a L (Real Analysis: a converges to L) as lim with n → ∞ under
  // it, then aₙ = L; SeqLim (fun k => e) L as lim (k → ∞) e = L.
  const argEnd = (i) => {  // one argument from i: a bracketed group, or a run up to a space or closing bracket
    // (a lambda unbracketed — f fun p => e, as Lean prints a last argument —
    // runs to the end of what it's in: the first closing bracket unmatched)
    if (text.startsWith("fun ", i)) { let d = 0; for (let k = i; k < text.length; k++) { if ("([{⟨".includes(text[k])) d++; else if (")]}⟩".includes(text[k]) && --d < 0) return k; } return text.length; }
    if (text[i] === "(") { let d = 0; for (let k = i; k < text.length; k++) { if (text[k] === "(") d++; else if (text[k] === ")" && --d === 0) return k + 1; } return -1; }
    // (a vector, ![a, b, c]: to its closing bracket)
    if (text.startsWith("![", i)) { let d = 0; for (let k = i + 1; k < text.length; k++) { if (text[k] === "[") d++; else if (text[k] === "]" && --d === 0) return k + 1; } return -1; }
    let k = i;
    while (k < text.length && !/[\s()]/.test(text[k])) k++;
    return k > i ? k : -1;
  };
  // The arguments a function is given, from just after its name: each a
  // space and then something that can be one (a name, a number, a bracket).
  const calls = (k) => {
    const out = [];
    while (text[k] === " " && /[\p{L}\p{N}_(!?⟨↑]/u.test(text[k + 1] ?? "")) {
      const e = argEnd(k + 1);
      if (e < 0) break;
      out.push([k + 1, e]);
      k = e;
    }
    return out;
  };
  // …each in brackets of its own: f(x)(y). A glyph for each bracket, set before the
  // hidden space, outside the argument (a variable's colour isn't the
  // bracket's). pre: a "]" closing something before them, ∇·[F](p).
  const notHead = new Set();
  const bracket = (k, pre = "", head = -1) => {
    const args = calls(k);
    if (!args.length) return;
    const own = args.map(([a, e]) => text[a] === "(" && text[e - 1] === ")");
    // (a bracket goes before anything else drawn at its place: the dx after
    // an integrand ending in f(2) comes after the ")")
    const late = () => { jobs[jobs.length - 1].late = true; };
    args.forEach(([a, e], i) => {
      hide(a - 1);
      notHead.add(a);  // (a function given as an argument — patch — takes none itself)
      // (pre a glyph of its own, styled as it is: ∇·[F](p)'s ])
      // (")" and "(" glyphs of their own, each braced with its argument on
      // hover; made "(" first: each made at a place lands before the last)
      if (!own[i]) { insert(a - 1, "("); late(); }
      if (i && !own[i - 1]) { insert(a - 1, ")"); late(); }
      if (!i && pre) { insert(a - 1, pre, "glyph opbr"); late(); }
    });
    if (!own[own.length - 1]) { insert(args[args.length - 1][1], ")"); late(); }
    // (Lean's brackets round a call ending in an unbracketed lambda —
    // (f fun p => e) = …, or the = … would be in the lambda — have no work
    // to do once the lambda has brackets of its own: hidden)
    const [la, le] = args[args.length - 1];
    if (text.startsWith("fun ", la) && text[le] === ")" && head > 0 && text[head - 1] === "(") { hide(head - 1); hide(le); }
  };
  // (our Limits world's TendsTo a s, the same)
  for (const m of text.matchAll(/(?<![\w.])(?:SeqLim|TendsTo) (?=\S)/g)) {
    const a0 = m.index + m[0].length, a1 = argEnd(a0);
    if (a1 < 0 || text[a1] !== " ") continue;
    const l0 = a1 + 1, l1 = argEnd(l0);
    if (l1 < 0) continue;
    const fn = text.slice(a0, a1).match(/^\(fun ([\w'₀-₉]+) =>\s/u);
    // (drawn as lim: neither SeqLim — a documented definition — nor its
    // sequence — b : ℕ → ℝ — is applied as a function too: not (b)(L⁻¹))
    notHead.add(m.index); notHead.add(a0);
    for (let k = m.index; k < a0; k++) hide(k);  // "SeqLim "
    insert(m.index, "lim", "glyph limg");
    jobs[jobs.length - 1].push(`${fn ? fn[1] : "n"} → ∞`);
    if (fn) {
      // (a body with an operator at its top keeps its brackets: lim (a k + b k), not lim a k + b k)
      const body = text.slice(a0 + fn[0].length, a1 - 1);
      let d = 0, op = false;
      for (let k = 0; k < body.length; k++) {
        if ("([{".includes(body[k])) d++; else if (")]}".includes(body[k])) d--;
        // (not /: a stacked fraction needs no brackets)
        else if (d === 0 && body[k] === " " && /^[+\-−*×·=<>≤≥∧∨•]\s/.test(body.slice(k + 1))) op = true;
      }
      for (let k = a0 + (op ? 1 : 0); k < a0 + fn[0].length; k++) hide(k);
      if (!op) hide(a1 - 1);
    }
    else insert(a1, "n", "glyph seq-n");
    glyph(a1, " = ");
    if (text[l0] === "(" && text[l1 - 1] === ")") { hide(l0); hide(l1 - 1); }
  }
  // An operator's function in square brackets, then the point it's taken
  // at, bracketed as any function's arguments — ∂ₓ[s t ↦ s² + t²](x)(y),
  // d/dt[t ↦ t·2](0), as ∇·[F](p) — so it's plain what's differentiated
  // and where: not ∂ₓ of (s² + t²)(x)(y). (Neither the operator — deriv, a
  // documented definition — nor its function is applied as well.)
  const opArgs = (head, a0) => {
    notHead.add(head); notHead.add(a0);
    if (text[a0 - 1] !== " ") return;
    const a1 = argEnd(a0);
    if (a1 < 0) return;
    hide(a0 - 1);
    const more = calls(a1).length;
    if (text[a0] === "(" && text[a1 - 1] === ")") {
      glyph(a0, "[", "glyph opbr"); glyph(a1 - 1, "]", "glyph opbr");
      bracket(a1);
    } else {
      insert(a0, "[", "glyph opbr");
      if (more) bracket(a1, "]"); else insert(a1, "]", "glyph opbr");
    }
  };
  // Derivatives (Vector Calculus), as in print. Given a lambda and its
  // point, in Leibniz's notation with the bar saying where it's taken:
  //   partialX (fun s t => e) a b   as  ∂/∂s (e) |₍ₛ,ₜ₎₌₍ₐ,ᵦ₎
  //   partialY: ∂/∂t — the lambda's second input, whatever it's called
  //   deriv (fun t => e) a          as  d/dt (e) |ₜ₌ₐ
  // Nothing is put into e: partialX (fun s t => s² + t²) x x is ∂/∂s of
  // s² + t², then taken at (x, x) — not ∂/∂x of x² + x², which is 4x.
  // Anything else — a named function, or one not given its point — as an
  // operator on a function, which needs no names for its inputs:
  // ∂₁[f](x)(y), ∂₂[f], D[f](a).
  const leibniz = (head, a0, slot, n, d) => {
    if (text[a0 - 1] !== " " || text[a0] !== "(") return false;
    const a1 = argEnd(a0);
    if (a1 < 0) return false;
    // (its binders: names, or typed — fun (s : ℝ) t =>, the types hidden with the rest)
    const NAME = "[\\p{L}_][\\p{L}\\p{N}_'₀-₉]*";
    const lam = text.slice(a0, a1).match(new RegExp(`^\\(fun ((?:(?:${NAME}|\\((?:${NAME} )+: [^()]+\\)) )+)=> `, "u"));
    if (!lam) return false;
    const vars = lam[1].replace(/ : [^()]+\)/g, "").replace(/\(/g, "").trim().split(/ +/);
    const args = calls(a1);
    if (vars.length !== n || args.length !== n) return false;
    notHead.add(head); notHead.add(a0);
    const id = String(++evalIds);
    for (let k = head; k < a0; k++) hide(k);  // "partialX "
    for (let k = a0 + 1; k < a0 + lam[0].length; k++) hide(k);  // "fun s t => "
    // The lambda's brackets: none round a body that can't be misread —
    // d/dt t², d/dt sin t — else faint square ones, the body's alone (not
    // a bracket of the maths): d/dt [t + 1], d/dt [∂/∂b … |…]
    const body = text.slice(a0 + lam[0].length, a1 - 1);
    let depth = 0, plain = !/^[-−¬↑]/.test(body) && !/partial[XY]|deriv|∑|∏|∫|fun /.test(body);
    for (let k = 0; plain && k < body.length; k++) {
      if ("([{⟨".includes(body[k])) depth++; else if (")]}⟩".includes(body[k])) depth--;
      else if (depth === 0 && body[k] === " " && /^(?:[+\-−*×·/=<>≤≥∧∨•∘%]|∣|⬝ᵥ|&[lg]t;)/.test(body.slice(k + 1))) plain = false;
    }
    if (plain) { hide(a0); hide(a1 - 1); }
    else { glyph(a0, "[", "glyph evbr"); glyph(a1 - 1, "]", "glyph evbr"); }
    // Taken at its own names — partialX (fun x y => e) x y — it's just
    // ∂/∂x e: no bar, and its x and y are the proof's x and y (not muted)
    if (args.every(([a, e], i) => text.slice(a, e) === vars[i])) {
      insert(head, d, "leib"); jobs.at(-1).push(`${vars[slot]}|`);
      for (const [a, e] of args) for (let k = a - 1; k < e; k++) hide(k);
      args.forEach(([a]) => notHead.add(a));
      evals.push({ lam: [a0, a1], vars, free: true });
      return true;
    }
    insert(head, d, "leib"); jobs.at(-1).push(`${vars[slot]}|${id}`);
    // the bar, then the point small below it: (s,t)=(a,b), or t=a
    hide(a1);
    // (the bar made last: each glyph made at a place lands before the last)
    insert(a1, "", "evat"); jobs.at(-1).push(`${vars.join(" ")}|${id}`);
    insert(a1, "", "glyph evbar"); jobs.at(-1).push(id);
    args.forEach(([a, e], i) => {
      notHead.add(a);
      if (i) glyph(a - 1, ",");
      if (text[a] === "(" && text[e - 1] === ")") { hide(a); hide(e - 1); }
    });
    insert(args[n - 1][1], n > 1 ? ")" : "", "glyph evend"); jobs.at(-1).late = true; jobs.at(-1).push(id);
    evals.push({ id, lam: [a0, a1], vars });
    return true;
  };
  for (const m of text.matchAll(/(?<![\w.])partial([XY])(?![\w'])/g)) {
    const slot = m[1] === "X" ? 0 : 1;
    if (leibniz(m.index, m.index + 9, slot, 2, "∂")) continue;
    for (let k = 0; k < 8; k++) hide(m.index + k);
    insert(m.index, "∂", "glyph deriv");
    jobs[jobs.length - 1].push(slot ? "2" : "1");
    opArgs(m.index, m.index + 9);
  }
  for (const m of text.matchAll(/(?<![\w.])deriv(?![\w'])/gu)) {
    if (leibniz(m.index, m.index + 6, 0, 1, "d")) continue;
    for (let k = 0; k < 5; k++) hide(m.index + k);
    insert(m.index, "D", "glyph deriv-op");
    opArgs(m.index, m.index + 6);
  }
  // Vectors, as printed: dot u v as u · v, cross u v as u × v (bracketed
  // when it's applied further: (u × v) 0), divergence F as ∇·F, curl F as
  // ∇×F, gradient f as ∇f, length v as ‖v‖, lengthSq v as ‖v‖².
  for (const m of text.matchAll(/(?<![\w.'])(dot|cross|divergence|curl|gradient|lengthSq|length) (?=\S)/g)) {
    const a0 = m.index + m[0].length, a1 = argEnd(a0);
    if (a1 < 0) continue;
    const name = m[1];
    if (name === "dot" || name === "cross") {
      if (text[a1] !== " ") continue;
      const b1 = argEnd(a1 + 1);
      if (b1 < 0) continue;
      // (applied further — a component, cross u v 0 — or under a function: brackets)
      const more = text[b1] === " " && /^[\w(!?]/.test(text.slice(b1 + 1));
      for (let k = m.index; k < a0; k++) hide(k);
      if (more) { insert(m.index, "(", "glyph"); insert(b1, ")", "glyph"); }
      glyph(a1, name === "dot" ? " · " : " × ");
      continue;
    }
    for (let k = m.index; k < a0; k++) hide(k);
    if (name.startsWith("length")) {
      insert(m.index, "‖", "glyph vbar");
      insert(a1, name === "lengthSq" ? "‖²" : "‖", "glyph vbar");
      continue;
    }
    // The function it's given in square brackets — ∇·[F] — and then what
    // that's applied to, as any function's: ∇·[radial](p). (A bracketed
    // function trades its round brackets for the square ones.)
    const op = { divergence: "∇·", curl: "∇×", gradient: "∇" }[name];
    notHead.add(a0);
    const more = calls(a1).length;
    if (text[a0] === "(" && text[a1 - 1] === ")") {
      insert(m.index, op, "glyph nabla");
      glyph(a0, "[", "glyph opbr"); glyph(a1 - 1, "]", "glyph opbr");
      bracket(a1);
    } else {
      // (the [ made first: each glyph made at a place lands before the last)
      insert(m.index, "[", "glyph opbr");
      insert(m.index, op, "glyph nabla");
      if (more) bracket(a1, "]"); else insert(a1, "]", "glyph opbr");
    }
  }
  // The game's functions applied — directional f p u — as f(x)(y)(z): a
  // bracket for each argument, so it's plain where each one ends, and that
  // it's curried (one at a time) isn't hidden. A bracketed argument keeps
  // its own. (Not a function given to ∇·, ∇×, ∇: that's (∇·F)(p) above.)
  if (typeof defDocs !== "undefined" && defDocs.size) {
    // (names that are words: not notation the game documents, like + — a + b
    // isn't + applied to b)
    const names = [...defDocs.keys()].filter((n) => /^[\p{L}_]/u.test(n) && !/^(?:VectorCalculus\.)?(?:Vec|Field|dot|cross|divergence|curl|gradient|lengthSq|length)$/.test(n))
      .sort((a, b) => b.length - a.length).map(reEsc);
    if (names.length) for (const m of text.matchAll(new RegExp(`(?<![\\p{L}\\p{N}_'.])(?:${names.join("|")})(?![\\p{L}\\p{N}_'.])`, "gu"))) {
      if (!notHead.has(m.index)) bracket(m.index + m[0].length, "", m.index);
    }
  }
  // The board's own functions too (f : ℕ → ℕ): f 3 as f(3), as in print.
  if (funs.length) for (const m of text.matchAll(new RegExp(`(?<![\\p{L}\\p{N}_'.])(?:${funs.map(reEsc).join("|")})(?![\\p{L}\\p{N}_'.₀-₉])`, "gu"))) {
    if (!notHead.has(m.index)) bracket(m.index + m[0].length, "", m.index);
  }
  // A named property or structure given a bracketed argument — Even (n ^ 2)
  // — touches it, as in print: Even(n²). (Lean's space hidden; Even n stays.)
  for (const m of text.matchAll(/(?<![\p{L}\p{N}_'.])\p{Lu}[\p{L}\p{N}_']*(?= \()/gu))
    if (!/^(?:Type|Prop|Sort)$/.test(m[0])) hide(m.index + m[0].length);
  // (and two of them joined, (g ∘ f) x as (g ∘ f)(x))
  if (funs.length) for (const m of text.matchAll(/\([^()]* ∘ [^()]*\)/g)) bracket(m.index + m[0].length);
  // (fun a b => e as a b ↦ e
  // The game's Vec — Fin 3 → ℝ, three real coordinates — as ℝ³, its usual
  // name (and Fin 2 → ℝ, the plane's vectors, as ℝ²).
  for (const m of text.matchAll(/(?<![\w.'])(?:VectorCalculus\.)?Vec(?![\w'.])|(?<![\w.'])Fin ([23]) → ℝ(?![\w'²³ ]| →)/g)) {
    glyph(m.index, m[1] === "2" ? "ℝ²" : "ℝ³");
    for (let k = 1; k < m[0].length; k++) hide(m.index + k);
  }
  // Mathlib's dot product, u ⬝ᵥ v (the ᵥ: for vectors, not matrices), as u · v
  for (const m of text.matchAll(/⬝ᵥ/g)) { glyph(m.index, "·"); hide(m.index + 1); }
  // Function.Injective f as Injective f (and Surjective, Bijective): the
  // namespace is Lean's filing, not part of the idea
  for (const m of text.matchAll(/(?<![\w.'])Function\.(?=(?:Injective|Surjective|Bijective)(?![\w'.]))/g))
    for (let k = 0; k < m[0].length; k++) hide(m.index + k);
  // Clock arithmetic, ZMod 7 (the numbers 0 … 6, where 7 is 0), as ℤ₇.
  for (const m of text.matchAll(/(?<![\w.'])ZMod (\d+)(?![\w'.])/g)) {
    glyph(m.index, "ℤ" + [...m[1]].map((d) => "₀₁₂₃₄₅₆₇₈₉"[d]).join(""));
    for (let k = 1; k < m[0].length; k++) hide(m.index + k);
  }
  // (fun a b => e as a b ↦ e: the ↦ says it's a function — curried, so no commas)
  for (const m of text.matchAll(/\bfun\b[^=↦]*?(=>)/g)) {
    const i = m.index + m[0].length - 2;
    glyph(i, "↦"); hide(i + 1);
    for (let k = 0; k < 4; k++) hide(m.index + k);
  }
  for (const m of text.matchAll(/↑/g)) jobs.push([m.index, "cast"]);
  // A vector, ![a, b, c]: its ![ and ] say what they are on hover (vecbr, tipped below)
  for (const m of text.matchAll(/!\[/g)) {
    let depth = 0, j = m.index + 1;
    for (; j < text.length; j++) { if (text[j] === "[") depth++; else if (text[j] === "]" && --depth === 0) break; }
    if (j >= text.length) continue;
    for (const k of [m.index, m.index + 1, j]) jobs.push([k, "vecbr"]);
  }
  for (const m of text.matchAll(/(?<![\w.])Real\.(pi\b|sin|cos|tan|exp|log|sinh|cosh|arctan|arcsin|arccos)\b/g)) {
    for (let k = 0; k < 5; k++) hide(m.index + k);
    if (m[1] === "pi") { glyph(m.index + 5, "π"); hide(m.index + 6); }
  }
  // Sums: Σ with its bounds below and above (bigSums, after). Here, what
  // it ranges over is put as maths:
  //   Icc a b    k = a below, b above
  //   range n    k = 0 below, n − 1 above   (Ico a b: k = a, b − 1)
  // — when that top is simple: a name (n − 1), a number (one less), or
  // something + 1 (shown without the + 1). Otherwise, underneath only:
  // k < n, k ∈ [a, b).
  const sums = [];
  for (const m of text.matchAll(/∑(?!')/g)) {
    let depth = 0, j = m.index + 1;
    for (; j < text.length; j++) {
      if ("([{⟨".includes(text[j])) depth++;
      else if (")]}⟩".includes(text[j])) depth--;
      else if (text[j] === "," && depth === 0) break;
    }
    if (j >= text.length) continue;
    const sum = { s: m.index, j, sup: null };
    sums.push(sum);
    const bind = text.slice(m.index + 1, j);
    const b = bind.match(/^\s*[\w'₀-₉]+ (∈) (range|Ico|Icc) (.+)$/u);
    if (!b) continue;
    const at = m.index + 1 + bind.indexOf("∈ " + b[2]);  // the ∈
    const argsAt = at + 2 + b[2].length + 1;
    // its arguments: split at top-level spaces
    const args = [];
    let d = 0, start = argsAt;
    for (let k = argsAt; k <= j; k++) {
      const c = k < j ? text[k] : " ";
      if ("([".includes(c)) d++; else if (")]".includes(c)) d--;
      else if (c === " " && d === 0) { args.push([start, k]); start = k + 1; }
    }
    if (args.length !== (b[2] === "range" ? 1 : 2)) continue;
    const str = ([s0, e0]) => text.slice(s0, e0);
    const bare = ([s0, e0]) => { if (text[s0] === "(" && text[e0 - 1] === ")") { hide(s0); hide(e0 - 1); } };
    // the top of a range/Ico, one less: can it be shown simply?
    const top = b[2] === "range" ? args[0] : args[1];
    const t = str(top);
    const lessOne = /^\d+$/.test(t) ? "number" : /^[\w'₀-₉.]+$/u.test(t) ? "name" : /^\(.+ \+ 1\)$/.test(t) ? "plus" : null;
    for (let k = at + 2; k < argsAt; k++) hide(k);  // "range " / "Ico " / "Icc "
    if (b[2] === "Icc" || lessOne) {
      glyph(at, b[2] === "range" ? "= 0" : "=");
      if (b[2] !== "range") { bare(args[0]); hide(args[0][1]); }  // (k = a, and the space before the top)
      else hide(at + 1);
      sum.sup = top[0];
      if (b[2] === "Icc") { bare(top); continue; }
      if (lessOne === "number") { glyph(top[0], String(Number(t) - 1)); for (let k = top[0] + 1; k < top[1]; k++) hide(k); }
      else if (lessOne === "name") insert(top[1], " − 1");
      else { hide(top[0]); for (let k = top[1] - 5; k < top[1]; k++) hide(k); }  // ( … + 1)
      continue;
    }
    if (b[2] === "range") { glyph(at, "<"); bare(args[0]); continue; }
    insert(args[0][0], "["); bare(args[0]);
    glyph(args[0][1], ", "); bare(args[1]);
    insert(j, b[2] === "Ico" ? ")" : "]");
  }
  // Integrals: ∫ (x : ℝ) in a..b, f as ∫ with b above and a below, then f dx;
  // ∫ (x : ℝ) (y : ℝ) in a..b, f (nested, the same bounds) as ∫∫ … dy dx.
  // Where f ends: Lean's table says (the integral's piece), else the first
  // =, <, ∧, … outside brackets (∫ takes everything above those).
  const ints = [];
  const leanAt = table?.text === text ? null : undefined;  // (the table's places are Lean's: usable when the text is the same)
  for (const m of text.matchAll(/∫ ((?:\([\w'₀-₉]+ : [^()]+\) ?)+)in /gu)) {
    const vars = [...m[1].matchAll(/\(([\w'₀-₉]+) :/gu)].map((v) => v[1]);
    const a0 = m.index + m[0].length;
    let depth = 0, dots = -1, j = a0;
    for (; j < text.length; j++) {
      if ("([{⟨".includes(text[j])) depth++;
      else if (")]}⟩".includes(text[j])) depth--;
      else if (depth === 0 && dots < 0 && text.startsWith("..", j)) dots = j;
      else if (depth === 0 && text[j] === ",") break;
    }
    if (dots < 0 || j >= text.length) continue;
    let end = -1;
    if (leanAt === null) {
      const cps = [...text];  // (Lean counts code points)
      let best = null;
      const ci = [...text.slice(0, m.index)].length;
      // (the narrowest piece from the ∫ past its comma: the integral — not
      // the = it starts, ∫ … , 1 = 3, which starts at the ∫ too)
      const cj = [...text.slice(0, j + 1)].length;
      for (const p of table.pieces) if (p.s === ci && p.e > cj && (!best || p.e < best.e)) best = p;
      if (best) end = cps.slice(0, best.e).join("").length;
    }
    if (end < 0) {
      depth = 0;
      for (end = j + 1; end < text.length; end++) {
        if ("([{⟨".includes(text[end])) depth++;
        else if (")]}⟩".includes(text[end]) && --depth < 0) break;
        else if (depth === 0 && /^ (=|≠|<|>|≤|≥|∧|∨|→|↔|,) /.test(text.slice(end, end + 4))) break;
      }
    }
    for (let k = m.index + 1; k < a0; k++) hide(k);  // " (x : ℝ) (y : ℝ) in "
    hide(dots); hide(dots + 1);
    hide(j);  // (the comma: the space after it stays, before f)
    const lo = text.slice(a0, dots), hi = text.slice(dots + 2, j);
    // the other ∫ of a nested one: drawn, with the same bounds (if short)
    for (let v = 1; v < vars.length; v++) {
      insert(m.index, "∫", "intcopy");
      jobs[jobs.length - 1].push(lo.length + hi.length <= 12 ? `${lo}|${hi}` : "");
    }
    // dx, its x a variable like the others (hovering any x lights it too);
    // nested: dz dy dx, innermost first (each insert lands before the last)
    for (const v of vars) { insert(end, "d", "glyph dx var"); jobs[jobs.length - 1].push(v); }
    ints.push({ s: m.index, lo: [a0, dots], hi: [dots + 2, j] });
  }
  // A number on a clock — 3 : ZMod 12 — with its clock small after it, 3₁₂
  // (but not on ZMod 10's, which would read as the base). Lean's numbers
  // and the page's are the same ones in the same order: the k-th of each.
  if (clocks) {
    const here = [...text.matchAll(NUMERAL)];
    if (here.length === clocks.length) here.forEach((m, k) => { if (clocks[k]) insert(m.index + m[0].length, clocks[k], "glyph clock-sub"); });
  }
  // (last to first; at one place: what hides or restyles Lean's character
  // first, then the glyphs inserted before it, in the order they were made —
  // each lands before the one made before it (dz dy dx) — brackets last, so
  // leftmost)
  jobs.forEach((j, n) => { j.seq = n; });
  jobs.sort((a, b) => b[0] - a[0] || (a[1] ? 0 : 1) - (b[1] ? 0 : 1) || (a.late ? 1 : 0) - (b.late ? 1 : 0) || a.seq - b.seq);
  for (const [i, cls, g, gcls, under] of jobs) {
    // (a glyph at the very end goes after the last character)
    const [n, k] = i < chars.length ? chars[i] : [chars[chars.length - 1][0], chars[chars.length - 1][1] + 1];
    if (!cls && gcls === "intcopy") {  // another ∫ of a nested integral, with its bounds
      const big = doc.createElement("span");
      const [lo, hi] = (under || "|").split("|");
      // (bounds too long to repeat: a bare ∫, spaced as one, not crowding the next)
      big.className = lo || hi ? "bigint" : "bigint bare";
      big.innerHTML = `<span class="int-sym glyph" data-g="∫"></span><span class="int-lims"><span class="int-sup glyph"></span><span class="int-sub glyph"></span></span>`;
      big.querySelector(".int-sup").dataset.g = hi;
      big.querySelector(".int-sub").dataset.g = lo;
      tipGlyph(big.querySelector(".int-sym"), "∫", "");
      const r = doc.createRange();
      r.setStart(n, k); r.collapse(true);
      r.insertNode(big);
      continue;
    }
    if (!cls && (gcls === "leib" || gcls === "evat")) {
      // ∂/∂s stacked (leib), or the point's left side under the bar,
      // (s,t)= (evat): drawn, each bound name a variable of its own
      // lambda's (data-b), lit with the s and t of e, not a free s
      const [names, id] = under.split("|");
      const el = doc.createElement("span");
      const part = (g, c = "glyph") => { const p = doc.createElement("span"); p.className = c; p.dataset.g = g; return p; };
      const bound = (v) => { const p = part(v, "glyph var leib-v"); p.dataset.v = v; if (id) p.dataset.b = id; return p; };
      if (gcls === "leib") {
        el.className = "leib glyph";
        if (id) el.dataset.b = id;
        const den = doc.createElement("span");
        den.className = "leib-d";
        den.append(part(g), bound(names));
        el.append(part(g, "glyph leib-n"), den);
        tipGlyph(el, g === "d" ? "d/dt" : "∂/∂", "");
        el.dataset.sym = `${g}/${g}${names}`;  // (its name in the tip's heading)
      } else {
        el.className = "evat glyph";
        el.dataset.b = id;
        const vs = names.split(" ");
        if (vs.length > 1) el.append(part("("));
        vs.forEach((v, i) => { if (i) el.append(part(",")); el.append(bound(v)); });
        el.append(part(vs.length > 1 ? ")=(" : "="));
      }
      const r = doc.createRange();
      r.setStart(n, k); r.collapse(true);
      r.insertNode(el);
      continue;
    }
    if (!cls) {  // a glyph alone, before the character
      const shown = doc.createElement("span");
      shown.className = gcls;
      shown.dataset.g = g;
      if (under) shown.dataset[gcls.includes("dx") ? "v" : gcls.includes("deriv") ? "sub" : /evend|evbar/.test(gcls) ? "b" : "under"] = under;
      tipGlyph(shown, g, gcls);
      // (at the edge of a variable's or symbol's own span — the ) after the
      // last a of Antitone a — it goes outside it, not taking its colour)
      let at = n;
      const edge = k === 0 ? "firstChild" : k === n.length ? "lastChild" : null;
      // (nor inside what's hidden, starting just there — the ) of f x ^ 2,
      // (f x)², before the hidden " ^ ": f(x)², not f(x²)
      while (edge && at.parentElement?.matches(edge === "firstChild" ? ".var, .sym, .def, .pw-hide" : ".var, .sym, .def") && at.parentElement[edge] === at) at = at.parentElement;
      if (at !== n) { if (edge === "firstChild") at.before(shown); else at.after(shown); continue; }
      const r = doc.createRange();
      r.setStart(n, k); r.collapse(true);
      r.insertNode(shown);
      continue;
    }
    const r = doc.createRange();
    r.setStart(n, k); r.setEnd(n, k + 1);
    const span = doc.createElement("span");
    span.className = cls;
    r.surroundContents(span);
    if (g) {
      const shown = doc.createElement("span");
      shown.className = gcls;
      shown.dataset.g = g;
      tipGlyph(shown, g, gcls);
      span.before(shown);
    }
  }
  if (typeof TIPS !== "undefined") for (const v of box.querySelectorAll(".vecbr")) { v.dataset.tip = TIPS["!["]; v.dataset.sym = "![ ]"; v.classList.add("sym"); }
  // (a character drawn as a glyph — ℝ as 𝐑 — whose character is now hidden,
  // the ℝ of ∫ (x : ℝ) in …: its glyph goes too)
  for (const h of box.querySelectorAll(".pw-hide > .pw-hide:only-child")) {
    const g = h.parentElement.previousElementSibling;
    if (g?.matches(".glyph:not(.pw-hide)")) g.classList.add("pw-hide");
  }
  components(box);
  if (sums.length) bigSums(box, sums);
  if (ints.length) bigInts(box, ints);
  if (evals.length) bigEvals(box, evals);
  return box.innerHTML;
}
// The maths drawn back as Lean, for copying: every character of Lean's
// that's hidden comes back, what's only drawn (glyphs, ours by CSS) goes,
// and what's drawn in place of Lean's is undone — a stacked fraction as
// a / b, a sequence's aₙ as a n, × as *, − as -.
const NUMBER_SETS = "ℕℤℚℝℂ";
// (a binder, (x : A), just before end — brackets inside it and all)
function binderBefore(t, end) {
  if (t[end - 1] !== ")") return false;
  let d = 0, k = end - 1;
  for (; k >= 0; k--) { if (t[k] === ")") d++; else if (t[k] === "(" && --d === 0) break; }
  return k >= 0 && /^\([\p{L}_][\p{L}\p{N}_'₀-₉]* : /u.test(t.slice(k, end));
}
function leanText(node) {
  const of = (n) => {
    let out = "";
    for (const c of n.childNodes) {
      if (c.nodeType === 3) { out += c.data; continue; }
      if (c.nodeType !== 1 || c.matches(".glyph, .dir")) continue;  // (drawn, not Lean's)
      if (c.matches(".colon")) { out += " : "; continue; }  // (a fact's h : …, spaced by CSS)
      if (c.matches(".assumed-tag")) continue;
      if (c.matches(".frac") && c.children.length === 2) {
        // (each side as mathBody found it: a name, or a bracketed group — its brackets dropped)
        const side = (t) => (t = t.trim(), /\s/.test(t) ? `(${t})` : t);
        out += `${side(of(c.children[0]))} / ${side(of(c.children[1]))}`;
      } else if (c.tagName === "SUB") out += " " + of(c);
      else out += of(c);
      if (c.matches(".chip")) out += "\n";  // (facts, one a line)
    }
    return out;
  };
  return of(node).replace(/\u200b/g, "").split("\n").map((l) => l.replace(/\s+/g, " ").trim()).filter(Boolean).join("\n").replace(/−/g, "-").replace(/ · /g, " * ")
    // (× is the board's *; Lean's own × — a product of types, ℝ × ℝ, or a
    // dependent pair, (x : A) × B x — stays)
    .replace(/(\S+) × (?=(\S+))/g, (all, a, b, at, t) => (NUMBER_SETS.includes(a.at(-1)) || NUMBER_SETS.includes(b[0])
      || binderBefore(t, at + a.length) ? all : `${a} * `));
}
// What range r selects of el — a statement drawn from Lean's text lean —
// as Lean's own text: all of it, or the characters drawn inside r (lined
// up with the page). Null if they don't line up.
function leanSlice(el, lean, r) {
  if (r.comparePoint(el, 0) === 0 && r.comparePoint(el, el.childNodes.length) === 0) return lean;
  const at = lineUp(el, lean);
  if (!at) return null;
  let lo = -1, hi = -1;
  at.forEach(([n, k, , len], i) => {
    if (r.comparePoint(n, k) === 0 && r.comparePoint(n, k + len) === 0) { if (lo < 0) lo = i; hi = i; }
  });
  return lo < 0 ? "" : [...lean].slice(lo, hi + 1).join("").trim();
}
// A selection of the page as Lean: each statement that knows its Lean text
// (data-lean, set where it's drawn) gives the part of it selected; anything
// else is read back from the drawing (leanText).
function leanCopy(r) {
  const anc = r.commonAncestorContainer;
  const inside = (anc.nodeType === 1 ? anc : anc.parentElement).closest("[data-lean]");
  if (inside) return leanSlice(inside, inside.dataset.lean, r) ?? (() => { const b = document.createElement("div"); b.append(r.cloneContents()); return leanText(b); })();
  const box = document.createElement("div");
  box.append(r.cloneContents());
  const live = [...(anc.nodeType === 1 ? anc : anc.parentElement).querySelectorAll("[data-lean]")].filter((el) => r.intersectsNode(el));
  const copies = box.querySelectorAll("[data-lean]");
  if (live.length === copies.length) {
    copies.forEach((c, i) => {
      const t = leanSlice(live[i], live[i].dataset.lean, r);
      if (t != null) c.replaceChildren(document.createTextNode(t));
    });
  }
  return leanText(box);
}
// A vector's coordinate, p 0 (Lean: a vector is a function from its index),
// as p₀: the space hidden, the index set small below. Not bold — a
// coordinate is a number, as in print.
function components(box) {
  const doc = box.ownerDocument;
  for (const v of box.querySelectorAll(".var.vec")) {
    const n = v.nextSibling;
    if (n?.nodeType !== 3) continue;
    let digit = null;
    const m = n.data.match(/^ (\d)(?![\w.'₀-₉])/u);
    if (m) {  // " 0 …": split off the space and the index
      const rest = n.splitText(2);
      digit = doc.createElement("span");
      digit.append(doc.createTextNode(m[1]));
      rest.before(digit);
    } else if (n.data === " " && /^\d$/.test(n.nextSibling?.textContent ?? "")
      && !/^[\w.'₀-₉]/u.test(n.nextSibling.nextSibling?.textContent ?? "")) digit = n.nextSibling;  // (an index with its own tip: 0 : Fin 3)
    if (!digit) continue;
    n.data = n.data.slice(0, 1);
    const gap = doc.createElement("span");
    gap.className = "pw-hide";
    n.before(gap);
    gap.append(n);
    digit.classList.add("comp");
    v.classList.add("of");
    // (one thing to hover, explained once: not q : Vec and 0 : Fin 3 apart)
    const whole = doc.createElement("span");
    whole.className = "compof sym";
    v.before(whole);
    whole.append(v, gap, digit);
    for (const el of [v, digit]) { delete el.dataset.tip; el.classList.remove("sym"); }
    const name = v.textContent, i = digit.textContent, axis = "xyz"[i];
    whole.dataset.tip = `⟦${name}${"₀₁₂₃₄₅₆₇₈₉"[i]}⟧ is coordinate ${i} of ⟦${name}⟧${axis ? ` (its ${axis})` : ""} — in Lean, ⟦${name} ${i}⟧`;
  }
}
// A drawn symbol says what it means on hover, as the others do: lim, ∂ₓ,
// d/dt, ↦, ∇·, ·, ‖v‖, dx … (TIPS, cards.js: not in the display check).
function tipGlyph(el, g, gcls) {
  if (typeof TIPS === "undefined") return;
  const key = gcls.includes("evbar") ? "|at" : gcls.includes("limg") ? "lim" : gcls.includes("deriv-op") ? (g === "D" ? "D" : "d/dt")
    : gcls.includes("dx") ? "dx" : gcls.includes("opbr") ? "[ ]" : gcls.includes("vbar") ? "‖" : g === " × " ? "cross" : g.trim().replace(/^\(|\[$/g, "");
  if (!TIPS[key]) return;
  el.dataset.tip = TIPS[key];
  if (key === "[ ]") el.dataset.sym = key;
  if (key === "|at") el.dataset.sym = "|";  // (its name in the tip's heading: both brackets)
  el.classList.add("sym");
}
// A range about to be moved, widened to whole elements it covers all the
// text of — so moving the x of 0..x takes its variable span (italic, colour,
// tip) with it, not just the letter.
function widen(r, box) {
  const len = (n) => (n.nodeType === 3 ? n.data.length : n.childNodes.length);
  while (r.startOffset === 0 && r.startContainer !== box) r.setStartBefore(r.startContainer);
  while (r.endOffset === len(r.endContainer) && r.endContainer !== box) r.setEndAfter(r.endContainer);
  return r;
}
// A derivative's point, under its bar: (s,t)=(x,y) set small as one, from
// the drawn (s,t)= to the drawn ) after Lean's x y. And the lambda's own
// s and t, inside e, marked as its (data-b): bound, so hovering them lights
// the ∂/∂s and the (s,t) — not a free s elsewhere, nor another lambda's.
function bigEvals(box, evals) {
  const doc = box.ownerDocument;
  const chars = [];
  const w = doc.createTreeWalker(box, NodeFilter.SHOW_TEXT);
  for (let n; (n = w.nextNode());) for (let k = 0; k < n.data.length; k++) chars.push([n, k]);
  // (one taken at its own names first: its x is the proof's x, so not
  // muted as bound — nor claimed by a lambda round it)
  const lit = new Set();
  for (const { lam: [a0, a1], vars, free } of evals) if (free) {
    for (let k = a0; k < a1 && k < chars.length; k++) {
      const v = chars[k][0].parentElement?.closest(".var[data-v]");
      if (v && vars.includes(v.dataset.v)) { v.classList.remove("bound"); lit.add(v); }
    }
  }
  for (const { id, lam: [a0, a1], vars, free } of evals) {
    if (free) continue;
    // (the innermost lambda binding a name decides: not one inside e's own)
    for (let k = a0; k < a1 && k < chars.length; k++) {
      const v = chars[k][0].parentElement?.closest(".var[data-v]");
      if (v && !v.dataset.b && !lit.has(v) && vars.includes(v.dataset.v)) v.dataset.b = id;
    }
  }
  for (const { id, free } of [...evals].reverse()) {
    if (free) continue;
    const open = box.querySelector(`.evat[data-b="${id}"]`), close = [...box.querySelectorAll(".evend")].find((e) => e.dataset.b === id);
    if (!open || !close) continue;
    const r = doc.createRange();
    r.setStartBefore(open); r.setEndAfter(close);
    const anc = r.commonAncestorContainer;
    const lift = (x) => { while (x.parentNode !== anc) x = x.parentNode; return x; };
    r.setStartBefore(lift(open)); r.setEndAfter(lift(close));
    const sub = doc.createElement("span");
    sub.className = "evsub";
    sub.append(r.extractContents());
    r.insertNode(sub);
  }
}
// Each ∑ with what it ranges over set small underneath it, as lim has its
// n → ∞, and its top bound (if any) above; the comma after is hidden. This
// moves nodes but not the order of the text — the top bound comes after
// the bottom one in Lean's text, and CSS puts it above — so Lean's
// characters still line up. Last first: the text's order never changes,
// so the places found before stay right.
function bigSums(box, sums) {
  const doc = box.ownerDocument;
  for (const { s: s0, j, sup } of [...sums].reverse()) {
    const chars = [];
    const w = doc.createTreeWalker(box, NodeFilter.SHOW_TEXT);
    for (let n; (n = w.nextNode());) for (let k = 0; k < n.data.length; k++) chars.push([n, k]);
    // the comma: hidden
    const comma = doc.createElement("span");
    comma.className = "pw-hide";
    let r = doc.createRange();
    r.setStart(chars[j][0], chars[j][1]); r.setEnd(chars[j][0], chars[j][1] + 1);
    r.surroundContents(comma);
    // the top bound, out from its start to the comma
    let over = null;
    if (sup !== null) {
      r = doc.createRange();
      r.setStart(chars[sup][0], chars[sup][1]);
      // (a glyph drawn in place of its first character goes with it: 4 for range 5)
      const hid = chars[sup][1] === 0 && chars[sup][0].parentElement;
      if (hid?.classList.contains("pw-hide") && hid.previousSibling?.classList?.contains("glyph")) r.setStartBefore(hid.previousSibling);
      else widen(r, box);
      r.setEndBefore(comma);
      over = doc.createElement("span");
      over.className = "sum-sup";
      over.append(r.extractContents());
      comma.before(over);
    }
    // the rest, from after the ∑: underneath
    r = doc.createRange();
    r.setStart(chars[s0][0], chars[s0][1] + 1);
    r.setEndBefore(over ?? comma);
    const sub = doc.createElement("span");
    sub.className = "sum-sub";
    sub.append(r.extractContents());
    // the ∑ itself
    const sym = doc.createElement("span");
    sym.className = "sum-sym";
    r = doc.createRange();
    r.setStart(chars[s0][0], chars[s0][1]); r.setEnd(chars[s0][0], chars[s0][1] + 1);
    r.surroundContents(sym);
    const big = doc.createElement("span");
    big.className = "bigsum";
    sym.before(big);
    big.append(sym, sub);
    if (over) big.append(over);
  }
}

// Each ∫ with its bounds beside it, b above a (b comes after a in Lean's
// text; CSS puts it on top). Moves nodes, never the text's order; last
// first, so the places found before stay right.
function bigInts(box, ints) {
  const doc = box.ownerDocument;
  for (const { s: s0, lo, hi } of [...ints].reverse()) {
    const chars = [];
    const w = doc.createTreeWalker(box, NodeFilter.SHOW_TEXT);
    for (let n; (n = w.nextNode());) for (let k = 0; k < n.data.length; k++) chars.push([n, k]);
    const range = (a, b) => { const r = doc.createRange(); r.setStart(chars[a][0], chars[a][1]); r.setEnd(chars[b - 1][0], chars[b - 1][1] + 1); return r; };
    // b, then a (with the hidden ..): out into their places
    const sup = doc.createElement("span");
    sup.className = "int-sup";
    let r = widen(range(hi[0], hi[1]), box);
    sup.append(r.extractContents());
    const sub = doc.createElement("span");
    sub.className = "int-sub";
    r = widen(range(lo[0], lo[1] + 2), box);
    sub.append(r.extractContents());
    const lims = doc.createElement("span");
    lims.className = "int-lims";
    lims.append(sub, sup);
    r.insertNode(lims);
    // the ∫, and what's hidden between it and the bounds, with them
    const sym = doc.createElement("span");
    sym.className = "int-sym";
    r = range(s0, s0 + 1);
    r.surroundContents(sym);
    const big = doc.createElement("span");
    big.className = "bigint";
    sym.before(big);
    r = doc.createRange();
    r.setStartBefore(sym); r.setEndAfter(lims);
    big.append(r.extractContents());
  }
}

// A long statement may wrap — after its main connective (the ↔ of P ↔ Q ∨ R,
// outside any brackets), each side kept whole as long as it fits.
const CONNECTIVES = [["↔"], ["→"], ["∨", "or"], ["∧", "and"]];
function breakable(html, deep = 0) {
  // (text only: a tag's attributes — a tooltip's example — don't count)
  const tokens = html.split(/(<[^>]*>)/);
  if (deep > 8) return html;
  for (const ops of CONNECTIVES) {
    const word = new RegExp(`( (?:${ops.join("|")}) )`);
    const sides = [];
    let depth = 0, cur = "", after = false;  // after: break once this span closes
    tokens.forEach((tok, k) => {
      if (k % 2) {
        cur += tok;
        if (after && tok === "</span>") { sides.push(cur); cur = ""; after = false; }
        return;
      }
      if (depth === 0 && /^<span class="sym[ "]/.test(tokens[k - 1] ?? "") && ops.includes(tok.trim())) {
        cur += tok; after = true; return;
      }
      tok.split(word).forEach((part, m) => {
        cur += part;
        if (m % 2) { if (depth === 0) { sides.push(cur); cur = ""; } }
        else depth += (part.match(/[([{⟨]/g) || []).length - (part.match(/[)\]}⟩]/g) || []).length;
      });
    });
    if (cur.replace(/<[^>]*>/g, "").trim()) sides.push(cur);
    else if (sides.length) sides[sides.length - 1] += cur;
    // (and each side the same way, should it still be too wide)
    // (no progress — a side that's the whole again — and it stops)
    if (sides.length > 1 && !sides.includes(html)) return sides.map((p) => `<span class="seg">${breakable(p, deep + 1)}</span>`).join(" ");
  }
  return html;
}

// The goal, ready to be set on several lines: split at its loosest
// connective (↔, then →, ∨, ∧ — outside brackets), each side
// a span.gs, the connective leading the side after it in a span.gop (data-r:
// how loose); each side split the same way. fitGoal opens as many as it needs.
function goalTree(html, deep = 0, lift = 0) {
  if (deep > 8) return html;
  const tokens = html.split(/(<[^>]*>)/);
  const said = (s) => s.replace(/<[^>]*>/g, "").trim();
  const SYM = /^<span class="sym[ "]/;
  for (const [rank, ops] of CONNECTIVES.entries()) {
    const word = new RegExp(`( (?:${ops.join("|")}) )`);
    const sides = [];
    // (symAt: where the last symbol's span began; close: the gop ends once
    // its symbol's span does, and pend: after the space that follows it)
    let depth = -lift, cur = "", symAt = -1, close = false, pend = false;
    tokens.forEach((tok, k) => {
      if (k % 2) {
        if (SYM.test(tok)) symAt = cur.length;
        cur += tok;
        if (close && tok === "</span>") { close = false; pend = true; }
        return;
      }
      if (pend) { const sp = tok.match(/^\s*/)[0]; cur += `${sp}</span>`; tok = tok.slice(sp.length); pend = false; }
      // (a side's own leading connective, with nothing before it, isn't a break)
      if (depth === 0 && SYM.test(tokens[k - 1] ?? "") && ops.includes(tok.trim()) && said(cur.slice(0, symAt))) {
        sides.push(cur.slice(0, symAt));
        cur = `<span class="gop" data-r="${rank}">${cur.slice(symAt)}${tok}`;
        close = true;
        return;
      }
      tok.split(word).forEach((part, m) => {
        if (m % 2 && depth === 0 && said(cur)) { sides.push(cur); cur = `<span class="gop" data-r="${rank}">${part.trimStart()}</span>`; return; }
        cur += part;
        if (!(m % 2)) depth += (part.match(/[([{⟨]/g) || []).length - (part.match(/[)\]}⟩]/g) || []).length;
      });
    });
    if (pend) cur += "</span>";
    if (said(cur)) sides.push(cur);
    else if (sides.length) sides[sides.length - 1] += cur;
    if (sides.length > 1) return sides.map((p) => `<span class="gs">${goalTree(p, deep + 1)}</span>`).join("");
  }
  // A side that is one bracketed whole — (A ∧ B), after its own leading
  // connective if it has one — may break inside its brackets: split as if
  // they weren't there, "(" staying with the first part, ")" with the last.
  if (!lift) {
    const t = said(html).replace(/^(?:↔|→|∨|∧|or|and)\s*/, "");
    let d = 0, whole = t.startsWith("(") && t.endsWith(")");
    for (let k = 0; whole && k < t.length; k++) {
      d += "([{⟨".includes(t[k]) ? 1 : ")]}⟩".includes(t[k]) ? -1 : 0;
      if (d === 0 && k < t.length - 1) whole = false;
    }
    const inner = whole ? goalTree(html, deep + 1, 1) : "";
    if (inner.startsWith('<span class="gs">')) return inner;
  }
  return html;
}


// Brackets round something tall (a fraction, a raised power) drawn tall to
// match, as LaTeX's \left( … \right) are: stretched to the height of what's
// between them and centred on it. Measured once the maths is laid out, so
// called after it's drawn (and again whenever it's redrawn or resized). The
// bracket stays the character it was, only wrapped (span.tall-br), so Lean's
// text still lines up; stretched by a transform, so nothing moves.
const TALL_OPEN = "([{", TALL_CLOSE = ")]}";
function tallBrackets(root) {
  tallEvals(root);
  // (and the faint [ ] round a derivative's body, drawn: [el, -1])
  const walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT | NodeFilter.SHOW_ELEMENT);
  const stack = [], pairs = [];
  for (let n; (n = walker.nextNode());) {
    if (n.nodeType === 1) {
      if (n.matches(".glyph.evbr") && !n.closest(".pw-hide")) {
        if (n.dataset.g === "[") stack.push([n, -1]); else if (stack.length) pairs.push([stack.pop(), [n, -1]]);
      }
      continue;
    }
    if (n.parentElement.closest(".pw-hide")) continue;
    for (let k = 0; k < n.data.length; k++) {
      const c = n.data[k];
      if (TALL_OPEN.includes(c)) stack.push([n, k]);
      else if (TALL_CLOSE.includes(c) && stack.length) pairs.push([stack.pop(), [n, k]]);
    }
  }
  const range = (a, ak, b, bk) => {
    const r = document.createRange();
    if (ak < 0) r.setStartAfter(a); else r.setStart(a, ak);
    if (bk < 0) r.setEndBefore(b); else r.setEnd(b, bk);
    return r;
  };
  const rect = (n, k) => (k < 0 ? n.getBoundingClientRect() : range(n, k, n, k + 1).getBoundingClientRect());
  const stretch = [];  // [node, offset, scale, shift in em]
  for (const [[on, ok], [cn, ck]] of pairs) {
    const ob = rect(on, ok), cb = rect(cn, ck);
    if (!ob.height || !cb.height) continue;
    const boxes = [...range(on, ok < 0 ? -1 : ok + 1, cn, ck).getClientRects()].filter((b) => b.width);
    // What's beside each bracket on its own line (a box is on the line its
    // middle is in): a pair split over two lines is sized, as LaTeX's
    // \bigl( … \bigr) are, both alike, for the taller side; each centred
    // on its own.
    const beside = (br) => {
      const on = boxes.filter((b) => (b.top + b.bottom) / 2 >= br.top && (b.top + b.bottom) / 2 <= br.bottom);
      return on.length ? { top: Math.min(br.top, ...on.map((b) => b.top)), bottom: Math.max(br.bottom, ...on.map((b) => b.bottom)) } : br;
    };
    // (a derivative's faint [ ] take in all they hold — an inner one's point,
    // set low, too — with a little room above and below)
    const all = (br) => {
      const pad = .12 * (parseFloat(getComputedStyle(on).fontSize) || 16);
      return boxes.length ? { top: Math.min(br.top, ...boxes.map((b) => b.top)) - pad, bottom: Math.max(br.bottom, ...boxes.map((b) => b.bottom)) + pad } : br;
    };
    const o = ok < 0 ? all(ob) : beside(ob), c = ok < 0 ? all(cb) : beside(cb);
    const scale = Math.min(2.5, Math.max(o.bottom - o.top, c.bottom - c.top) / ob.height);
    if (scale <= 1.08) { stretch.push([on, ok, 1, 0], [cn, ck, 1, 0]); continue; }
    const em = parseFloat(getComputedStyle(ok < 0 ? on : on.parentElement).fontSize) || 16;
    const shift = (l, br) => ((l.top + l.bottom) / 2 - (br.top + br.bottom) / 2) / em;
    stretch.push([on, ok, scale, shift(o, ob)], [cn, ck, scale, shift(c, cb)]);
  }
  // (a text node's brackets wrapped last to first, so the offsets still to
  // come stay good)
  const byNode = new Map();
  for (const t of stretch) {
    if (t[1] < 0) { t[0].style.transform = t[2] === 1 ? "" : `translateY(${t[3].toFixed(3)}em) scaleY(${t[2].toFixed(3)})`; continue; }
    byNode.set(t[0], [...(byNode.get(t[0]) ?? []), t]);
  }
  for (const [n, k, s, d] of [...byNode.values()].flatMap((ts) => ts.sort((p, q) => q[1] - p[1]))) {
    let el = n.parentElement.classList.contains("tall-br") && n.data.length === 1 ? n.parentElement : null;
    if (!el && s === 1) continue;
    if (!el) {
      const mid = n.splitText(k);
      mid.splitText(1);
      el = document.createElement("span");
      el.className = "tall-br";
      mid.replaceWith(el);
      el.append(mid);
    }
    el.style.transform = s === 1 ? "" : `translateY(${d.toFixed(3)}em) scaleY(${s.toFixed(3)})`;
  }
  tallEvals(root);  // (again: the brackets just stretched may stand taller)
}
// A derivative's bar sized to what it's beside: from the top of ∂/∂s (or of
// a taller body) down to the middle of the point below it — and that point
// set just under the body, so a derivative inside another's sits higher
// than the outer one's, whose bar is the taller: the order they're taken in.
// Inner ones first (each comes before the bar of the one it's inside).
function tallEvals(root) {
  for (const bar of root.querySelectorAll(".glyph.evbar[data-b]")) {
    const id = bar.dataset.b;
    const leib = root.querySelector(`.leib[data-b="${id}"]`), sub = root.querySelector(`.evat[data-b="${id}"]`)?.closest(".evsub");
    if (!leib || !sub || !bar.offsetParent) continue;
    const em = parseFloat(getComputedStyle(bar).fontSize) || 16;
    const r = document.createRange();
    r.setStartBefore(leib); r.setEndBefore(bar);
    const extent = () => {
      const boxes = [...r.getClientRects()].filter((b) => b.width && b.height);
      // (an inner derivative's point counts lower than it is: room below it)
      const inner = [...root.querySelectorAll(".evsub")].filter((e) => r.intersectsNode(e)).map((e) => e.getBoundingClientRect().bottom + .3 * em);
      return { top: Math.min(...boxes.map((b) => b.top)), bottom: Math.max(...boxes.map((b) => b.bottom), ...inner) };
    };
    // (one line only: a derivative broken over two is left as CSS has it)
    const lb = leib.getBoundingClientRect(), bb = bar.getBoundingClientRect();
    if (lb.bottom < bb.top || bb.bottom < lb.top) continue;
    sub.style.verticalAlign = "0px";
    let { bottom } = extent(), sb = sub.getBoundingClientRect();
    sub.style.verticalAlign = `${((sb.top + sb.bottom) / 2 - (bottom - .42 * em)).toFixed(2)}px`;
    // (each measured with the bar as it'll be measured against: a change
    // to the bar's size or place can move the whole line)
    const midOf = () => { const b = sub.getBoundingClientRect(); return (b.top + b.bottom) / 2; };
    bar.style.verticalAlign = "0px";
    bar.style.height = `${(midOf() - extent().top - .06 * em).toFixed(2)}px`;
    bar.style.verticalAlign = `${(bar.getBoundingClientRect().bottom - midOf()).toFixed(2)}px`;
  }
}
