// Game text (lean4game introductions, conclusions, docs) is Markdown with
// LaTeX in $…$ / $$…$$. Maths is cut out first so Markdown can't mangle it,
// then put back typeset by KaTeX. Without the libraries (offline), it falls
// back to plain paragraphs with the TeX left as written.
// Pictures in a game's text are given relative to the game's folder
// (images/…): the page sets where that folder is served from.
let PROSE_BASE = "";

function proseHTML(md) {
  const escP = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
  const maths = [];
  const keep = (tex, display) => {
    maths.push({ tex, display });
    return `@@MATH${maths.length - 1}@@`;
  };
  const text = String(md ?? "")
    .replace(/\$\$([\s\S]+?)\$\$/g, (_, t) => keep(t, true))
    // (inline maths may run over lines, though not over a blank one: a new paragraph)
    .replace(/\$((?:[^$\n]|\n(?![ \t]*\n))+?)\$/g, (_, t) => keep(t, false));
  let html = window.marked
    ? marked.parse(text)
    : text.trim().split(/\n\s*\n/).map((p) => `<p>${escP(p)}</p>`).join("");
  html = html.replace(/@@MATH(\d+)@@/g, (_, i) => {
    const { tex, display } = maths[+i];
    if (window.katex) {
      try { return katex.renderToString(tex, { displayMode: display, throwOnError: false }); } catch { /* fall through */ }
    }
    return escP(display ? `$$${tex}$$` : `$${tex}$`);
  });
  if (PROSE_BASE) {
    html = html.replace(/(<img[^>]*?\ssrc=")(?![a-z]+:|\/)([^"]+)"/gi, (_, pre, src) => `${pre}${PROSE_BASE}/${src.replace(/^\.\//, "")}"`);
  }
  return html;
}

// The libraries, from a CDN; pages call proseHTML only after this resolves
// (or fails, in which case the plain fallback is used). KaTeX's stylesheet
// goes in first, so maths never shows unstyled; it brings the fonts the
// board's maths is drawn in too (--math in style.css).
document.head.appendChild(Object.assign(document.createElement("link"), {
  rel: "stylesheet", href: "https://cdnjs.cloudflare.com/ajax/libs/KaTeX/0.16.9/katex.min.css",
}));
const PROSE_READY = Promise.all([
  "https://cdnjs.cloudflare.com/ajax/libs/marked/12.0.2/marked.min.js",
  "https://cdnjs.cloudflare.com/ajax/libs/KaTeX/0.16.9/katex.min.js",
].map((src) => new Promise((ok) => {
  const s = Object.assign(document.createElement("script"), { src, onload: ok, onerror: ok });
  document.head.appendChild(s);
})));
