// Leaving a page fades it out, briefly, rather than cutting to white: the
// next page then rises in as it opens. Links to our own pages, and the
// game's own moves between pages, go through leaveTo.
function leaveTo(url) {
  if (matchMedia("(prefers-reduced-motion: reduce)").matches) return void (location.href = url);
  document.documentElement.classList.add("leaving");
  setTimeout(() => { location.href = url; }, 220);
}
document.addEventListener("click", (e) => {
  const a = e.target.closest?.("a[href]");
  if (!a || e.defaultPrevented || e.button !== 0 || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey || a.target) return;
  const url = new URL(a.href, location.href);
  // (another page of ours — the map to a level, a level to the map — not a
  // move within this one: the home page goes to a game's map on its own)
  if (url.origin !== location.origin || url.pathname === location.pathname) return;
  e.preventDefault();
  leaveTo(url.href);
});
// (back to a page kept by the browser: show it again)
addEventListener("pageshow", () => document.documentElement.classList.remove("leaving"));
