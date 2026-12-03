#!/usr/bin/env python3
"""Check the board's maths display over every stored goal.

Every goal (and assumption) in routes/*.json is drawn as the board draws it —
static/cards.js (mathHTML) and static/display.js (superscripts, ↦, vectors,
lim, Σ, ∫) — in headless Chrome, and checked:

  - nothing throws;
  - Lean's characters can still be lined up with the page (display.js keeps
    every one of them, in order, hidden or restyled): that's what hover and a
    card's highlights rely on. Against Lean's table of pieces where the goal
    has one, else against Lean's text;
  - copying it (display.js, leanText) gives Lean's text back;
  - how often each display layer fires.

Failures are grouped by what didn't line up (Lean's character / the page's),
with examples, so the biggest causes are plain.

usage: python3 tools/check_display.py [--game G] [--max N] [--show K] [--json out.json]
Exit code 1 if anything throws or fails to line up (so it can be a test).
"""
import argparse
import collections
import glob
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import server  # noqa: E402
from levels import LEVELS  # noqa: E402

CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"

# Runs in the page: draws each item as the board does, and checks it.
CHECK_JS = r"""
const out = [];
for (const g of DATA) {
  defDocs.clear();
  for (const n of DEFS[g.lid] ?? []) defDocs.set(n, { name: n, doc: "" });
  const disp = (t) => boardText(t, g.imported);
  const hyps = g.hyps.map((h) => ({ ...h, type: disp(h.type) }));
  const seqs = hyps.filter((h) => h.type === "ℕ → ℝ").flatMap((h) => h.names);
  // (as the board's render sets it: the objects' names, styled as variables)
  objectNames = new Set(hyps.filter((h) => isThing(h) || !isStatement(h, { hyps })).flatMap((h) => h.names));
  vecTypes = new Set(hyps.flatMap((h) => h.type.match(/^(?:VectorSpace|Module) \S+ (\S+)$/)?.[1] ?? []));
  vecNames = new Set(hyps.filter((h) => isVecType(h.type)).flatMap((h) => h.names));
  const items = [{ part: "goal", lean: g.target, table: g.table?.target }];
  for (const h of g.hyps) {
    const hh = { ...h, type: disp(h.type) };
    if (isThing(hh) || !isStatement(hh, { hyps })) continue;
    items.push({ part: "fact", lean: h.type, table: g.table?.hyps?.[h.names[0]] });
  }
  const res = [];
  for (const it of items) {
    const r = { part: it.part, table: !!it.table };
    try {
      const shown = disp(it.lean);
      let html = mathHTML(shown, seqs);
      // (a fact may wrap after its main connective, as the board draws it)
      if (it.part === "fact") html = breakable(html);
      else html = `<span class="gs groot">${goalTree(html)}</span>`;
      html = prettyGlyphs(prettyPowers(html, it.table), it.table);
      const box = document.createElement("div");
      box.innerHTML = html;
      document.body.appendChild(box);
      const lean = it.table?.text ?? it.lean;
      const why = {};
      const at = lineUp(box, lean, why);
      r.ok = !!at && !why.left;
      if (!at) {
        const cps = [...lean];
        r.want = why.want; r.got = why.got;
        r.ctx = cps.slice(Math.max(0, why.at - 12), why.at).join("") + "⟪" + (cps[why.at] ?? "") + "⟫" + cps.slice(why.at + 1, why.at + 12).join("");
      } else if (why.left) { r.want = "(end)"; r.got = why.left.slice(0, 8); r.ctx = lean.slice(-24); }
      // (copying it gives Lean's text back: the same, up to spaces and the
      // brackets our display may add or drop — ∀ x : ℝ, for ∀ (x : ℝ),)
      // With Lean's text (data-lean, as the board sets it), a selection
      // from the third character to the third from last gives those
      // characters; without, all of it read back from the drawing does.
      const bare = (t) => t.replace(/[\s()]/g, "");
      let copied, want = lean;
      if (it.table && at) {
        const cps = [...lean];
        if (cps.length > 6) {
          const rg = document.createRange(), a = at[2], z = at[cps.length - 3];
          rg.setStart(a[0], a[1]); rg.setEnd(z[0], z[1] + z[3]);
          box.dataset.lean = lean;
          copied = leanCopy(rg); want = cps.slice(2, -2).join("");
        } else copied = lean;
      } else {
        const rg = document.createRange();
        rg.selectNodeContents(box);
        copied = leanCopy(rg);
      }
      // (a piece of Lean's text, covering what's selected: a character
      // Lean has but the page doesn't draw — a fraction's /, a space — goes
      // with the one drawn next to it)
      r.copied = bare(lean).includes(bare(copied)) && bare(copied).includes(bare(want));
      if (!r.copied) r.copy = [want.slice(0, 160), copied.slice(0, 160)];
      // (a raised exponent with brackets that don't balance: one of its
      // base's raised with it — (s ^ 2) ^ 2 drawn s^{2)})
      const bal = (t) => [...t].reduce((d, c) => (d < 0 ? d : d + (c === "(" ? 1 : c === ")" ? -1 : 0)), 0) === 0;
      const odd = [...box.querySelectorAll(".pw-sup")].find((e) => !bal(e.textContent));
      if (odd) r.oddsup = lean.slice(0, 120);
      r.layers = {
        sup: box.querySelectorAll(".pw-sup").length, sum: box.querySelectorAll(".bigsum").length,
        int: box.querySelectorAll(".bigint").length, lim: box.querySelectorAll(".limg").length,
        glyph: box.querySelectorAll(".glyph").length, frac: box.querySelectorAll(".frac").length,
      };
      box.remove();
    } catch (e) {
      r.error = String(e && e.stack || e).slice(0, 300);
    }
    res.push(r);
  }
  out.push(res);
}
document.getElementById("out").textContent = JSON.stringify(out);
"""


def goals(only_game=None, limit=None):
    """Every distinct stored goal: (level id, imported?, target, hyps, table)."""
    seen, items = set(), []
    for f in sorted(glob.glob(os.path.join(ROOT, "routes", "*.json"))):
        lid = os.path.basename(f)[:-5]
        level = LEVELS.get(lid)
        if not level or (only_game and level.get("game", "leancards") != only_game):
            continue
        try:
            with open(f, encoding="utf-8") as fh:
                data = json.load(fh)
        except (OSError, ValueError):
            continue
        facts = data.get("facts", [])
        for g in data.get("goals", []):
            hyps = [{"type": facts[h][0], "names": facts[h][1:]} for h in g[2] if h < len(facts)]
            key = (g[1], tuple((h["type"], tuple(h["names"])) for h in hyps), len(g) > 3)
            if key in seen:
                continue
            seen.add(key)
            table = server.stored_table(data, g) if len(g) > 3 else None
            items.append({"lid": lid, "game": level.get("game", "leancards"), "imported": bool(level.get("imported")),
                          "target": g[1], "hyps": hyps, "table": table})
            if limit and len(items) >= limit:
                return items
    return items


def run_chrome(batch, tmp):
    with open(os.path.join(tmp, "data.js"), "w", encoding="utf-8") as f:
        f.write("const DATA = " + json.dumps(batch, ensure_ascii=False) + ";\n")
        # each level's definitions (by the names the maths shows), as the board has them
        defs = {lid: sorted({n for d in LEVELS[lid].get("definitions") or [] if (d.get("doc") or "").strip()
                             for n in (d["name"], d.get("display")) if n})
                for lid in {it["lid"] for it in batch}}
        f.write("const DEFS = " + json.dumps(defs, ensure_ascii=False) + ";\n")
    with open(os.path.join(tmp, "check.js"), "w", encoding="utf-8") as f:
        f.write(CHECK_JS)
    page = os.path.join(tmp, "check.html")
    static = "file://" + os.path.join(ROOT, "static")
    with open(page, "w", encoding="utf-8") as f:
        f.write(f"""<!doctype html><meta charset="utf-8"><body><pre id="out"></pre>
<script src="{static}/cards.js"></script><script src="{static}/display.js"></script>
<script src="data.js"></script><script src="check.js"></script></body>""")
    p = subprocess.run([CHROME, "--headless=new", "--disable-gpu", "--no-first-run", "--allow-file-access-from-files",
                        f"--user-data-dir={os.path.join(tmp, 'profile')}", "--dump-dom", "file://" + page],
                       capture_output=True, text=True, timeout=900)
    dom = p.stdout
    i, j = dom.find('<pre id="out">'), dom.find("</pre>")
    raw = dom[i + len('<pre id="out">'):j] if i >= 0 else ""
    import html as h
    if not raw:
        sys.exit(f"Chrome gave no results:\n{p.stderr[-2000:]}")
    return json.loads(h.unescape(raw))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--game")
    ap.add_argument("--max", type=int)
    ap.add_argument("--show", type=int, default=3, help="examples per cause")
    ap.add_argument("--json", help="write every failure here")
    args = ap.parse_args()
    items = goals(args.game, args.max)
    print(f"{len(items)} distinct goals from {len({i['lid'] for i in items})} levels")
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        for k in range(0, len(items), 4000):
            results += run_chrome(items[k:k + 4000], tmp)

    total = collections.Counter()
    causes, games, layers, errors = collections.defaultdict(list), collections.Counter(), collections.Counter(), []
    miscopied, oddsup = [], []
    for it, res in zip(items, results):
        for r in res:
            kind = f"{r['part']}{'' if r['table'] else ' (no table)'}"
            total[kind] += 1
            if r.get("error"):
                errors.append((it["lid"], r["error"]))
                continue
            if r.get("oddsup"):
                oddsup.append((it["lid"], r["oddsup"]))
            if not r["copied"]:
                miscopied.append((it["lid"], *r["copy"]))
            for name, n in r["layers"].items():
                if n:
                    layers[name] += 1
            if not r["ok"]:
                total[kind + " ✗"] += 1
                games[it["game"]] += 1
                causes[(r["want"], r["got"])].append((it["lid"], r["ctx"]))

    print("\nlined up with Lean's text:")
    for kind in sorted(k for k in total if not k.endswith("✗")):
        bad = total[kind + " ✗"]
        print(f"  {kind:22} {total[kind] - bad:6} / {total[kind]:6}  ({100 * (total[kind] - bad) / max(1, total[kind]):5.1f}%)")
    print(f"\ncopied back as Lean: {sum(total[k] for k in total if not k.endswith('✗')) - len(miscopied)} / "
          f"{sum(total[k] for k in total if not k.endswith('✗'))}")
    for lid, lean, copied in miscopied[:args.show * 5]:
        print(f"  {lid}:\n    Lean:   {lean}\n    copied: {copied}")
    print(f"\nexponents with unbalanced brackets: {len(oddsup)}")
    for lid, lean in oddsup[:args.show * 3]:
        print(f"  {lid}: {lean}")
    print("\nlayers drawn (items):", ", ".join(f"{k} {n}" for k, n in layers.most_common()))
    if errors:
        print(f"\n{len(errors)} errors, e.g.:")
        for lid, e in errors[:5]:
            print(f"  {lid}: {e}")
    if causes:
        print(f"\nfailures by cause (Lean's character / the page's), {sum(map(len, causes.values()))} in all; by game: "
              + ", ".join(f"{g} {n}" for g, n in games.most_common()))
        for (want, got), ex in sorted(causes.items(), key=lambda kv: -len(kv[1]))[:15]:
            print(f"  {len(ex):6}  {want!r} / {got!r}")
            for lid, ctx in ex[:args.show]:
                print(f"            {lid}: …{ctx}…")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump({f"{w}|{g}": ex for (w, g), ex in causes.items()}, f, ensure_ascii=False, indent=1)
    return 1 if errors or causes or miscopied or oddsup else 0


if __name__ == "__main__":
    sys.exit(main())
