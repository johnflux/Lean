#!/usr/bin/env python3
"""Real goals for the comparison page (static/mathml-compare.html): for each
kind of notation the board draws specially (Σ, ∫, d/dx, ∂, lim, fractions,
√, |x|, ∇, ↦), the shortest few stored goals using it, with Lean's table and
the level's definitions, written to static/compare-samples.json.

usage: python3 tools/compare_samples.py [--per N]"""
import argparse
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, ROOT)
from check_display import goals  # noqa: E402
from levels import LEVELS  # noqa: E402

KINDS = [
    ("sum", r"∑"),
    ("integral", r"∫"),
    ("derivative", r"\bderiv\b"),
    ("partial", r"partial[XYZ]|∂"),
    ("limit", r"SeqLim|TendsTo|Tendsto"),
    ("fraction", r"\S / \S"),
    ("root", r"√|Real\.sqrt"),
    ("absolute", r"\|[^|]+\|"),
    ("nabla", r"divergence|curl|gradient|∇"),
    ("lambda", r"fun \w+ =>"),
    ("power", r" \^ "),
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--per", type=int, default=3)
    args = ap.parse_args()
    items = [g for g in goals() if g["table"]]
    out, used = [], set()
    for kind, pat in KINDS:
        hits = sorted((g for g in items if re.search(pat, g["target"]) and g["target"] not in used),
                      key=lambda g: len(g["target"]))
        # (short, but not trivial: 12 characters at least)
        seen, pick = set(), []
        for g in hits:
            if len(g["target"]) >= 12 and g["lid"] not in seen:
                seen.add(g["lid"])
                pick.append(g)
        for g in pick[:args.per]:
            used.add(g["target"])
            defs = [{k: d.get(k) for k in ("name", "display", "doc", "signature", "unfolds")}
                    for d in LEVELS[g["lid"]].get("definitions") or [] if (d.get("doc") or "").strip()]
            out.append({"kind": kind, "lid": g["lid"], "imported": g["imported"], "target": g["target"],
                        "hyps": g["hyps"], "table": g["table"], "defs": defs})
    path = os.path.join(ROOT, "static", "compare-samples.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
        f.write("\n")
    for s in out:
        print(f"{s['kind']:<11} {s['lid']:<45} {s['target'][:90]}")


if __name__ == "__main__":
    main()
