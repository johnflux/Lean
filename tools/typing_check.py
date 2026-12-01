#!/usr/bin/env python3
"""For moves tools/typing_report.py says need typing: does one of the card's
offered moves get to the same board anyway (Lean decides; names aside)?
Usage: python3 tools/typing_check.py report.json [--sample N] [--cards a,b]"""
import argparse
import collections
import json
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import server  # noqa: E402
from levels import LEVELS  # noqa: E402
from build_routes import solution_moves  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("report")
ap.add_argument("--sample", type=int, default=150)
ap.add_argument("--cards", default="")
ap.add_argument("--out")
a = ap.parse_args()
CREATIVE = {"have", "use", "let", "change", "choose", "show", "suffices", "set", "by_cases", "refine", "calc"}
typed = [t for t in json.load(open(a.report)) if t["card"] not in CREATIVE
         and (not a.cards or t["card"] in a.cards.split(","))]
random.seed(0)
sample = random.sample(typed, min(a.sample, len(typed)))


def board(r):
    # what's on the board, names aside: each goal's target and fact statements
    return sorted((g["target"], tuple(sorted(h["type"] for h in g["hyps"]))) for g in r["goals"]) if r["ok"] else None


res = collections.Counter()
per = collections.defaultdict(collections.Counter)
rows = []
for t in sample:
    level = LEVELS[t["level"]]
    moves = solution_moves(level)
    # the solution up to this move (as tactics)
    want = f"{t['card']} {t['args']}".strip()
    k = next((i for i, m in enumerate(moves) if f"{m['card']} {m.get('args', '')}".strip() == want), None)
    if k is None:
        continue
    try:
        prefix = [server.move_to_tactic(level, m) for m in moves[:k]]
        goal = board(server._check(level, prefix + [server.move_to_tactic(level, moves[k])]))
    except server.BadMove:
        continue
    hit = None
    for o in t["offered"]:
        r = server._check(level, prefix + [o])
        if r.get("ok") and board(r) == goal:
            hit = o
            break
    kind = "same board by clicking" if hit else ("nothing offered" if not t["offered"] else "offered, but not this")
    res[kind] += 1
    per[t["card"]][kind] += 1
    rows.append({**t, "result": kind, "hit": hit})
print(dict(res))
for c, v in sorted(per.items(), key=lambda x: -sum(x[1].values())):
    print(f"  {c:12} {dict(v)}")
if a.out:
    json.dump(rows, open(a.out, "w"), ensure_ascii=False, indent=1)
