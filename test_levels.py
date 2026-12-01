#!/usr/bin/env python3
"""Check every level against real Lean.

For each level: the intended solution proves it, rfl alone does not, and any
listed traps really are dead ends. Run: python3 test_levels.py
"""
import sys
from concurrent.futures import ThreadPoolExecutor

from levels import LEVELS
from server import check


def rw(h, rev=False):
    return {"card": "rw", "hyp": h, "reverse": rev}


RFL = {"card": "rfl"}

# level id -> (solution, [moves that must leave the level unprovable / fail])
CASES = {
    "tutorial-1": ([rw("h"), RFL], []),
    "tutorial-2": ([rw("h2"), RFL], [[rw("h1")], [rw("h3")]]),
    "tutorial-3": ([rw("h1"), rw("h2"), RFL], []),
    "tutorial-4": ([rw("h1", True), rw("h2"), RFL], [[rw("h1")], [rw("h2")]]),
    "tutorial-5": ([rw("h"), RFL], []),
    "tutorial-6": ([rw("h1"), rw("h2"), rw("h3"), RFL], []),
    # Wrong order: swap y first, then x → y + 3 = 3 + 3 with no swaps left.
    "tutorial-7": ([rw("h1"), rw("h2"), RFL], [[rw("h2"), rw("h1"), RFL]]),
    # Trap: h4 breaks up x + y.
    "tutorial-8": ([rw("h3"), rw("h2"), rw("h1", True), RFL],
                   [[rw("h3"), rw("h2"), rw("h4"), RFL]]),
}


def run(level_id):
    level = LEVELS[level_id]
    solution, traps = CASES[level_id]
    problems = []
    rws = sum(m["card"] == "rw" for m in solution)
    if rws > level["hand"].count("rw"):
        problems.append(f"solution needs {rws} rw cards, hand has {level['hand'].count('rw')}")
    r = check(level_id, solution)
    if not (r["ok"] and r["solved"]):
        problems.append(f"solution fails: {r.get('error') or r.get('goals')}")
    r = check(level_id, [RFL])
    if r["ok"]:
        problems.append("rfl alone solves it")
    for trap in traps:
        r = check(level_id, trap)
        if r["ok"] and r["solved"]:
            problems.append(f"trap {trap} solves it")
    return level_id, problems


if __name__ == "__main__":
    missing = set(LEVELS) - set(CASES)
    if missing:
        sys.exit(f"no test case for: {sorted(missing)}")
    failed = False
    with ThreadPoolExecutor() as pool:
        for level_id, problems in pool.map(run, LEVELS):
            print(("FAIL " if problems else "ok   ") + level_id, *problems, sep="\n     " if problems else "")
            failed |= bool(problems)
    sys.exit(1 if failed else 0)
