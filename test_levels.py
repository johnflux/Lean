#!/usr/bin/env python3
"""Check every level against real Lean.

For each level: its solution proves it, and it isn't already solved by rfl
alone (except the level that teaches rfl). Since each level's solution is
also the library proof of its theorem, this checks the whole library too.
Run: python3 test_levels.py [level-id ...]
"""
import json
import os
import sys
from concurrent.futures import ThreadPoolExecutor

from levels import LEVELS, lemma_info, script_info, TACTICS
import server
from server import BadMove, check

# Ask Lean itself, not the known routes (routes/): those are what's tested.
server.known_routes = lambda level: {}


def run(level_id):
    level = LEVELS[level_id]
    problems = []
    for c in level["cards"]:
        if c not in TACTICS and not lemma_info(c, level) and not script_info(c, level):
            problems.append(f"card {c} isn't available here (not a rule, or not proved yet)")
    for m in level["solution"]:
        if m["card"] not in level["cards"]:
            problems.append(f"solution plays {m['card']}, which isn't dealt")
    r = check(level_id, level["solution"])
    if not (r["ok"] and r["solved"]):
        problems.append(f"solution fails: {r.get('error') or r.get('goals')}")
    if len(level["solution"]) > 1:
        try:
            r = check(level_id, [{"card": "rfl"}])
            if r["ok"] and r["solved"]:
                problems.append("rfl alone solves it")
        except BadMove:
            pass  # rfl isn't dealt here
    return level_id, problems


if __name__ == "__main__":
    failed = False
    with ThreadPoolExecutor() as pool:
        for level_id, problems in pool.map(run, sys.argv[1:] or [k for k, v in LEVELS.items() if not v.get("imported")]):
            print(("FAIL " if problems else "ok   ") + level_id, *problems, sep="\n     " if problems else "")
            failed |= bool(problems)
    # The known routes must match the levels as they are now.
    stale = []
    for lid, level in LEVELS.items():
        try:
            with open(os.path.join(server.ROUTES_DIR, f"{lid}.json"), encoding="utf-8") as f:
                ok = json.load(f).get("version") == server.routes_version(level)
        except (OSError, ValueError):
            ok = False
        if not ok:
            stale.append(lid)
    if stale:
        print(f"FAIL known routes out of date for {len(stale)} level(s), e.g. {stale[0]}: "
              f"run python3 tools/build_routes.py {' '.join(stale[:5])}{' …' if len(stale) > 5 else ''}")
        failed = True
    sys.exit(1 if failed else 0)
