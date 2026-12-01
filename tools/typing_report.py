#!/usr/bin/env python3
"""Which moves of the imported games' own solutions can't be made by clicking?

Walks each level's solution move by move (the board at each step comes from
its known routes), asks the cards what they offer there (static/cards.js, as
the browser does), and lists every move that isn't among them — one you'd
have to type. Usage: python3 tools/typing_report.py [--json out] [level-id ...]
"""
import argparse
import collections
import json
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import server  # noqa: E402
from levels import LEVELS  # noqa: E402
from build_routes import offered, solution_moves  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("--json")
ap.add_argument("levels", nargs="*")
a = ap.parse_args()

typed, steps = [], 0
for lid in a.levels or [l for l, v in LEVELS.items() if v.get("imported")]:
    level = LEVELS[lid]
    try:
        data = json.load(open(os.path.join(server.ROUTES_DIR, f"{lid}.json"), encoding="utf-8"))
    except (OSError, ValueError):
        continue
    moves = solution_moves(level)
    # the board before each move, along the solution (as far as it's known)
    states, node = [], data.get("tree", {})
    for k, m in enumerate(moves):
        r = node.get("r")
        if not r:
            break
        goals = [{"case": data["goals"][g][0], "target": data["goals"][g][1],
                  "hyps": [{"type": data["facts"][h][0], "names": data["facts"][h][1:]} for h in data["goals"][g][2]]}
                 for g in r]
        states.append((moves[:k], goals))
        try:
            t = server.move_to_tactic(level, m)
        except server.BadMove:
            break
        node = node.get("n", {}).get(t)
        if node is None:
            break
    if not states:
        continue
    for (prefix, goals), ms in zip(states, offered(level, states)):
        m = moves[len(prefix)]
        steps += 1
        try:
            want = server.move_to_tactic(level, m)
        except server.BadMove:
            want = f"{m['card']} {m.get('args', '')}".strip()
        got = set()
        for o in ms:
            try:
                got.add(server.move_to_tactic(level, o))
            except server.BadMove:
                pass
        # (a theorem by its full name or its short one is the same move:
        # rw [MyNat.add_zero] is the solution's rw [add_zero])
        short = {th["name"]: th["name"].split(".")[-1] for th in level.get("theorems", []) + level.get("definitions", [])
                 if "." in th["name"]}
        # (and h.left is h.1)
        norm = lambda t: re.sub(r"[\w.']+", lambda m: short.get(m.group(0), m.group(0)), t).replace(".left", ".1").replace(".right", ".2")
        # (a chain, rw [h1, h2], is a click per rewrite: its first one will do)
        chain = re.match(r"^(rw|rewrite|rwa) \[([^\[\]]*?),[^\[\]]*\](.*)$", want)
        if chain:
            want = f"{chain[1]} [{chain[2].strip()}]{chain[3]}"
        if norm(want) not in {norm(g) for g in got}:
            g = goals[0]
            typed.append({"level": lid, "card": m["card"], "args": m.get("args", ""), "target": g["target"],
                          "offered": sorted(x for x in got if x.split(" ")[0] == m["card"]),
                          "hyps": [f"{','.join(h['names'])} : {h['type']}" for h in g["hyps"]]})

by_card = collections.Counter(t["card"] for t in typed)
print(f"{len(typed)} of {steps} moves need typing")
for card, n in by_card.most_common():
    print(f"{n:5}  {card}")
if a.json:
    json.dump(typed, open(a.json, "w"), ensure_ascii=False, indent=1)
