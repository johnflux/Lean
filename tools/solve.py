#!/usr/bin/env python3
"""How forgiving is a level? Plays every sequence of cards through Lean.

For each level it reports:
  random  — chance a player who picks uniformly among moves Lean accepts wins
            (a move Lean rejects just bounces back, so it isn't counted)
  first   — how many of the first moves still leave a way to win
  best    — a shortest winning line
  states  — distinct positions explored

Usage: python3 tools/solve.py [level-id ...]     (default: every level)
"""
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from levels import LEVELS  # noqa: E402
from server import check  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
POOL = ThreadPoolExecutor(max_workers=os.cpu_count() or 8)


def choices(states):
    """Card choices for each (goal, hand), from the game's own cards.js."""
    req = [{"target": g["target"], "hyps": g["hyps"], "cards": hand} for g, hand in states]
    out = subprocess.run(["node", os.path.join(HERE, "choices.js")], input=json.dumps(req),
                         capture_output=True, text=True, check=True).stdout
    return json.loads(out)


def describe(m):
    if "lemma" in m:
        return f"{'← ' if m.get('reverse') else ''}{m['lemma']} {' '.join(m['args'])}"
    if "hyp" in m:
        return f"{m['card']} {'← ' if m.get('reverse') else ''}{m['hyp']}"
    return m["card"]


def solve(level_id):
    level = LEVELS[level_id]
    start = check(level_id, [])
    # Explore breadth-first. A position is the goal (plus facts) and the cards
    # left; different move orders reaching the same position share its result.
    key = lambda r, hand: (json.dumps(r["goals"]), tuple(sorted(hand)))  # noqa: E731
    nodes = {}  # key -> {"solved", "children": [(move, child key)]}
    frontier = [(start, list(level["hand"]), [])]
    nodes[key(start, level["hand"])] = None
    while frontier:
        live = [(r, hand, ms) for r, hand, ms in frontier if not r["solved"]]
        for r, hand, ms in frontier:
            if r["solved"]:
                nodes[key(r, hand)] = {"solved": True, "children": []}
        if not live:
            break
        opts = choices([(r["goals"][0], hand) for r, hand, _ in live])
        jobs = []
        for (r, hand, ms), by_card in zip(live, opts):
            for card, moves in by_card.items():
                rest = list(hand)
                rest.remove(card)
                for m in (moves if moves is not None else [{"card": card}]):
                    jobs.append((key(r, hand), m, ms + [m], rest))
        results = list(POOL.map(lambda j: check(level_id, j[2]), jobs))
        frontier = []
        for (parent, m, ms, rest), res in zip(jobs, results):
            node = nodes[parent] or {"solved": False, "children": []}
            nodes[parent] = node
            if not res["ok"]:
                continue  # bounces back: not a move
            k = key(res, rest)
            node["children"].append((m, k))
            if k not in nodes:
                nodes[k] = None
                frontier.append((res, rest, ms))
        for r, hand, _ in live:
            nodes[key(r, hand)] = nodes[key(r, hand)] or {"solved": False, "children": []}

    memo = {}

    def p_win(k):  # random player's chance of winning from here
        if k not in memo:
            n = nodes[k]
            memo[k] = 1.0 if n["solved"] else (
                sum(p_win(c) for _, c in n["children"]) / len(n["children"]) if n["children"] else 0.0)
        return memo[k]

    def best(k):
        n = nodes[k]
        if n["solved"]:
            return []
        lines = [[m] + b for m, c in n["children"] if (b := best(c)) is not None]
        return min(lines, key=len) if lines else None

    root = key(start, level["hand"])
    firsts = nodes[root]["children"]
    winning_firsts = sum(p_win(c) > 0 for _, c in firsts)
    line = best(root)
    return {
        "random": p_win(root),
        "first": f"{winning_firsts}/{len(firsts)}",
        "best": " → ".join(map(describe, line)) if line else "UNSOLVABLE",
        "states": len(nodes),
    }


if __name__ == "__main__":
    ids = sys.argv[1:] or list(LEVELS)
    for lid in ids:
        r = solve(lid)
        print(f"{lid:12} random {r['random']:6.1%}  first {r['first']:>5}  states {r['states']:4}  best: {r['best']}")
