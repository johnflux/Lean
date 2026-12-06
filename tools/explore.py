#!/usr/bin/env python3
"""How a level plays, by brute force: every position the cards can reach,
how far each is from winning, and how likely a player is to win just by
clicking at random.

Moves come from the game's own card code (tools/choices.js), so they are
exactly what a player is offered. Their effect is simulated here (laws and
facts rewrite every copy of what they match, as Lean's `rewrite` does with
all arguments given; rfl closes a goal whose two sides are the same once
plain sums are done) — fast enough to explore thousands of positions while
designing a level. Lean has the last word: test_levels.py and the routes.

Only ordinary-number levels (base "nat"): + and ×, numerals, letters.

Usage:
  python3 tools/explore.py laws-3 swap-8
  python3 tools/explore.py --try '(a b c : ℕ)' 'a + b + c = c + (b + a)' add_comm add_assoc rfl
"""
import argparse
import json
import os
import random
import re
import subprocess
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
import levels  # noqa: E402

# ---- expressions: ("+", l, r), ("*", l, r), ("v", name), ("n", value) ----

TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][\w']*)|(.))")


def parse(text):
    toks = [m for m in TOKEN.findall(text.replace("×", "*").replace("·", "*")) if any(m)]
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else ("", "", "")

    def atom():
        nonlocal pos
        num, name, sym = peek()
        pos += 1
        if num:
            return ("n", int(num))
        if name:
            return ("v", name)
        if sym == "(":
            e = expr()
            assert peek()[2] == ")", f"no ) in {text!r}"
            pos += 1
            return e
        raise ValueError(f"can't read {text!r}")

    def level(ops, below):
        nonlocal pos
        e = below()
        while peek()[2] and peek()[2] in ops:
            op = peek()[2]
            pos += 1
            e = (op, e, below())
        return e

    def expr():
        return level("+", lambda: level("*", atom))

    e = expr()
    assert pos == len(toks), f"left over in {text!r}"
    return e


def show(e, prec=0, right=False):
    if e[0] == "v":
        return e[1]
    if e[0] == "n":
        return str(e[1])
    p = 1 if e[0] == "+" else 2
    s = f"{show(e[1], p)} {e[0]} {show(e[2], p, True)}"
    # (left-associative: a + b + c is (a + b) + c; a + (b + c) needs brackets)
    return f"({s})" if p < prec or (p == prec and right) else s


def side(text):
    l, r = text.split(" = ")
    return parse(l), parse(r)


def subst(e, env):
    if e[0] == "v":
        return env.get(e[1], e)
    if e[0] == "n":
        return e
    return (e[0], subst(e[1], env), subst(e[2], env))


def replace(e, old, new):
    """Every copy of old in e, as new (outermost first: a copy inside a
    copy is gone with it). Also: was there one?"""
    if e == old:
        return new, True
    if e[0] in "vn":
        return e, False
    l, a = replace(e[1], old, new)
    r, b = replace(e[2], old, new)
    return (e[0], l, r), a or b


def evaluate(e):
    """Plain sums done: 3 + 3 is 6 (what rfl does on ordinary numbers)."""
    if e[0] in "vn":
        return e
    l, r = evaluate(e[1]), evaluate(e[2])
    if l[0] == "n" and r[0] == "n":
        return ("n", l[1] + r[1] if e[0] == "+" else l[1] * r[1])
    return (e[0], l, r)


# ---- positions: (target text, ((names, type), ...)) ----

def hyps_of(binders):
    out = []
    for m in re.finditer(r"\(([^():]+?)\s*:\s*([^()]+(?:\([^()]*\)[^()]*)*)\)", binders):
        out.append((tuple(m.group(1).split()), m.group(2).strip()))
    return tuple(out)


def board(pos):
    target, hyps = pos
    return {"target": target, "hyps": [{"names": list(n), "type": t} for n, t in hyps]}


def apply(pos, move, lemmas):
    """The position after a move, "won", or None if it doesn't go."""
    target, hyps = pos
    card = move["card"]
    if card == "rfl":
        l, r = side(target)
        return "won" if evaluate(l) == evaluate(r) else None
    if card == "exact":
        t = next((t for n, t in hyps if move["hyp"] in n), None)
        return "won" if t is not None and side(t) == side(target) else None
    if card == "rw":
        t = next((t for n, t in hyps if move["hyp"] in n), None)
        old, new = side(t)
    elif move.get("lemma") in lemmas:
        info = lemmas[move["lemma"]]
        env = dict(zip(info["vars"], (parse(a) for a in move["args"])))
        old, new = (subst(x, env) for x in side(info["statement"]))
    else:
        raise ValueError(f"can't simulate {move}")
    if move.get("reverse"):
        old, new = new, old
    at = move.get("at")
    if at:
        i = next(i for i, (n, _) in enumerate(hyps) if at in n)
        l, r = side(hyps[i][1])
        (l, a), (r, b) = replace(l, old, new), replace(r, old, new)
        if not (a or b):
            return None
        return target, hyps[:i] + ((hyps[i][0], f"{show(l)} = {show(r)}"),) + hyps[i + 1:]
    l, r = side(target)
    (l, a), (r, b) = replace(l, old, new), replace(r, old, new)
    return (f"{show(l)} = {show(r)}", hyps) if a or b else None


def offered(positions, cards, lemmas, scripts):
    req = [{**board(p), "cards": cards, "lemmas": lemmas, "scripts": scripts, "moves": []} for p in positions]
    out = subprocess.run(["node", os.path.join(HERE, "choices.js")], input=json.dumps(req),
                         capture_output=True, text=True, check=True).stdout
    return [[m for card, ms in res.items() for m in ([{"card": card}] if ms is None else ms)]
            for res in json.loads(out)]


def explore(start, cards, lemmas, scripts={}, limit=20000):
    """Every position reachable (up to limit): {pos: [(move, result), ...]}."""
    graph, todo, seen = {}, [start], {start}
    while todo and len(graph) < limit:
        batch, todo = todo[:400], todo[400:]
        for pos, moves in zip(batch, offered(batch, cards, lemmas, scripts)):
            graph[pos] = [(m, apply(pos, m, lemmas)) for m in moves]
            for _, r in graph[pos]:
                if r and r != "won" and r not in seen:
                    seen.add(r)
                    todo.append(r)
    return graph


def distances(graph):
    """Moves to win from each position (None: can't, from what was explored)."""
    back = {}
    for p, edges in graph.items():
        for _, r in edges:
            back.setdefault(r, set()).add(p)
    dist, q = {}, deque()
    for p, edges in graph.items():
        if any(r == "won" for _, r in edges):
            dist[p] = 1
            q.append(p)
    while q:
        p = q.popleft()
        for b in back.get(p, ()):
            if b not in dist:
                dist[b] = dist[p] + 1
                q.append(b)
    return dist


def random_win(graph, start, clicks, by_card=True):
    """Chance of winning within this many clicks, playing at random: a card
    at random, then one of its options at random (by_card), as the hand
    offers them. A move that doesn't go wastes the click."""
    prob = {start: 1.0}
    won = 0.0
    for _ in range(clicks):
        nxt = {}
        for p, w in prob.items():
            edges = graph.get(p)
            if not edges:
                continue
            groups = {}
            for m, r in edges:
                groups.setdefault(m["card"] if by_card else id(m), []).append(r)
            for rs in groups.values():
                for r in rs:
                    share = w / len(groups) / len(rs)
                    if r == "won":
                        won += share
                    else:
                        q = r or p
                        nxt[q] = nxt.get(q, 0) + share
        prob = nxt
    return won


def report(name, start, cards, lemmas, scripts={}, limit=20000):
    graph = explore(start, cards, lemmas, scripts, limit)
    dist = distances(graph)
    d0 = dist.get(start)
    print(f"== {name}: {start[0]}")
    if d0 is None:
        print(f"   can't be won ({len(graph)} positions explored)")
        return
    first = graph[start]
    kinds = {"closer": 0, "same": 0, "further": 0, "stuck": 0, "fails": 0}
    for m, r in first:
        if r == "won":
            kinds["closer"] += 1
        elif r is None:
            kinds["fails"] += 1
        elif r not in dist:
            kinds["stuck"] += 1
        else:
            kinds[("closer" if dist[r] < d0 else "same" if dist[r] == d0 else "further")] += 1
    lost = sum(1 for p in graph if p not in dist)
    far = max(dist.values())
    routes = count_shortest(graph, dist, start)
    print(f"   shortest win: {d0} moves ({routes} shortest routes); {len(graph)} positions"
          f"{' (limit hit)' if len(graph) >= limit else ''}, furthest {far} away, {lost} stuck for good")
    print(f"   first move: {len(first)} on offer — " + ", ".join(f"{v} {k}" for k, v in kinds.items() if v))
    print(f"   random clicking wins: {random_win(graph, start, d0):.1%} in {d0} clicks, "
          f"{random_win(graph, start, 2 * d0):.1%} in {2 * d0}, {random_win(graph, start, 4 * d0):.1%} in {4 * d0}")
    p, path = start, []
    while dist.get(p, 0) > 1:
        m, p = min(((m, r) for m, r in graph[p] if r and r != "won" and r in dist), key=lambda x: dist[x[1]])
        path.append(f"{move_text(m)}  →  {p[0]}" + (f"   [{'; '.join(t for _, t in p[1] if '=' in t)}]" if any('=' in t for _, t in p[1]) else ""))
    print("   a shortest route:\n     " + "\n     ".join(path + [move_text(next(m for m, r in graph[p] if r == "won"))]))


def count_shortest(graph, dist, start):
    memo = {}

    def n(p):
        if p in memo:
            return memo[p]
        if dist[p] == 1:
            memo[p] = sum(1 for _, r in graph[p] if r == "won")
        else:
            memo[p] = sum(n(r) for _, r in graph[p] if r and r != "won" and dist.get(r) == dist[p] - 1)
        return memo[p]
    return n(start)


def move_text(m):
    if m["card"] in ("rfl", "exact"):
        return m["card"] + (f" {m['hyp']}" if "hyp" in m else "")
    arrow = "← " if m.get("reverse") else ""
    if m["card"] == "rw":
        return f"rw {arrow}{m['hyp']}" + (f" at {m['at']}" if m.get("at") else "")
    return f"{arrow}{m['lemma']} " + " ".join(a if re.fullmatch(r"[\w']+", a) else f"({a})" for a in m["args"])


def level_report(lid, limit):
    lv = levels.LEVELS[lid]
    lemmas, scripts = levels.card_infos(lv)
    report(lid, (lv["statement"], hyps_of(lv["binders"])), lv["cards"], lemmas, scripts, limit)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--try", nargs="+", dest="trial", metavar="BINDERS STATEMENT CARD",
                    help="a level that isn't written yet: binders, statement, then its cards")
    ap.add_argument("--limit", type=int, default=20000)
    ap.add_argument("levels", nargs="*")
    a = ap.parse_args()
    for lid in a.levels:
        level_report(lid, a.limit)
    if a.trial:
        binders, statement, *cards = a.trial
        lv = {"binders": binders, "statement": statement, "cards": cards, "base": "nat", "id": "_try"}
        lemmas, scripts = levels.card_infos(lv)
        report("try", (statement, hyps_of(binders)), cards, lemmas, scripts, a.limit)
