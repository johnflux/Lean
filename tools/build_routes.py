#!/usr/bin/env python3
"""Check every level's known routes ahead of time: routes/<level>.json.

A level's known routes are its correct route (the reference solution), plus
every move the game offers that steps off it, up to --depth such steps in a
row. Each is checked in Lean once, here; the server then answers them
instantly, even with Lean asleep or not installed.

Usage: python3 tools/build_routes.py [--depth N] [level-id ...]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import server  # noqa: E402
from levels import LEVELS, lemma_info, script_info  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def route_key(tactics):
    return "\n".join(tactics)


def pack(results):
    """{tactics key: result} → the file's compact form (see server.py):
    each distinct fact and goal is written once, in a table; positions form
    a tree, one node per move, so shared steps are written once too.

    Lean's tables of a goal's pieces (lean/GameGoals.lean) are written once
    each too, without their text (it's the goal's or fact's own): "pieces"
    is a list of them, each [[s, e, path, type, funs?], …] with the path as
    "1,k,2" (null if conv can't go there) and the type a number into
    "types"; a goal's 4th entry is its target's, and "fact_pieces" gives a
    fact's ({fact number: pieces number})."""
    facts, goals, fact_ix, goal_ix = [], [], {}, {}
    pieces, piece_ix, types, type_ix = [], {}, [], {}
    fact_pieces = {}

    def intern(table, index, item):
        k = json.dumps(item, ensure_ascii=False)
        if k not in index:
            index[k] = len(table)
            table.append(item)
        return index[k]

    def packed(t):
        rows = [[p["s"], p["e"], ",".join(p["path"]) if "path" in p else None,
                 intern(types, type_ix, p["type"]) if "type" in p else None, *([p["funs"]] if p.get("funs") else [])]
                for p in t["pieces"]]
        return intern(pieces, piece_ix, rows)

    def fact(h, table):
        i = intern(facts, fact_ix, [h["type"], *h["names"]])
        t = next((table["hyps"][n] for n in h["names"] if n in table["hyps"]), None) if table else None
        if t and str(i) not in fact_pieces:
            fact_pieces[str(i)] = packed(t)
        return i

    root = {}
    for key, r in sorted(results.items()):
        node = root
        for t in (key.split("\n") if key else []):
            node = node.setdefault("n", {}).setdefault(t, {})
        node["r"] = 0 if not r["ok"] else [
            intern(goals, goal_ix, [g["case"], g["target"], [fact(h, g.get("table")) for h in g["hyps"]]]
                   + ([packed(g["table"]["target"])] if g.get("table") else []))
            for g in r["goals"]]
    out = {"facts": facts, "goals": goals, "tree": root}
    if pieces:
        out.update({"pieces": pieces, "types": types, "fact_pieces": fact_pieces})
    return out


def solution_moves(level):
    """The correct route, as moves. Imported games give their proof as Lean
    text: one tactic per line, with bullets (·) flattened — the goals come in
    the same order either way."""
    if not level.get("imported"):
        return level["solution"]
    # (a proof wrapped in { … }, as the Knights and Knaves game writes them:
    # the braces aren't moves)
    # Nor are comments, or a #check left in.
    text = re.sub(r"/-.*?-/", "", level["solution_text"], flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    moves, lines = [], [l for l in text.split("\n")
                        if l.strip() not in ("", "{", "}") and not l.strip().startswith("#")]
    indent = lambda l: len(l) - len(l.lstrip())
    k = 0
    while k < len(lines):
        line, base = lines[k].strip(), indent(lines[k])
        k += 1
        # A move ending `by` (or `:=`) goes on over the more indented lines
        # after it: one move, its lines joined with `;`.
        if re.search(r"(?:\bby|:=)$", line):
            more = []
            while k < len(lines) and indent(lines[k]) > base:
                more.append(lines[k].strip())
                k += 1
            line = line + " " + "; ".join(more)
        while line.startswith("·"):
            line = line[1:].strip()
        if line:
            line = re.sub(r"^(\w+):=", r"\1 :=", line)  # (`have:= …`)
            card, _, args = line.partition(" ")
            moves.append({"card": card, "args": " ".join(args.split())})
    return moves


def offered(level, states):
    """For each (moves, goals) state: every move the game offers there."""
    public = None
    if level.get("imported"):
        public = {k: v for k, v in level.items() if not k.startswith("_") and k not in ("solution", "solution_text")}
    lemmas = {c: lemma_info(c, level) for c in level["cards"] if lemma_info(c, level)}
    scripts = {c: {**script_info(c, level), "options": [o["label"] for o in script_info(c, level)["options"]]}
               for c in level["cards"] if script_info(c, level)}
    req = [{"target": goals[0]["target"], "hyps": goals[0]["hyps"], "cards": level["cards"], "lemmas": lemmas,
            "scripts": scripts, "imported": public, "moves": moves} for moves, goals in states]
    out = subprocess.run(["node", os.path.join(HERE, "choices.js")], input=json.dumps(req),
                         capture_output=True, text=True, check=True).stdout
    result = []
    for (moves, goals), cards in zip(states, json.loads(out)):
        ms = [m for card, choices in cards.items()
              for m in ([{"card": card}] if choices is None else choices)]
        # Clicking a waiting goal to work on it is a move too.
        ms += [{"card": "focus", "goal": k} for k in range(2, len(goals) + 1)]
        result.append(ms)
    return result


def proof_checks(level):
    """Does an imported level's own proof, as written, check on our Lean?"""
    import gameimport as gi
    game = server.GAMES[level["game"]]["_game"]
    lvl = level["_level"]
    lines = lvl["proof"].split("\n")
    if lvl.get("preamble"):  # (run first, at the proof's indentation)
        lines.insert(0, " " * min(len(x) - len(x.lstrip()) for x in gi.strip_comments_and_strings(lvl["proof"]).split("\n") if x.strip()) + lvl["preamble"])
    proof = "\n".join("  " + x for x in lines)
    opts = "".join(f"set_option {o} in " for o in lvl.get("options", []))
    body = f"{opts}example {lvl['binders']} : {lvl['statement']} := by\n{proof}\n"
    msgs = server.REPL.run_setup(gi.level_setup(game, lvl), body)
    return not any(m.get("severity") == "error" for m in msgs)


def build(level_id, depth, pool):
    level = LEVELS[level_id]
    results = {}  # tactics key -> result

    def run(moves):
        try:
            tactics = [server.move_to_tactic(level, m) for m in moves]
        except server.BadMove:
            return None, None
        key = route_key(tactics)
        if key not in results:
            r = server._check(level, tactics)
            r.pop("tactics", None)
            # Why a card doesn't fit isn't shown (that's the puzzle), and
            # every move typed here is a correct one: failures are just that.
            if not r["ok"]:
                r = {"ok": False}
            results[key] = r
        return key, results[key]

    route = solution_moves(level)
    # The correct route: every prefix.
    frontier = []
    for k in range(len(route) + 1):
        key, r = run(route[:k])
        if r is None or not r["ok"] or (k == len(route) and not r["solved"]):
            problem = (f"the correct route fails at step {k}: {r and r.get('error')}" if r is None or not r["ok"]
                       else "the correct route doesn't finish the proof")
            if not level.get("imported"):
                return level_id, None, problem
            # An imported game's proof that won't go card by card (a move
            # spread over lines, say) — or that doesn't check here at all.
            # Whichever: keep what did work, at least the starting position,
            # and say which.
            if not proof_checks(level):
                return level_id, None, problem
            return level_id, {"version": server.routes_version(level), "positions": len(results),
                              "partial": problem[:300], **pack(results)}, None
        if not r["solved"]:
            frontier.append((route[:k], r["goals"], route[k] if k < len(route) else None))
    on_route = {route_key([server.move_to_tactic(level, m) for m in route[:k]]) for k in range(len(route) + 1)}
    # Then step off it, up to `depth` times in a row.
    for _ in range(depth):
        nexts = offered(level, [(m, g) for m, g, _ in frontier])
        todo = [moves + [m] for (moves, _, _), ms in zip(frontier, nexts) for m in ms]
        checked = list(pool.map(run, todo))
        frontier = [(moves, r["goals"], None) for moves, (key, r) in zip(todo, checked)
                    if r and r["ok"] and not r["solved"] and key not in on_route]
    return level_id, {"version": server.routes_version(level), "positions": len(results), **pack(results)}, None


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--depth", type=int, default=1)
    ap.add_argument("--depth-new-games", type=int, default=1,
                    help="depth for imported games other than the Number Theory Game")
    ap.add_argument("--game", help="only this game's levels (leancards: ours)")
    ap.add_argument("levels", nargs="*")
    args = ap.parse_args()
    os.makedirs(server.ROUTES_DIR, exist_ok=True)
    failed = False
    with ThreadPoolExecutor(8) as pool:
        ids = args.levels or [k for k, v in LEVELS.items() if not args.game or v.get("game", "leancards") == args.game]
        for lid in ids:
            t = time.time()
            g = LEVELS[lid].get("game", "leancards")
            try:
                lid, data, problem = build(lid, args.depth if g in ("leancards", "numbertheorygame") else args.depth_new_games, pool)
            except Exception as e:  # e.g. a move that makes Lean itself crash
                print(f"ERR  {lid}: {type(e).__name__}: {e}")
                failed = True
                continue
            if problem:
                print(f"FAIL {lid}: {problem}")
                # An imported game's level whose own solution doesn't check
                # here (written for another Lean/Mathlib): say so, so the
                # game can tell players. Our own levels must all work.
                if LEVELS[lid].get("imported"):
                    with open(os.path.join(server.ROUTES_DIR, f"{lid}.json"), "w", encoding="utf-8") as f:
                        json.dump({"version": server.routes_version(LEVELS[lid]), "broken": problem[:500]}, f,
                                  ensure_ascii=False)
                        f.write("\n")
                else:
                    failed = True
                continue
            path = os.path.join(server.ROUTES_DIR, f"{lid}.json")
            with open(path, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
                f.write("\n")
            print(f"{'part' if data.get('partial') else 'ok  '} {lid}: {data['positions']} positions, {os.path.getsize(path) // 1024} KB, "
                  f"{time.time() - t:.0f}s")
    sys.exit(1 if failed else 0)
