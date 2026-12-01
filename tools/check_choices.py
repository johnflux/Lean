#!/usr/bin/env python3
"""Can a player actually make every move of each level's solution?

Replays each solution through Lean step by step, and at each step checks the
move is one of the choices the game offers for that card (same code the
browser runs, via tools/choices.js).

Usage: python3 tools/check_choices.py [level-id ...]
"""
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from levels import LEVELS, lemma_info, script_info  # noqa: E402
from server import check  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def offered(goal, level):
    lemmas = {c: lemma_info(c, level) for c in level["cards"] if lemma_info(c, level)}
    scripts = {c: {**script_info(c, level), "options": [o["label"] for o in script_info(c, level)["options"]]}
               for c in level["cards"] if script_info(c, level)}
    req = [{"target": goal["target"], "hyps": goal["hyps"], "cards": level["cards"], "lemmas": lemmas,
            "scripts": scripts}]
    out = subprocess.run(["node", os.path.join(HERE, "choices.js")], input=json.dumps(req),
                         capture_output=True, text=True, check=True).stdout
    return json.loads(out)[0]


def norm(m):
    return json.dumps({k: v for k, v in m.items() if v not in (False, None)}, sort_keys=True)


def run(level_id):
    level = LEVELS[level_id]
    problems = []
    for k, move in enumerate(level["solution"]):
        r = check(level_id, level["solution"][:k])
        goal = r["goals"][0]
        choices = offered(goal, level)[move["card"]]
        if choices is None:
            ok = set(move) <= {"card"} or move.get("option") == 0
        else:
            ok = norm(move) in {norm(c) for c in choices}
        if not ok:
            problems.append(f"step {k + 1} {norm(move)} not offered on `{goal['target']}`; "
                            f"offered: {[norm(c) for c in (choices or [])]}")
    return level_id, problems


if __name__ == "__main__":
    ids = sys.argv[1:] or [k for k, v in LEVELS.items() if not v.get("imported")]
    failed = False
    with ThreadPoolExecutor() as pool:
        for lid, problems in pool.map(run, ids):
            print(("FAIL " if problems else "ok   ") + lid, *problems, sep="\n     " if problems else "")
            failed |= bool(problems)
    sys.exit(1 if failed else 0)
