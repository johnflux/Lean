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
SYMM = {"card": "symm"}


def exact(h):
    return {"card": "exact", "hyp": h}


def lem(name, *args, rev=False):
    return {"card": "lemma", "lemma": name, "args": list(args), "reverse": rev}

# level id -> (solution, [moves that must leave the level unprovable / fail])
CASES = {
    "tutorial-1": ([rw("h"), RFL], []),
    "tutorial-2": ([rw("h2"), RFL], [[rw("h1")], [rw("h3")]]),
    "tutorial-3": ([rw("h1"), rw("h2"), RFL], []),
    "tutorial-4": ([rw("h1"), exact("h2")], [[exact("h2")], [rw("h2")]]),
    "tutorial-5": ([rw("h1", True), exact("h2")], [[rw("h1")], [rw("h2")], [rw("h2", True), exact("h1")]]),
    # Without the mirror, h2 is back to front.
    "tutorial-6": ([SYMM, rw("h1"), exact("h2")], [[rw("h1"), exact("h2")]]),
    "tutorial-7": ([rw("h1"), rw("h2"), SYMM, exact("h3")], [[rw("h1"), rw("h2"), exact("h3")]]),
    # Trap: h4 breaks up x + y; and forgetting the mirror leaves h5 back to front.
    "tutorial-8": ([SYMM, rw("h3"), rw("h2"), rw("h1"), exact("h5")],
                   [[SYMM, rw("h3"), rw("h2"), rw("h4"), exact("h5")],
                    [rw("h3"), rw("h2"), rw("h1"), exact("h5")]]),
    "algebra-1": ([lem("Nat.add_comm", "a + b", "c"), lem("Nat.add_comm", "a", "b"), RFL], []),
    # Trap: flipping a × b flips it on both sides.
    "algebra-2": ([lem("Nat.add_comm", "a * b", "c * d"), lem("Nat.mul_comm", "c", "d"), RFL],
                  [[lem("Nat.mul_comm", "a", "b"), lem("Nat.add_comm", "b * a", "c * d"), RFL]]),
    "algebra-3": ([lem("Nat.left_distrib", "a", "b", "c"), lem("Nat.add_comm", "a * b", "a * c"),
                   lem("Nat.mul_comm", "a", "c"), RFL],
                  [[lem("Nat.left_distrib", "a", "b", "c"), lem("Nat.mul_comm", "a", "b"),
                    lem("Nat.add_comm", "b * a", "a * c"), RFL]]),
    "algebra-4": ([lem("Nat.add_comm", "a * b", "c * a"), lem("Nat.mul_comm", "a", "b"),
                   lem("Nat.right_distrib", "c", "b", "a", rev=True), RFL], []),
    # Trap: tidying 0 + a away means the goal can never look like h.
    "algebra-5": ([lem("Nat.add_comm", "0", "a"), exact("h")], [[lem("Nat.zero_add", "a"), exact("h")]]),
    # Trap: sliding the left brackets the wrong way leaves c stuck on the outside.
    "algebra-6": ([lem("Nat.add_assoc", "a", "c", "b"), lem("Nat.add_comm", "b", "c"), RFL],
                  [[lem("Nat.add_assoc", "a", "b", "c", rev=True), lem("Nat.add_comm", "a", "b"),
                    lem("Nat.add_comm", "b + a", "c"), RFL]]),
    # Trap: flipping (a + b) × 2 first puts both 2s in front.
    "algebra-7": ([rw("h1"), rw("h2", True), lem("Nat.right_distrib", "a", "b", "2"), lem("Nat.mul_comm", "a", "2"),
                   lem("Nat.add_comm", "2 * a", "b * 2"), RFL],
                  [[rw("h1"), lem("Nat.mul_comm", "a + b", "2"), lem("Nat.left_distrib", "2", "a", "b"), rw("h2"),
                    lem("Nat.add_comm", "c", "2 * b"), RFL]]),
    "algebra-8": ([SYMM, rw("h1"), lem("Nat.add_zero", "x"), lem("Nat.mul_comm", "z + x", "2"),
                   lem("Nat.add_comm", "z", "x"), lem("Nat.left_distrib", "2", "x", "z"), exact("h2")],
                  [[SYMM, rw("h1"), lem("Nat.add_zero", "x"), lem("Nat.right_distrib", "z", "x", "2"), exact("h2")]]),
}


def run(level_id):
    level = LEVELS[level_id]
    solution, traps = CASES[level_id]
    problems = []
    # The hand must hold enough cards of each kind the solution plays.
    card_of = {"Nat.add_comm": "add_comm", "Nat.mul_comm": "mul_comm", "Nat.add_assoc": "add_assoc",
               "Nat.left_distrib": "mul_add", "Nat.right_distrib": "mul_add", "Nat.add_zero": "add_zero",
               "Nat.zero_add": "add_zero", "Nat.mul_one": "mul_one", "Nat.one_mul": "mul_one"}
    needed = {}
    for m in solution:
        c = m["card"] if m["card"] != "lemma" else card_of[m["lemma"]]
        if c == "mul_add" and m.get("reverse"):
            c = "factor"
        needed[c] = needed.get(c, 0) + 1
    for c, n in needed.items():
        if n > level["hand"].count(c):
            problems.append(f"solution needs {n}× {c}, hand has {level['hand'].count(c)}")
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
