"""The curriculum: worlds of levels. See docs/curriculum.md for the plan.

Every level proves one statement. A level with a `theorem` name adds that
theorem to the library: later levels can be dealt it as a card, and its Lean
proof (built from the level's `solution`) is included before them.

Level fields:
  id, title
  theorem   — name the result is saved under (None for a plain exercise)
  binders, statement — the Lean statement
  learn     — the one idea this level teaches (shown at the top)
  hint
  cards     — the cards dealt (reusable): tactic names, rule names, theorem names
  solution  — a winning sequence of moves (tests use it; it is also the
              library proof of the theorem)
"""
import re

# ---------- moves (the same shapes the client sends) ----------


def RW(h, rev=False):
    return {"card": "rw", "hyp": h, "reverse": rev}


def EXACT(h):
    return {"card": "exact", "hyp": h}


def IND(v):
    return {"card": "induction", "var": v}


def L(name, *args, rev=False):
    """Rewrite with a rule or theorem card."""
    return {"card": name, "lemma": name, "args": list(args), "reverse": rev}


RFL = {"card": "rfl"}
SYMM = {"card": "symm"}

TACTICS = {"rfl", "rw", "exact", "symm", "induction"}

# ---------- rules: the definitions, true by construction ----------

RULES = {
    "one_eq_succ_zero": {"binders": "", "statement": "1 = succ 0",
                         "text": "1 is the number after 0."},
    "add_zero": {"binders": "(a : N)", "statement": "a + 0 = a",
                 "text": "Adding 0 changes nothing."},
    "add_succ": {"binders": "(a b : N)", "statement": "a + succ b = succ (a + b)",
                 "text": "Adding one more gives one more."},
    "mul_zero": {"binders": "(a : N)", "statement": "a * 0 = 0",
                 "text": "Anything times 0 is 0."},
    "mul_succ": {"binders": "(a b : N)", "statement": "a * succ b = a * b + a",
                 "text": "One more lot of a."},
}

# ---------- worlds ----------

_RULES_WORLD = [
    {
        "id": "rules-1", "title": "The same", "theorem": None,
        "binders": "(x y : N)", "statement": "x + y = x + y",
        "learn": "rfl wins when both sides are exactly the same.",
        "hint": "Play rfl.",
        "cards": ["rfl"],
        "solution": [RFL],
    },
    {
        "id": "rules-2", "title": "Swap", "theorem": None,
        "binders": "(x y : N) (h : y = x + 1)", "statement": "y + y = (x + 1) + (x + 1)",
        "learn": "rw uses a fact to replace one thing with what it equals — everywhere it appears.",
        "hint": "h says y is x + 1.",
        "cards": ["rw", "rfl"],
        "solution": [RW("h"), RFL],
    },
    {
        "id": "rules-3", "title": "Match", "theorem": None,
        "binders": "(x y z : N) (h1 : x = y) (h2 : y + y = z)", "statement": "x + x = z",
        "learn": "exact wins when the goal is exactly one of your facts.",
        "hint": "Make the goal look like h2.",
        "cards": ["rw", "exact", "rfl"],
        "solution": [RW("h1"), EXACT("h2")],
    },
    {
        "id": "rules-4", "title": "Backwards", "theorem": None,
        "binders": "(x y z : N) (h1 : y = x + 1) (h2 : y = z)", "statement": "x + 1 = z",
        "learn": "A fact works in both directions: ← h1 replaces x + 1 with y.",
        "hint": "There is no y in the goal — so swap the other way.",
        "cards": ["rw", "exact", "rfl"],
        "solution": [RW("h1", True), EXACT("h2")],
    },
    {
        "id": "rules-5", "title": "Mirror", "theorem": None,
        "binders": "(x z : N) (h : z = x + x)", "statement": "x + x = z",
        "learn": "symm turns the goal around: a = b becomes b = a.",
        "hint": "h is the goal, back to front.",
        "cards": ["symm", "exact", "rfl"],
        "solution": [SYMM, EXACT("h")],
    },
    {
        "id": "rules-6", "title": "What is 1?", "theorem": None,
        "binders": "(x : N)", "statement": "succ 0 + x = 1 + x",
        "learn": "These numbers are built from 0 and succ (\"the next one\"). Rule cards say what things mean: 1 is succ 0.",
        "hint": "Rewrite 1 as succ 0.",
        "cards": ["one_eq_succ_zero", "rfl"],
        "solution": [L("one_eq_succ_zero"), RFL],
    },
    {
        "id": "rules-7", "title": "Adding zero", "theorem": None,
        "binders": "(a b : N)", "statement": "(a + 0) + (b + 0) = a + b",
        "learn": "Addition is defined by two rules. The first: adding 0 changes nothing. Cards can be played again and again.",
        "hint": "Use add_zero on each + 0.",
        "cards": ["add_zero", "rfl"],
        "solution": [L("add_zero", "a"), L("add_zero", "b"), RFL],
    },
    {
        "id": "rules-8", "title": "One more", "theorem": "add_one",
        "binders": "(a : N)", "statement": "a + 1 = succ a",
        "learn": "The second rule of addition: a + succ b = succ (a + b). Prove this and it becomes your own card.",
        "hint": "Turn 1 into succ 0 first.",
        "cards": ["one_eq_succ_zero", "add_zero", "add_succ", "rfl"],
        "solution": [L("one_eq_succ_zero"), L("add_succ", "a", "0"), L("add_zero", "a"), RFL],
    },
]

_ADDITION_WORLD = [
    {
        "id": "add-1", "title": "Induction", "theorem": "zero_add",
        "binders": "(n : N)", "statement": "0 + n = n",
        "learn": "Induction: prove it for 0, then prove it for succ n assuming it's true for n (that assumption is ih).",
        "hint": "Play induction on n. In the second goal, add_succ then ih.",
        "cards": ["induction", "rw", "add_zero", "add_succ", "rfl"],
        "solution": [IND("n"), L("add_zero", "0"), RFL, L("add_succ", "0", "n"), RW("ih"), RFL],
    },
    {
        "id": "add-2", "title": "Which variable?", "theorem": "succ_add",
        "binders": "(a b : N)", "statement": "succ a + b = succ (a + b)",
        "learn": "The rules only unfold the right-hand number of a +, so do induction on the one on the right.",
        "hint": "Induction on b.",
        "cards": ["induction", "rw", "add_zero", "add_succ", "rfl"],
        "solution": [IND("b"), L("add_zero", "succ a"), L("add_zero", "a"), RFL,
                     L("add_succ", "succ a", "b"), RW("ih"), L("add_succ", "a", "b"), RFL],
    },
    {
        "id": "add-3", "title": "Order doesn't matter", "theorem": "add_comm",
        "binders": "(a b : N)", "statement": "a + b = b + a",
        "learn": "Your own theorems are cards now. zero_add and succ_add are exactly what this induction needs.",
        "hint": "Induction on b. Unfold both sides of each goal until they match.",
        "cards": ["induction", "rw", "add_zero", "add_succ", "zero_add", "succ_add", "rfl"],
        "solution": [IND("b"), L("add_zero", "a"), L("zero_add", "a"), RFL,
                     L("add_succ", "a", "b"), L("succ_add", "b", "a"), RW("ih"), RFL],
    },
    {
        "id": "add-4", "title": "Brackets", "theorem": "add_assoc",
        "binders": "(a b c : N)", "statement": "(a + b) + c = a + (b + c)",
        "learn": "Brackets matter until you've proved they don't. Induction on the last number again.",
        "hint": "Induction on c; add_succ three times in the second goal.",
        "cards": ["induction", "rw", "add_zero", "add_succ", "rfl"],
        "solution": [IND("c"), L("add_zero", "a + b"), L("add_zero", "b"), RFL,
                     L("add_succ", "a + b", "c"), L("add_succ", "b", "c"), L("add_succ", "a", "b + c"),
                     RW("ih"), RFL],
    },
    {
        "id": "add-5", "title": "Standing on theorems", "theorem": "add_right_comm",
        "binders": "(a b c : N)", "statement": "(a + b) + c = (a + c) + b",
        "learn": "No induction needed: combine theorems you've already proved.",
        "hint": "Open the brackets, swap b and c, close them again.",
        "cards": ["add_assoc", "add_comm", "induction", "rfl"],
        "solution": [L("add_assoc", "a", "b", "c"), L("add_comm", "b", "c"),
                     L("add_assoc", "a", "c", "b", rev=True), RFL],
    },
    {
        "id": "add-6", "title": "Aim carefully", "theorem": "add_left_comm",
        "binders": "(a b c : N)", "statement": "a + (b + c) = b + (a + c)",
        "learn": "add_comm can flip any +. Picking the right one is the whole proof.",
        "hint": "Move the brackets so a and b are together, flip them, move the brackets back.",
        "cards": ["add_assoc", "add_comm", "rfl"],
        "solution": [L("add_assoc", "a", "b", "c", rev=True), L("add_comm", "a", "b"),
                     L("add_assoc", "b", "a", "c"), RFL],
    },
]

_MULTIPLICATION_WORLD = [
    {
        "id": "mul-1", "title": "Times one", "theorem": "mul_one",
        "binders": "(a : N)", "statement": "a * 1 = a",
        "learn": "Multiplication has two rules too: a × 0 = 0, and a × succ b = a × b + a.",
        "hint": "1 is succ 0.",
        "cards": ["one_eq_succ_zero", "mul_zero", "mul_succ", "zero_add", "rfl"],
        "solution": [L("one_eq_succ_zero"), L("mul_succ", "a", "0"), L("mul_zero", "a"), L("zero_add", "a"), RFL],
    },
    {
        "id": "mul-2", "title": "Zero times", "theorem": "zero_mul",
        "binders": "(n : N)", "statement": "0 * n = 0",
        "learn": "0 × n isn't a rule — the rules only unfold the right-hand number. Induction again.",
        "hint": "Induction on n.",
        "cards": ["induction", "rw", "mul_zero", "mul_succ", "add_zero", "rfl"],
        "solution": [IND("n"), L("mul_zero", "0"), RFL, L("mul_succ", "0", "n"), RW("ih"), L("add_zero", "0"), RFL],
    },
    {
        "id": "mul-3", "title": "One times", "theorem": "one_mul",
        "binders": "(n : N)", "statement": "1 * n = n",
        "learn": "add_one, from the very first world, is the key step here.",
        "hint": "Induction on n. After ih, you'll have n + 1.",
        "cards": ["induction", "rw", "mul_zero", "mul_succ", "add_one", "rfl"],
        "solution": [IND("n"), L("mul_zero", "1"), RFL, L("mul_succ", "1", "n"), RW("ih"), L("add_one", "n"), RFL],
    },
    {
        "id": "mul-4", "title": "Spreading out", "theorem": "mul_add",
        "binders": "(a b c : N)", "statement": "a * (b + c) = a * b + a * c",
        "learn": "A longer induction step: unfold both sides, use ih, then fix the brackets.",
        "hint": "Induction on c. You'll need add_assoc at the end.",
        "cards": ["induction", "rw", "add_zero", "add_succ", "mul_zero", "mul_succ", "add_assoc", "rfl"],
        "solution": [IND("c"), L("add_zero", "b"), L("mul_zero", "a"), L("add_zero", "a * b"), RFL,
                     L("add_succ", "b", "c"), L("mul_succ", "a", "b + c"), RW("ih"), L("mul_succ", "a", "c"),
                     L("add_assoc", "a * b", "a * c", "a"), RFL],
    },
    {
        "id": "mul-5", "title": "One more lot", "theorem": "succ_mul",
        "binders": "(a b : N)", "statement": "succ a * b = a * b + b",
        "learn": "Sometimes the induction step needs a theorem from another world: add_right_comm.",
        "hint": "Induction on b. Unfold every succ you can, then swap the last two terms.",
        "cards": ["induction", "rw", "add_zero", "add_succ", "mul_zero", "mul_succ", "add_right_comm", "rfl"],
        "solution": [IND("b"), L("mul_zero", "succ a"), L("mul_zero", "a"), L("add_zero", "0"), RFL,
                     L("mul_succ", "succ a", "b"), RW("ih"), L("mul_succ", "a", "b"),
                     L("add_succ", "a * b + b", "a"), L("add_succ", "a * b + a", "b"),
                     L("add_right_comm", "a * b", "b", "a"), RFL],
    },
    {
        "id": "mul-6", "title": "Order doesn't matter, again", "theorem": "mul_comm",
        "binders": "(a b : N)", "statement": "a * b = b * a",
        "learn": "The same shape as add_comm — zero_mul and succ_mul play the parts zero_add and succ_add did.",
        "hint": "Induction on b.",
        "cards": ["induction", "rw", "mul_zero", "mul_succ", "zero_mul", "succ_mul", "rfl"],
        "solution": [IND("b"), L("mul_zero", "a"), L("zero_mul", "a"), RFL,
                     L("mul_succ", "a", "b"), L("succ_mul", "b", "a"), RW("ih"), RFL],
    },
    {
        "id": "mul-7", "title": "From the other side", "theorem": "add_mul",
        "binders": "(a b c : N)", "statement": "(a + b) * c = a * c + b * c",
        "learn": "Don't prove it again — turn it into something you've already proved.",
        "hint": "Flip the product so mul_add applies, then flip the pieces back.",
        "cards": ["mul_comm", "mul_add", "induction", "rfl"],
        "solution": [L("mul_comm", "a + b", "c"), L("mul_add", "c", "a", "b"), L("mul_comm", "c", "a"),
                     L("mul_comm", "c", "b"), RFL],
    },
    {
        "id": "mul-8", "title": "Last law", "theorem": "mul_assoc",
        "binders": "(a b c : N)", "statement": "(a * b) * c = a * (b * c)",
        "learn": "With mul_add in hand, the brackets of × fall to one induction.",
        "hint": "Induction on c. mul_add finishes the second goal.",
        "cards": ["induction", "rw", "mul_zero", "mul_succ", "mul_add", "rfl"],
        "solution": [IND("c"), L("mul_zero", "a * b"), L("mul_zero", "b"), L("mul_zero", "a"), RFL,
                     L("mul_succ", "a * b", "c"), RW("ih"), L("mul_succ", "b", "c"),
                     L("mul_add", "a", "b * c", "b"), RFL],
    },
]

_WORLDS = [
    ("Rules World", _RULES_WORLD),
    ("Addition World", _ADDITION_WORLD),
    ("Multiplication World", _MULTIPLICATION_WORLD),
]

# ---------- flatten, number, and build the library ----------

_ALL = [(world, i, lvl, len(lvls)) for world, lvls in _WORLDS for i, lvl in enumerate(lvls)]
LEVELS = {}
THEOREMS = {}  # name -> {binders, statement, world, position}
for _k, (_world, _i, _lvl, _total) in enumerate(_ALL):
    _next = _ALL[_k + 1] if _k + 1 < len(_ALL) else None
    LEVELS[_lvl["id"]] = {
        **_lvl,
        "world": _world,
        "number": _i + 1,
        "total": _total,
        "position": _k,
        "prev": _ALL[_k - 1][2]["id"] if _k > 0 else None,
        "next": _next[2]["id"] if _next else None,
        "world_end": _next is None or _next[0] != _world,
    }
    if _lvl["theorem"]:
        THEOREMS[_lvl["theorem"]] = {"binders": _lvl["binders"], "statement": _lvl["statement"],
                                     "position": _k, "world": _world}

FIRST = _ALL[0][2]["id"]


def binder_names(binders):
    """Names of the number variables in a binder string: "(a b : N)" -> [a, b]."""
    return [n for group in re.findall(r"\(([^:()]+):\s*N\s*\)", binders) for n in group.split()]


def lemma_info(name, level):
    """The rule or earlier theorem `name` as the client needs it, or None if
    this level can't use it (unknown, or not proved yet)."""
    if name in RULES:
        r = RULES[name]
        return {"id": name, "kind": "rule", "vars": binder_names(r["binders"]),
                "statement": r["statement"], "text": r["text"]}
    t = THEOREMS.get(name)
    if t and t["position"] < level["position"]:
        return {"id": name, "kind": "theorem", "vars": binder_names(t["binders"]),
                "statement": t["statement"], "text": f"You proved this in {t['world']}."}
    return None
