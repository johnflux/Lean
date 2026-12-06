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

TACTICS = {"rfl", "rw", "exact", "symm", "induction", "intro"}


def INTRO(*names):
    return {"card": "intro", "names": list(names)}


def S(card, option=0):
    """Play a scripted card (one whose Lean the level wrote), picking an option."""
    return {"card": card, "option": option}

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

# ---------- laws: the first worlds' cards, on Lean's own ℕ ----------
# Swap World and Laws World (base "nat") use ordinary whole numbers, with
# the laws from school as cards (lean/Laws.lean). `rfl` works out plain
# arithmetic there (3 + 3 = 6), never algebra.

LAWS = {
    "add_comm": {"binders": "(a b : ℕ)", "statement": "a + b = b + a",
                 "text": "Order doesn't matter when you add."},
    "add_assoc": {"binders": "(a b c : ℕ)", "statement": "(a + b) + c = a + (b + c)",
                  "text": "When you add three things, the brackets don't matter."},
    "mul_comm": {"binders": "(a b : ℕ)", "statement": "a * b = b * a",
                 "text": "Order doesn't matter when you multiply."},
    "mul_assoc": {"binders": "(a b c : ℕ)", "statement": "(a * b) * c = a * (b * c)",
                  "text": "When you multiply three things, the brackets don't matter."},
    "mul_add": {"binders": "(a b c : ℕ)", "statement": "a * (b + c) = a * b + a * c",
                "text": "Multiply out a bracket: each piece inside gets multiplied."},
    "add_mul": {"binders": "(a b c : ℕ)", "statement": "(a + b) * c = a * c + b * c",
                "text": "Multiply out a bracket on the left."},
    "two_mul": {"binders": "(a : ℕ)", "statement": "2 * a = a + a",
                "text": "Twice something is that thing, added to itself."},
    "add_zero": {"binders": "(a : ℕ)", "statement": "a + 0 = a",
                 "text": "Adding 0 changes nothing."},
    "add_succ": {"binders": "(a b : ℕ)", "statement": "a + (b + 1) = (a + b) + 1",
                 "text": "Adding one more gives one more."},
    "zero_add": {"binders": "(a : ℕ)", "statement": "0 + a = a",
                 "text": "Adding to 0 gives the same thing."},
    "succ_add": {"binders": "(a b : ℕ)", "statement": "(a + 1) + b = (a + b) + 1",
                 "text": "Adding one first or last, it's the same."},
    "one_eq": {"binders": "", "statement": "1 = 0 + 1", "text": "1 is one more than 0."},
    "two_eq": {"binders": "", "statement": "2 = 1 + 1", "text": "2 is one more than 1."},
    "three_eq": {"binders": "", "statement": "3 = 2 + 1", "text": "3 is one more than 2."},
    "four_eq": {"binders": "", "statement": "4 = 3 + 1", "text": "4 is one more than 3."},
    "succ_mul": {"binders": "(a b : ℕ)", "statement": "(a + 1) * b = a * b + b",
                 "text": "One more lot of b is b more."},
    "one_mul": {"binders": "(a : ℕ)", "statement": "1 * a = a", "text": "One lot of a is a."},
    "sq": {"binders": "(a : ℕ)", "statement": "a ^ 2 = a * a", "text": "Squaring is multiplying by itself."},
}

# ---------- worlds ----------

NAT = {"base": "nat"}


def base(level):
    """What a level's numbers are: "nat" (Lean's own ℕ, with the laws as
    cards: lean/Laws.lean), "mathlib" (the reals), or "peano" (the game's own
    N, from 0 and succ: lean/Prelude.lean). Theorems carry over only between
    levels on the same numbers."""
    return level.get("base") or ("mathlib" if level.get("mathlib") else "peano")

_SWAP_WORLD = [
    {
        **NAT, "id": "swap-2", "title": "Swap", "theorem": None,
        "binders": "(x : ℕ) (h : x = 3)", "statement": "x + x = 6",
        "learn": "rw swaps something for what a fact says it equals.",
        "hint": "h says x is 3. Swap every x for 3, then rfl does the sum.",
        "cards": ["rw", "rfl"],
        "solution": [RW("h"), RFL],
    },
    {
        **NAT, "id": "swap-3", "title": "One at a time", "theorem": None,
        "binders": "(x y : ℕ) (h1 : y = x + 1) (h2 : x = 4)", "statement": "y = 5",
        "learn": "You can only swap what's in the goal: one swap can make the next one possible.",
        "hint": "There's no x in the goal yet. Get rid of y first.",
        "cards": ["rw", "rfl"],
        "solution": [RW("h1"), RW("h2"), RFL],
    },
    {
        **NAT, "id": "swap-4", "title": "A whole chunk", "theorem": None,
        "binders": "(a b c : ℕ) (h1 : a + b = 10) (h2 : c = a + b)", "statement": "c + c = 20",
        "learn": "You never find out what a and b are, and you don't need to: a + b swaps as one piece.",
        "hint": "Swap c for a + b, then swap a + b for 10.",
        "cards": ["rw", "rfl"],
        "solution": [RW("h2"), RW("h1"), RFL],
    },
    {
        **NAT, "id": "swap-5", "title": "The other way", "theorem": None,
        "binders": "(a b c : ℕ) (h1 : c = a + b) (h2 : c = 7)", "statement": "c + (a + b) = 14",
        "learn": "A fact works both ways round: c = a + b also lets you swap a + b for c.",
        "hint": "You know what c is, but not a + b. Use h1 backwards, so both pieces are c.",
        "cards": ["rw", "rfl"],
        "solution": [RW("h1", True), RW("h2"), RFL],
    },
    {
        **NAT, "id": "swap-6", "title": "Already known", "theorem": None,
        "binders": "(a b c d : ℕ) (h1 : a = b + c) (h2 : b + c = d * d)", "statement": "a = d * d",
        "learn": "exact finishes when the goal is exactly one of your facts.",
        "hint": "One swap turns the goal into h2.",
        "cards": ["rw", "exact", "rfl"],
        "solution": [RW("h1"), EXACT("h2")],
    },
    {
        **NAT, "id": "swap-7", "title": "Into a fact", "theorem": None,
        "binders": "(x y : ℕ) (h1 : x + y = 10) (h2 : y = 3)", "statement": "x + 3 = 10",
        "learn": "You don't know x, so you can't work it out. Make the goal look like a fact instead.",
        "hint": "The goal is h1 with a 3 where h1 has a y. Use h2 backwards.",
        "cards": ["rw", "exact", "rfl"],
        "solution": [RW("h2", True), EXACT("h1")],
    },
    {
        **NAT, "id": "swap-8", "title": "Detective", "theorem": None,
        "binders": "(x y z : ℕ) (h1 : x + y = z) (h2 : z = 2 * y) (h3 : y = 5)", "statement": "x + 5 = 10",
        "learn": "Everything at once: backwards, a whole chunk, and one at a time.",
        "hint": "Nothing fits the goal as it is, except one fact used backwards.",
        "cards": ["rw", "exact", "rfl"],
        "solution": [RW("h3", True), RW("h1"), RW("h2"), RW("h3"), RFL],
    },
]

_LAWS_WORLD = [
    {
        # Three goals at once (the opening splits the ∧), and a strict rfl:
        # it won't work out 1 + 1 = 2 by itself. The leap: from one number
        # (1 + 1 = 2) to every number (0 + a = a, by induction).
        **NAT, "id": "laws-start", "title": "Rules of numbers", "theorem": None,
        "binders": "(a b : ℕ)", "statement": "1 + 1 = 2 ∧ 0 + a = a ∧ a + 1 + b = a + b + 1",
        "opening": "refine ⟨?one_plus_one, ?zero_add, ?succ_add⟩", "strict": True,
        "learn": "Numbers are counting: each is one more than the last. Induction proves something for every number.",
        "hint": "1 + 1 = 2: what is 2? The others: induction, then add_zero or add_succ until ih fits.",
        "cards": ["one_eq", "two_eq", "add_zero", "add_succ", "induction", "rw", "rfl"],
        "solution": [L("two_eq"), RFL,
                     IND("a"), L("add_zero", "0"), RFL, L("add_succ", "0", "a"), RW("ih"), RFL,
                     IND("b"), L("add_zero", "a"), L("add_zero", "a + 1"), RFL,
                     L("add_succ", "a + 1", "b"), L("add_succ", "a", "b"), RW("ih"), RFL],
    },
    {
        **NAT, "id": "laws-comm", "title": "Commutativity", "theorem": None,
        "binders": "(a b : ℕ)", "statement": "a + b = b + a",
        "learn": "Induction proves something for every number: for 0, then for b + 1 if it's true for b.",
        "hint": "Induction on b. Base case: add_zero, then zero_add. Step: add_succ, then succ_add, then ih.",
        "cards": ["induction", "add_zero", "zero_add", "add_succ", "succ_add", "rw", "rfl"],
        "solution": [IND("b"), L("add_zero", "a"), L("zero_add", "a"), RFL,
                     L("add_succ", "a", "b"), L("succ_add", "b", "a"), RW("ih"), RFL],
    },
    {
        # (a bonus level: optional, a branch off Commutativity)
        **NAT, "id": "laws-sub-comm", "title": "Subtraction turned round", "theorem": None, "bonus": True,
        "binders": "", "statement": "∃ a b : ℕ, a - b ≠ b - a",
        "learn": "To show a law fails, one counterexample is enough.",
        "hint": "Work out both sides for each choice before you check it.",
        "cards": ["try_nums", "check"],
        "scripts": {
            "try_nums": {"name": "use", "title": "Try numbers", "art": "∃ a b", "kind": "power",
                         "pickTitle": "Which numbers?", "text": "Pick the numbers to test.",
                         "when": {"goal": "^∃"}, "reuse": True, "flies": True,
                         "help": "Says which a and b show it: the goal becomes the statement for those numbers.",
                         "options": [{"label": "a = 4, b = 4", "tactic": "refine ⟨4, 4, ?_⟩"},
                                     {"label": "a = 7, b = 3", "tactic": "refine ⟨7, 3, ?_⟩"},
                                     {"label": "a = 0, b = 0", "tactic": "refine ⟨0, 0, ?_⟩"},
                                     {"label": "a = 2, b = 5", "tactic": "refine ⟨2, 5, ?_⟩"}]},
            "check": {"name": "decide", "title": "Work it out", "art": "7 − 3 = 4", "kind": "finish",
                      "text": "Work out both sides, with numbers.", "when": {"goal": "≠"}, "reuse": True,
                      "help": "Works out a statement about plain numbers, and finishes if it's true.",
                      "options": [{"label": "work it out", "tactic": "decide"}]},
        },
        "solution": [S("try_nums", 1), S("check")],
    },
    {
        **NAT, "id": "laws-assoc", "title": "Associativity", "theorem": None,
        "binders": "(a b c : ℕ)", "statement": "a + b + c = a + (b + c)",
        "learn": "Induction proves something for every number: for 0, then for c + 1 if it's true for c.",
        "hint": "Induction on c. Base case: add_zero twice. Step: add_succ until the + 1s are outside, then ih.",
        "cards": ["induction", "add_zero", "add_succ", "rw", "rfl"],
        "solution": [IND("c"), L("add_zero", "a + b"), L("add_zero", "b"), RFL,
                     L("add_succ", "a + b", "c"), L("add_succ", "b", "c"), L("add_succ", "a", "b + c"), RW("ih"), RFL],
    },
    {
        # (a bonus level: optional, a branch off Associativity)
        **NAT, "id": "laws-sub", "title": "Not subtraction", "theorem": None, "bonus": True,
        "binders": "", "statement": "∃ a b c : ℕ, a - b - c ≠ a - (b - c)",
        "learn": "To show a law fails, one counterexample is enough.",
        "hint": "Work out both sides for each choice before you check it. Watch out for 0.",
        "cards": ["try_nums", "check"],
        "scripts": {
            "try_nums": {"name": "use", "title": "Try numbers", "art": "∃ a b c", "kind": "power",
                         "pickTitle": "Which numbers?", "text": "Pick the numbers to test.",
                         "when": {"goal": "^∃"}, "reuse": True, "flies": True,
                         "help": "Says which a, b and c show it: the goal becomes the statement for those numbers.",
                         "options": [{"label": "a = 9, b = 4, c = 0", "tactic": "refine ⟨9, 4, 0, ?_⟩"},
                                     {"label": "a = 1, b = 3, c = 1", "tactic": "refine ⟨1, 3, 1, ?_⟩"},
                                     {"label": "a = 9, b = 0, c = 4", "tactic": "refine ⟨9, 0, 4, ?_⟩"},
                                     {"label": "a = 9, b = 4, c = 1", "tactic": "refine ⟨9, 4, 1, ?_⟩"}]},
            "check": {"name": "decide", "title": "Work it out", "art": "9 − 4 = 5", "kind": "finish",
                      "text": "Work out both sides, with numbers.", "when": {"goal": "≠"}, "reuse": True,
                      "help": "Works out a statement about plain numbers, and finishes if it's true.",
                      "options": [{"label": "work it out", "tactic": "decide"}]},
        },
        "solution": [S("try_nums", 3), S("check")],
    },
    {
        # (a bonus level: optional, a branch off Associativity)
        **NAT, "id": "laws-1", "title": "Back to front", "theorem": None, "bonus": True,
        "binders": "(a b c : ℕ)", "statement": "a + b + c = c + b + a",
        "learn": "A law's letters can stand for whole sums.",
        "hint": "Turn the whole left side round: it's (a + b) + c.",
        "cards": ["add_comm", "add_assoc", "rfl"],
        "solution": [L("add_comm", "a + b", "c"), L("add_comm", "a", "b"), L("add_assoc", "c", "b", "a", rev=True), RFL],
    },
    {
        # Multiplication meets addition: 3 lots of a, unfolded one lot at a time.
        **NAT, "id": "laws-mul", "title": "Repeated addition", "theorem": None,
        "binders": "(a : ℕ)", "statement": "2 * a = a + a ∧ 3 * a = a + a + a",
        "opening": "refine ⟨?two_lots, ?three_lots⟩", "strict": True,
        "learn": "Multiplying is repeated adding: one more lot of b is b more.",
        "hint": "Write the number as one more, then succ_mul takes off a lot. Again, until one_mul.",
        "cards": ["three_eq", "two_eq", "succ_mul", "one_mul", "add_comm", "rfl"],
        "solution": [L("two_eq"), L("succ_mul", "1", "a"), L("one_mul", "a"), RFL,
                     L("three_eq"), L("succ_mul", "2", "a"), L("two_eq"), L("succ_mul", "1", "a"), L("one_mul", "a"), RFL],
    },
    {
        **NAT, "id": "laws-5", "title": "Distributivity", "theorem": None,
        "binders": "(x : ℕ)", "statement": "3 * (x + 2) = 3 * x + 6",
        "learn": "Distributivity: multiplying a sum multiplies each piece. rfl does plain sums, like 3 × 2.",
        "hint": "Multiply out the bracket.",
        "cards": ["mul_add", "mul_comm", "add_comm", "rfl"],
        "solution": [L("mul_add", "3", "x", "2"), RFL],
    },
    {
        # (a bonus level: optional, a branch off Distributivity)
        **NAT, "id": "laws-factor", "title": "Factor it", "theorem": None, "bonus": True,
        "binders": "(a b : ℕ)", "statement": "7 * a + 7 * b = 7 * (a + b)",
        "learn": "A law works both ways: read backwards, mul_add puts a bracket back.",
        "hint": "mul_add, the other way round.",
        "cards": ["mul_add", "mul_comm", "add_comm", "rfl"],
        "solution": [L("mul_add", "7", "a", "b", rev=True), RFL],
    },
    {
        # The reveal: R is things we know nothing about but the laws (Laws.lean).
        **NAT, "id": "laws-ring", "title": "Not numbers", "theorem": None,
        "binders": "(a b c : R)", "statement": "(a + b) * c = a * c + b * c",
        "learn": "The laws don't care what the things are: the same cards work on anything that obeys them.",
        "hint": "Turn the product round, multiply out, turn the pieces back.",
        "cards": ["mul_add", "mul_comm", "add_comm", "rfl"],
        "solution": [L("mul_comm", "a + b", "c"), L("mul_add", "c", "a", "b"), L("mul_comm", "c", "a"),
                     L("mul_comm", "c", "b"), RFL],
    },
    {
        # The boss: every law at once. Shuffle does the dull reordering.
        **NAT, "id": "laws-sq", "title": "The square", "theorem": "add_sq",
        "binders": "(a b : R)", "statement": "(a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b",
        "learn": "A real proof: expand both sides with the laws, then shuffle.",
        "hint": "sq turns a square into a product. Multiply everything out on both sides — two_mul for the 2 — then Shuffle.",
        "cards": ["sq", "mul_add", "add_mul", "two_mul", "mul_comm", "add_comm", "add_assoc", "shuffle", "rfl"],
        "scripts": {"shuffle": {"name": "ac_rfl", "title": "Shuffle", "art": "a+b ≡ b+a", "kind": "finish",
                      "text": "Finish if both sides are the same, in any order.", "reuse": True,
                      "help": "Finishes the goal if its two sides are the same up to order and brackets: "
                              "a × b + c = c + b × a counts. It does no multiplying out for you.",
                      "options": [{"label": "shuffle", "tactic": "ac_rfl"}]}},
        "solution": [L("sq", "a + b"), L("mul_add", "a + b", "a", "b"), L("add_mul", "a", "b", "a"),
                     L("add_mul", "a", "b", "b"), L("sq", "a"), L("sq", "b"), L("two_mul", "a"),
                     L("add_mul", "a", "a", "b"), S("shuffle")],
    },
    {
        # The payoff: dual numbers. ε isn't 0, but ε² is.
        **NAT, "id": "laws-eps", "title": "A strange number", "theorem": None,
        "binders": "(a ε : R) (hε : ε ^ 2 = 0) (hne : ε ≠ 0)", "statement": "(a + ε) ^ 2 = a ^ 2 + 2 * a * ε",
        "learn": "A theorem you proved is a card: add_sq works on anything that obeys the laws — even ε.",
        "hint": "add_sq, then the fact about ε.",
        "cards": ["add_sq", "sq", "mul_add", "add_mul", "add_zero", "rw", "rfl"],
        "solution": [L("add_sq", "a", "ε"), RW("hε"), L("add_zero", "a ^ 2"), RFL],
    },
]

_COUNTING_WORLD = [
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
        "id": "two-plus-two", "title": "Two and two", "theorem": None,
        "binders": "", "statement": "succ (succ 0) + succ (succ 0) = succ (succ (succ (succ 0)))",
        "learn": "The second rule of addition: a + succ b = succ (a + b). With both rules, any sum works out.",
        "hint": "Use add_succ to move a succ out of the second number, until it's 0.",
        "cards": ["add_succ", "add_zero", "rfl"],
        "solution": [L("add_succ", "succ (succ 0)", "succ 0"), L("add_succ", "succ (succ 0)", "0"),
                     L("add_zero", "succ (succ 0)"), RFL],
    },
    {
        "id": "rules-8", "title": "One more", "theorem": "add_one",
        "binders": "(a : N)", "statement": "a + 1 = succ a",
        "learn": "Adding 1 gives the next number. Prove it and it becomes your own card.",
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

# ---------- Mathlib worlds: real numbers ----------
# Cards here are mostly *scripted*: the level writes their Lean, and the
# player picks which option to play. Shared ones live in SCRIPTS.

SCRIPTS = {
    "unfold": {"name": "unfold", "title": "Look inside", "art": "lim → ∀ε ∃N", "kind": "mirror",
               "text": "Spell out what lim means.",
               "when": {"any": "TendsTo"}, "reuse": True,
               "help": "lim aₙ = t is shorthand. Spelled out, it says: however small a distance ε you pick, "
                       "there's a point N in the sequence after which every term aₙ is within ε of t. "
                       "As a game: someone challenges you with an ε > 0, and you have to answer with an N that works.",
               "options": [{"label": "unfold TendsTo",
                            # beta_reduce: show a n + b n, not (fun n => a n + b n) n
                            "tactic": "(unfold TendsTo at *; beta_reduce at *)"}]},
    "linarith": {"name": "linarith", "title": "Add up", "art": "a < b, b < c ⊢ a < c", "kind": "finish",
                 "text": "Finish an inequality that follows from your assumptions by adding them up.",
                 "reuse": True,
                 "help": "Finishes a goal like x + y < 5 when it follows from your assumptions by adding them up "
                         "(and multiplying by positive numbers): x < 3 and y < 2 give x + y < 5.",
                 "options": [{"label": "linarith", "tactic": "linarith"}]},
    "simp": {"name": "simp", "title": "Tidy", "art": "|c − c| → 0", "kind": "mirror",
             "text": "Simplify the goal: cancel, tidy, evaluate.",
             "reuse": True,
             "help": "Tidies the goal with standard steps: c − c becomes 0, |0| becomes 0, and so on.",
             "options": [{"label": "simp", "tactic": "simp"}]},
}

_LIMITS_WORLD = [
    {
        "id": "lim-1", "title": "Adding up", "theorem": None, "mathlib": True,
        "binders": "(x y : ℝ) (h1 : x < 3) (h2 : y < 2)", "statement": "x + y < 5",
        "learn": "Welcome to the real numbers. linarith finishes any inequality that follows from your assumptions by adding them up.",
        "hint": "x < 3 and y < 2, so…",
        "cards": ["linarith"],
        "solution": [S("linarith")],
    },
    {
        "id": "lim-2", "title": "The ε–N game", "theorem": "tendsTo_const", "mathlib": True,
        "binders": "(c : ℝ)", "statement": "TendsTo (fun _ => c) c",
        "learn": "A limit is a game: your opponent names any ε > 0, and you must name an N after which every term is within ε. For a constant sequence, any N wins.",
        "hint": "Look inside, take the ε you're given, pick an N, take any n ≥ N.",
        "cards": ["unfold", "intro", "use_N", "simp", "exact"],
        "scripts": {
            "use_N": {"name": "use", "title": "Pick N", "art": "∃ N", "kind": "swap", "pickTitle": "Which N?",
                      "text": "Name the N that wins.",
                      "options": [{"label": "N = 0", "tactic": "use 0"},
                                  {"label": "N = 1000", "tactic": "use 1000"}]},
        },
        "solution": [S("unfold"), INTRO("ε", "hε"), S("use_N", 0), INTRO("n", "hn"), S("simp"), EXACT("hε")],
    },
    {
        "id": "lim-3", "title": "A promise", "theorem": "tendsTo_add_const", "mathlib": True,
        "binders": "(a : ℕ → ℝ) (t c : ℝ) (h : TendsTo a t)", "statement": "TendsTo (fun n => a n + c) (t + c)",
        "learn": "A limit you already know is a promise: hand it an ε > 0, and it hands back an N.",
        "hint": "Use the same ε for h that you were given. Then + c and − c cancel.",
        "cards": ["unfold", "intro", "ask_h", "use_N", "cancel", "apply_hN"],
        "scripts": {
            "ask_h": {"name": "obtain", "title": "Ask h", "art": "ε ↦ N", "kind": "swap", "pickTitle": "Ask h with which ε?",
                      "text": "A limit you know is a promise: for any ε > 0, there's an N after which every term stays within ε.",
                      "options": [{"label": "h with ε", "tactic": "obtain ⟨N, hN⟩ := h ε hε"}]},
            "use_N": {"name": "use", "title": "Pick N", "art": "∃ N", "kind": "swap", "pickTitle": "Which N?",
                      "text": "Name the N that wins.",
                      "options": [{"label": "N = 0", "tactic": "use 0"}, {"label": "N = h's N", "tactic": "use N"}]},
            "cancel": {"name": "rw", "title": "Cancel", "art": "(x + c) − (y + c) = x − y", "kind": "theorem",
                       "text": "Adding c to both, then subtracting, changes nothing.",
                       "options": [{"label": "(x + c) − (y + c) → x − y", "tactic": "rw [add_sub_add_right_eq_sub]"}]},
            "apply_hN": {"name": "exact", "title": "Use hN", "art": "hN n hn", "kind": "finish",
                         "text": "What's true for every n ≥ N is true for any particular n ≥ N.",
                         "options": [{"label": "hN at n", "tactic": "exact hN n hn"}]},
        },
        "solution": [S("unfold"), INTRO("ε", "hε"), S("ask_h"), S("use_N", 1), INTRO("n", "hn"),
                     S("cancel"), S("apply_hN")],
    },
    {
        "id": "lim-4", "title": "1/n → 0", "theorem": "tendsTo_one_div", "mathlib": True,
        "binders": "", "statement": "TendsTo (fun n => 1 / (n : ℝ)) 0",
        "learn": "Archimedes: whatever real number you name, some whole number is bigger. Make N bigger than 1/ε.",
        "hint": "Get an N past 1/ε and use it. Then: drop the absolute value, show n > 0, clear the fractions.",
        "cards": ["unfold", "intro", "archimedes", "use_N", "drop_abs", "to_real", "n_pos", "clear_fractions", "nlinarith"],
        "scripts": {
            "archimedes": {"name": "exists_nat_gt", "title": "Archimedes", "art": "∀ x ∃ N > x", "kind": "theorem",
                           "pickTitle": "A whole number bigger than…",
                           "text": "Some whole number is bigger than any real number.",
                           "options": [{"label": "N > ε", "tactic": "obtain ⟨N, hN⟩ := exists_nat_gt ε"},
                                       {"label": "N > 1/ε", "tactic": "obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)"}]},
            "use_N": {"name": "use", "title": "Pick N", "art": "∃ N", "kind": "swap", "pickTitle": "Which N?",
                      "text": "Name the N that wins.",
                      "options": [{"label": "N = Archimedes' N", "tactic": "use N"}]},
            "drop_abs": {"name": "abs_of_nonneg", "title": "Drop |…|", "art": "|x| = x if x ≥ 0", "kind": "theorem",
                         "text": "If x ≥ 0, then |x| is just x.",
                         "options": [{"label": "|1/n − 0| → 1/n",
                                      "tactic": "rw [sub_zero, abs_of_nonneg (by positivity)]"}]},
            "to_real": {"name": "exact_mod_cast", "title": "Make it real", "art": "n ≥ N in ℕ ⇒ in ℝ", "kind": "theorem",
                        "text": "Whatever is true of whole numbers stays true when you see them as real numbers.",
                        "options": [{"label": "N ≤ n as reals", "tactic": "have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn"}]},
            "n_pos": {"name": "linarith", "title": "Chain", "art": "a < b ≤ c ⇒ a < c", "kind": "finish",
                      "text": "If a < b and b ≤ c, then a < c.",
                      "options": [{"label": "n > 0",
                                   "tactic": "have hpos : (0 : ℝ) < n := by have := one_div_pos.mpr hε; linarith"}]},
            "clear_fractions": {"name": "div_lt_iff₀", "title": "Clear fractions", "art": "a / b < c ⇔ a < c × b", "kind": "theorem",
                                "pickTitle": "Clear which fraction?",
                                "text": "Multiply out a fraction with a positive bottom.",
                                "options": [{"label": "in the goal (needs n > 0)", "tactic": "rw [div_lt_iff₀ hpos]"},
                                            {"label": "in hN", "tactic": "rw [div_lt_iff₀ hε] at hN"}]},
            "nlinarith": {"name": "nlinarith", "title": "Multiply up", "art": "a < b, c ≥ 0 ⊢ ac ≤ bc", "kind": "finish",
                          "text": "Like linarith, but may also multiply assumptions together.",
                          "options": [{"label": "nlinarith", "tactic": "nlinarith"}]},
        },
        "solution": [S("unfold"), INTRO("ε", "hε"), S("archimedes", 1), S("use_N"), INTRO("n", "hn"),
                     S("drop_abs"), S("to_real"), S("n_pos"), S("clear_fractions", 0), S("clear_fractions", 1),
                     S("nlinarith")],
    },
    {
        "id": "lim-5", "title": "Half each", "theorem": "tendsTo_add", "mathlib": True,
        "binders": "(a b : ℕ → ℝ) (s t : ℝ) (ha : TendsTo a s) (hb : TendsTo b t)",
        "statement": "TendsTo (fun n => a n + b n) (s + t)",
        "learn": "To get the sum within ε, get each part within ε/2 — and wait until both have settled down.",
        "hint": "Ask each limit for ε/2. Which N is late enough for both?",
        "cards": ["unfold", "intro", "ask_ha", "ask_hb", "use_N", "at_n", "split", "triangle", "linarith"],
        "scripts": {
            "ask_ha": {"name": "obtain", "title": "Ask ha", "art": "ε ↦ N₁", "kind": "swap", "pickTitle": "Ask ha with which ε?",
                       "text": "A limit you know is a promise: for any ε > 0, there's an N after which every term stays within ε.",
                       "options": [{"label": "ha with ε", "tactic": "obtain ⟨N₁, h₁⟩ := ha ε hε"},
                                   {"label": "ha with ε/2", "tactic": "obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by positivity)"}]},
            "ask_hb": {"name": "obtain", "title": "Ask hb", "art": "ε ↦ N₂", "kind": "swap", "pickTitle": "Ask hb with which ε?",
                       "text": "A limit you know is a promise: for any ε > 0, there's an N after which every term stays within ε.",
                       "options": [{"label": "hb with ε", "tactic": "obtain ⟨N₂, h₂⟩ := hb ε hε"},
                                   {"label": "hb with ε/2", "tactic": "obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by positivity)"}]},
            "use_N": {"name": "use", "title": "Pick N", "art": "∃ N", "kind": "swap", "pickTitle": "Which N?",
                      "text": "Name the N that wins.",
                      "options": [{"label": "N = N₁", "tactic": "use N₁"}, {"label": "N = N₂", "tactic": "use N₂"},
                                  {"label": "N = max N₁ N₂", "tactic": "use max N₁ N₂"}]},
            "at_n": {"name": "have", "title": "At n", "art": "h₁ n, h₂ n", "kind": "swap", "pickTitle": "Apply which promise to n?",
                     "text": "What's true for every n ≥ N is true for any particular n that's late enough.",
                     "options": [{"label": "h₁ at n", "tactic": "have k₁ := h₁ n (by omega)"},
                                 {"label": "h₂ at n", "tactic": "have k₂ := h₂ n (by omega)"}]},
            "split": {"name": "ring", "title": "Split", "art": "(a+b) − (s+t) = (a−s) + (b−t)", "kind": "theorem",
                      "text": "A difference of sums regroups into a difference for each part.",
                      "options": [{"label": "(a n + b n) − (s + t) → (a n − s) + (b n − t)",
                                   "tactic": "rw [show a n + b n - (s + t) = (a n - s) + (b n - t) by ring]"}]},
            "triangle": {"name": "abs_add_le", "title": "Triangle", "art": "|x + y| ≤ |x| + |y|", "kind": "theorem",
                         "text": "The size of a sum is at most the sum of the sizes.",
                         "options": [{"label": "|(a n − s) + (b n − t)| ≤ |a n − s| + |b n − t|",
                                      "tactic": "have tri := abs_add_le (a n - s) (b n - t)"}]},
        },
        "solution": [S("unfold"), INTRO("ε", "hε"), S("ask_ha", 1), S("ask_hb", 1), S("use_N", 2), INTRO("n", "hn"),
                     S("at_n", 0), S("at_n", 1), S("split"), S("triangle"), S("linarith")],
    },
]

# Plain-language explanations for the Limits World's cards, shown when you
# pick one up, and how each card behaves in the hand.
_LIMIT_HELP = {
    "use_N": "The goal says ∃ N, … (\"there is some N such that …\"). You prove that by naming one. "
             "Pick a value: the goal then asks you to show that your N really works.",
    "ask_h": "h is a limit you already know, and a limit is a promise: give it any ε > 0 and it hands back an N "
             "after which the sequence is within ε of its limit. Ask it, and its N and its promise (hN) join You.",
    "ask_ha": "ha is a limit you already know: give it any ε > 0 and it hands back an N₁ after which aₙ is within "
              "that ε of s. Which ε do you ask it for?",
    "ask_hb": "hb is a limit you already know: give it any ε > 0 and it hands back an N₂ after which bₙ is within "
              "that ε of t. Which ε do you ask it for?",
    "cancel": "(x + c) − (y + c) is just x − y: adding c to both and then subtracting changes nothing.",
    "apply_hN": "hN promises that every n from N onwards is close enough. Your n is one of those, so the promise "
                "covers it — and that's exactly the goal.",
    "archimedes": "However big a real number is, some whole number is bigger. You want N so large that 1/N is "
                  "smaller than ε. Which number should N beat?",
    "drop_abs": "|x| is the size of x, ignoring its sign. 1/n − 0 is never negative, so its size is just 1/n.",
    "to_real": "hn says n ≥ N for whole numbers. The goal is about real numbers, so say the same thing there.",
    "n_pos": "1/n only behaves when n > 0. And it is: 1/ε is positive, N is bigger than 1/ε, and n is at least N.",
    "clear_fractions": "a/b < c is the same as a < c × b when b is positive — multiply both sides by b. "
                       "Do it to each fraction.",
    "nlinarith": "Like linarith, but it may also multiply assumptions together — enough to get 1 < ε × n from "
                 "1 < N × ε and N ≤ n.",
    "at_n": "h₁ promises aₙ is within ε/2 of s for every n ≥ N₁ (and h₂ the same for b, from N₂). "
            "Apply a promise to your n — it only works if your n is late enough.",
    "split": "(aₙ + bₙ) − (s + t) is the same as (aₙ − s) + (bₙ − t): a's error plus b's error.",
    "triangle": "The size of a sum is at most the sum of the sizes: |x + y| ≤ |x| + |y|. "
                "So the total error is at most a's error plus b's.",
}
for _lvl in _LIMITS_WORLD:
    for _id, _card in _lvl.get("scripts", {}).items():
        _card.setdefault("help", _LIMIT_HELP.get(_id))
        if _id == "use_N" or _id.startswith("ask_"):
            _card["kind"] = "power"  # ∀/∃ cards share intro's colour
        if _id == "use_N":
            _card["when"] = {"goal": "^∃"}
            _card["flies"] = True  # the chosen N drops into the goal
        if _id in ("at_n", "clear_fractions"):
            _card["once"] = "option"
        if _id == "nlinarith":
            _card["reuse"] = True

_WORLDS = [
    ("Laws World", _LAWS_WORLD),
    ("Swap World", _SWAP_WORLD),
    ("Counting World", _COUNTING_WORLD),
    ("Addition World", _ADDITION_WORLD),
    ("Multiplication World", _MULTIPLICATION_WORLD),
    ("Limits World", _LIMITS_WORLD),
]

# What each world is about, for the map.
WORLD_BLURBS = {
    "Swap World": "If x = 3, what's x + x? Swap things for what they equal until both sides match.",
    "Laws World": "Where the laws of arithmetic come from, where they break, and what else obeys them: from 1 + 1 = 2 to (a + b)², and a strange number whose square is 0.",
    "Counting World": "Forget everything. Numbers are built from 0 and \"the next one\", and + has two rules.",
    "Addition World": "Induction. Prove that order and brackets don't matter for +.",
    "Multiplication World": "The rules of ×, and the laws of arithmetic you've always taken for granted.",
    "Limits World": "Real numbers. What it means for a sequence to tend to a limit — and proving that it does.",
}


def world_map():
    """Every world and its levels, in order: what the map page shows."""
    return [{"world": w, "blurb": WORLD_BLURBS.get(w, ""),
             "levels": [{**{k: LEVELS[l["id"]][k] for k in ("id", "number", "title", "theorem", "learn")},
                         **({"bonus": True} if l.get("bonus") else {})} for l in lvls]}
            for w, lvls in _WORLDS]

# ---------- flatten, number, and build the library ----------

# A bonus level ("bonus": True) is optional: a branch off the level just
# before it in its world (its "parent"). It has no number of its own (it
# shares its parent's), isn't counted in the world's total, and Next skips
# it: the parent's Next goes on along the main path, and the bonus level's
# Next rejoins it. The parent offers it as a "branch".
_ALL = []
for _world, _lvls in _WORLDS:
    _n, _parent = 0, None
    _main = sum(1 for l in _lvls if not l.get("bonus"))
    for _lvl in _lvls:
        if _lvl.get("bonus"):
            _ALL.append((_world, _n, _lvl, _main, _parent))
        else:
            _n += 1
            _parent = _lvl["id"]
            _ALL.append((_world, _n, _lvl, _main, None))
LEVELS = {}
# name -> [{binders, statement, position, level}, …]: the same name may be
# proved on both kinds of numbers (add_left_comm in Laws World, on ℕ, and
# again in Addition World, on the game's own N). See lemma_info.
THEOREMS = {}
for _k, (_world, _number, _lvl, _total, _parent) in enumerate(_ALL):
    # (along the main path: the next level that isn't a bonus, and the one before)
    _next = next((x for x in _ALL[_k + 1:] if not x[2].get("bonus")), None)
    _prev = next((x for x in reversed(_ALL[:_k]) if not x[2].get("bonus")), None)
    _branch = [x[2]["id"] for x in _ALL[_k + 1:] if x[4] == _lvl["id"]]
    LEVELS[_lvl["id"]] = {
        **_lvl,
        "world": _world,
        "number": _number,
        "total": _total,
        "position": _k,
        "prev": _parent or (_prev[2]["id"] if _prev else None),
        "next": _next[2]["id"] if _next else None,
        "world_end": _next is None or _next[0] != _world,
        **({"parent": _parent} if _parent else {}),
        **({"branch": _branch[0]} if _branch else {}),
        # (every bonus off it, with its title, for the win screen's buttons)
        **({"branches": [{"id": b, "title": next(x[2]["title"] for x in _ALL if x[2]["id"] == b)} for b in _branch]}
           if _branch else {}),
    }
    if _lvl["theorem"]:
        THEOREMS.setdefault(_lvl["theorem"], []).append(
            {"binders": _lvl["binders"], "statement": _lvl["statement"], "position": _k, "level": _lvl["id"],
             "base": base(_lvl)})



def binder_names(binders):
    """Names of the number variables in a binder string: "(a b : N)" -> [a, b].
    (R too: Laws World's things that obey the laws, but needn't be numbers.)"""
    return [n for group in re.findall(r"\(([^:()]+):\s*[NℕR]\s*\)", binders) for n in group.split()]


def script_info(name, level):
    """A scripted card: the level's own, or a shared one from SCRIPTS."""
    return level.get("scripts", {}).get(name) or SCRIPTS.get(name)


def public_level(level):
    """What the client gets of a level: everything but the solution."""
    out = {k: v for k, v in level.items() if k not in ("solution", "solution_text") and not k.startswith("_")}
    # (par: how many moves its own solution takes — the win screen's score)
    sol = level.get("solution")
    if not level.get("imported") and isinstance(sol, list) and sol and all(isinstance(m, dict) for m in sol):
        out["par"] = sum(1 for m in sol if m.get("card") != "focus")
    return out


def card_infos(level):
    """What each rule/theorem card says, and each scripted card — its options
    by their labels, not their Lean."""
    lemmas = {c: i for c in level["cards"] if (i := lemma_info(c, level))}
    scripts = {c: {**i, "options": [o["label"] for o in i["options"]]} for c in level["cards"] if (i := script_info(c, level))}
    return lemmas, scripts


def _route(level):
    """The level's solution in the cards' words, for its last hint:
    **rw** $← h1$, then **add_comm** on $(a + b) + c$, …"""
    def lemma_at(m):
        info = lemma_info(m["card"], level)
        sides = [x.strip() for x in info["statement"].split(" = ")]
        side = sides[1] if m.get("reverse") else sides[0]
        val = dict(zip(info["vars"], m["args"]))

        def put(w):
            a = val.get(w.group(0))
            if a is None:
                return w.group(0)
            # (brackets where it needs them: a sum always, a product next to ×)
            near = (side[:w.start()].rstrip()[-1:] + side[w.end():].lstrip()[:1])
            return f"({a})" if "+" in a or ("*" in a and "*" in near) or a.startswith("succ") and near.strip() else a
        side = re.sub(r"[A-Za-z_][\w']*", put, side)
        return side.replace("*", "×")
    steps = []
    for m in level["solution"]:
        c = m["card"]
        if c in ("rfl", "symm"):
            steps.append(f"**{c}**")
        elif c in ("rw", "exact"):
            steps.append(f"**{c}** ${'← ' if m.get('reverse') else ''}{m['hyp']}$")
        elif c == "induction":
            steps.append(f"**induction** on ${m['var']}$")
        elif m.get("lemma"):
            back = " backwards" if m.get("reverse") else ""
            steps.append(f"**{c}**{back} on ${lemma_at(m)}$")
        else:
            steps.append(f"**{c}**")
    return "\n".join(f"{i + 1}. {x}" for i, x in enumerate(steps))


def proved_where(level_id):
    """Where a theorem was proved, read off the level itself so it can't drift:
    "You proved this in Addition World, level 3: Order doesn't matter."."""
    lvl = LEVELS[level_id]
    return f"You proved this in {lvl['world']}, level {lvl['number']}: {lvl['title']}."


def lemma_info(name, level):
    """The rule or earlier theorem `name` as the client needs it, or None if
    this level can't use it (unknown, or not proved yet)."""
    rules = LAWS if base(level) == "nat" else RULES
    if name in rules:
        r = rules[name]
        return {"id": name, "kind": "law" if rules is LAWS else "rule", "vars": binder_names(r["binders"]),
                "statement": r["statement"], "text": r["text"]}
    # (the latest proof of it before this level, on the same numbers)
    ts = [t for t in THEOREMS.get(name, []) if t["position"] < level["position"] and t["base"] == base(level)]
    if ts:
        t = ts[-1]
        return {"id": name, "kind": "theorem", "vars": binder_names(t["binders"]),
                "statement": t["statement"], "text": proved_where(t["level"])}
    return None


# ---------- imported games (lean4game format; see gameimport.py) ----------
# Each imported game's levels join LEVELS, with ids "<game>.<world>.<n>".
# Its cards are the tactics unlocked so far (NewTactic, cumulative); its
# theorems (NewTheorem + earlier named statements) are shown for use with
# exact / rw / apply rather than as cards of their own.

import collections
import json
import os

import gameimport  # noqa: E402

# Names a game unlocks as tactics only to document them (linearalgebragame's
# Not and ite: negation, if-then-else): not tactics, so not cards — a card
# that can never be played. Their docs stay in the reference.
NOT_TACTICS = {"Not", "ite"}

BUILTIN_GAME = {"id": "leancards", "title": "Lean Cards",
                "caption": "Shuffle algebra, swap facts, then build arithmetic from nothing — every theorem you prove becomes a card.",
                "cover": "img/leancards-cover.svg",  # (ours is served from static/)
                "introduction": "Build arithmetic from nothing, then prove things about limits — every step "
                                "checked by Lean. Each theorem you prove becomes a card."}
GAMES = {"leancards": BUILTIN_GAME}


def _world_graph(game):
    """Which worlds each world builds on, as lean4game sees it: the game's
    stated dependencies, plus those its proofs imply — a world whose proofs
    use a tactic or theorem first introduced in another world builds on that
    world. The worlds are re-ordered so each comes after what it builds on.
    Returns {world id: set of worlds it builds on, transitively}."""
    worlds = game["worlds"]
    intro = {}
    for w in worlds:
        for l in w["levels"]:
            for t in l["NewTactic"]:
                intro.setdefault(t.strip("«»"), w["id"])
            for t in l["NewTheorem"] + ([l["theorem"]] if l["theorem"] else []):
                intro.setdefault(t, w["id"])
    edges = {tuple(e) for e in game["dependencies"]}

    def reaches(a, b, seen=None):
        seen = seen or set()
        if a == b:
            return True
        seen.add(a)
        return any(reaches(y, b, seen) for x, y in edges if x == a and y not in seen)

    for w in worlds:
        used = set()
        for l in w["levels"]:
            for line in l["proof"].split("\n"):
                line = line.strip().lstrip("·").strip()
                used.add(line.split(" ")[0] if line else "")
                used |= set(re.findall(r"[\w.'₀-₉]+", line))
        for name in used:
            x = intro.get(name)
            if x and x != w["id"] and not reaches(w["id"], x):
                edges.add((x, w["id"]))
    # re-order: each world after everything it builds on (else as before)
    order, placed = [], set()
    rest = list(worlds)
    while rest:
        nxt = next((w for w in rest if all(a in placed for a, b in edges if b == w["id"])), rest[0])
        order.append(nxt)
        placed.add(nxt["id"])
        rest.remove(nxt)
    game["worlds"] = order
    anc = {}
    for w in order:
        direct = {a for a, b in edges if b == w["id"]}
        anc[w["id"]] = set(direct).union(*(anc.get(a, set()) for a in direct))
    # (the map shows only direct links: A → C goes when A → B → C says it)
    direct = {(a, b) for a, b in edges if not any((c, b) in edges and a in anc[c] for c in anc[b] if c != a)}
    pos = [w["id"] for w in order]
    game["dependencies"] = sorted(direct, key=lambda e: (pos.index(e[0]), pos.index(e[1])))
    return anc


_STATEMENTS = gameimport.read_json(os.path.join(gameimport.ROOT, "theorem_statements.json"))
# (and what each definition takes and gives: tools/definition_signatures.py)
_SIGNATURES = gameimport.read_json(os.path.join(gameimport.ROOT, "definition_signatures.json"))
# (and what each unfolds to, its defining equation: the same tool)
_UNFOLDS = gameimport.read_json(os.path.join(gameimport.ROOT, "definition_unfolds.json"))


def _register_game(game):
    ancestors = _world_graph(game)
    flat = [(w, l) for w in game["worlds"] for l in w["levels"]]
    ids = [f"{game['id']}.{l['world']}.{l['number']}" for _, l in flat]
    docs = game["docs"]
    # What each world unlocks, in order — a level gets what the worlds it
    # builds on unlocked, plus what its own world has unlocked so far.
    unlocks = {w["id"]: {"tactics": [], "theorems": [], "definitions": []} for w in game["worlds"]}
    # The game's names for function types (Field := Vec → Vec), every one,
    # unlocked or not: a signature spells them out — what ∇· takes is a
    # function. (Not Vec := Fin 3 → ℝ: that's shown as ℝ³.)
    function_types = {}
    for d, eq in _UNFOLDS.get(game["id"], {}).items():
        m = re.match(r"^\S+ = \((.+→.+)\)$", eq or "")
        if m and _SIGNATURES.get(game["id"], {}).get(d) == ": Type" and not m[1].startswith("Fin "):
            function_types[docs["definition"].get(d, {}).get("display") or d.split(".")[-1]] = m[1]
    seen_th = {}  # theorem name -> its entry
    # The game's own Lean: its defs, and its axioms (isKnight: no inside).
    pre = game.get("prelude", "")
    # (not a bare name for a type, abbrev Vec := Fin 3 → ℝ: nothing to look inside)
    own_defs = re.findall(r"^(?:noncomputable\s+)?(?:def|abbrev)\s+([\w.']+)(?!\s*:=)", pre, re.M)
    cases_with = bool(re.search(r'^(?:elab|syntax|macro)\b[^\n]*"cases ?"', pre, re.M))
    own_axioms = {n.split(".")[-1] for n in re.findall(r"^axiom\s+([\w.']+)", pre, re.M)}
    # (and the game's own types — inductive Light, a structure: a name, not
    # a definition to open)
    own_axioms |= {n.split(".")[-1] for n in re.findall(r"^(?:inductive|structure|class)\s+([\w.']+)", pre, re.M)}
    # (and a class's fields: geometry's line_through is given, not defined)
    for body in re.findall(r"^class\b[^\n]*\bwhere\n((?:[ \t]+[^\n]*\n|\n)+)", pre, re.M):
        own_axioms |= set(re.findall(r"^[ \t]+[(\[]?([\w']+)\s*(?:\{[^}]*\}\s*|\([^)]*\)\s*)*:", body, re.M))

    def add(lst, x):
        if x not in lst:
            lst.append(x)
    for k, (w, l) in enumerate(flat):
        mine = unlocks[w["id"]]
        for t in l["NewTactic"]:
            add(mine["tactics"], t.strip("«»"))
        for t in l["NewTheorem"]:
            seen_th.setdefault(t, {"name": t, "doc": docs["theorem"].get(t, {}).get("text", ""),
                                   "tab": docs["theorem"].get(t, {}).get("tab"),
                                   # (Mathlib's: what it says, as Lean told tools/theorem_statements.py)
                                   "statement": _STATEMENTS.get(game["id"], {}).get(t)})
            add(mine["theorems"], t)
        for d in l["NewDefinition"]:
            add(mine["definitions"], d)
        before = [a["id"] for a in game["worlds"] if a["id"] in ancestors[w["id"]]]
        tactics, theorem_names, def_names = [], [], []
        for src in before + [w["id"]]:
            for t in unlocks[src]["tactics"]:
                add(tactics, t)
            for t in unlocks[src]["theorems"]:
                add(theorem_names, t)
            for d in unlocks[src]["definitions"]:
                add(def_names, d)
        theorems = [seen_th[t] for t in theorem_names if t in seen_th]
        # (and the game's own defs the level's statement uses, unlisted:
        # Knights' allKnaves, oneisknight — something to look inside)
        said = f"{l['binders'] or ''} {l['statement'] or ''}"
        def_names += [d for d in own_defs if d not in def_names and d.split(".")[-1] not in def_names
                      and re.search(rf"(?<![\w.']){re.escape(d.split('.')[-1])}(?![\w'])", said)]
        definitions = [{"name": d, "doc": docs["definition"].get(d, {}).get("text", ""),
                        "display": docs["definition"].get(d, {}).get("display", d),
                        "signature": _SIGNATURES.get(game["id"], {}).get(d),
                        "unfolds": _UNFOLDS.get(game["id"], {}).get(d),
                        # (an axiom, a type, a class's field has no inside:
                        # unfold, simp [it], rw [it] do nothing)
                        **({"opaque": True} if d.split(".")[-1] in own_axioms else {})} for d in def_names]
        disabled = {t.strip("«»") for t in l["DisabledTactic"]}
        # (OnlyTactic: this level allows just these — say rw, for practice)
        only = {t.strip("«»") for t in l.get("OnlyTactic", [])}
        if only:
            disabled |= {t for t in tactics if t not in only}
        # (rewrite is rw without the rfl after: with rw in the hand too it is
        # only ever the worse card, and two Rewrite cards confuse — stg4)
        if "rw" in tactics and "rw" not in disabled:
            disabled.add("rewrite")
        nxt = flat[k + 1] if k + 1 < len(flat) else None
        LEVELS[ids[k]] = {
            "id": ids[k], "game": game["id"], "imported": True, "mathlib": True,
            # (some games leave level titles out)
            "title": l["title"] or f"Level {l['number']}", "theorem": l["theorem"],
            "binders": l["binders"], "statement": l["statement"],
            "world": w["title"], "world_id": w["id"],
            "number": l["number"], "total": len(w["levels"]),
            "prev": ids[k - 1] if k else None, "next": ids[k + 1] if nxt else None,
            "world_end": nxt is None or nxt[0] is not w,
            "learn": l["title"], "hint": "",
            "introduction": l["introduction"], "conclusion": l["conclusion"],
            "world_intro": w["introduction"] if l["number"] == 1 else "",
            # (the world's picture, for its story)
            "world_image": w.get("image"),
            # (plus our own Cancel card where rw is: x + 1 = y + 1 → x = y. Not
            # in NNG, whose own numbers Mathlib's cancelling doesn't know.)
            "cards": [t for t in tactics if t not in disabled and t not in NOT_TACTICS]
                     + (["cancel"] if "rw" in tactics and "rw" not in disabled and game["id"] != "nng4" else []),
            "tactic_docs": {t: docs["tactic"].get(t, docs["tactic"].get(f"«{t}»", {})).get("text", "") for t in tactics},
            "theorems": list(theorems), "definitions": list(definitions),
            "function_types": function_types,
            # what the statement says, in words (the doc comment the game's
            # authors put on it), when they wrote one
            "task": l["doc"] or "",
            "hints": l["hints"],
            "notations": game["notations"],
            # (cases h with a b: the game's own cases, as nng4's — Lean 4's
            # takes no names; that's cases')
            **({"cases_with": True} if cases_with else {}),
            "solution_text": l["proof"],
            "_level": l,
        }
        if l["theorem"]:
            # (proved here: available from the next level on, and to worlds
            # that build on this one)
            seen_th.setdefault(l["theorem"], {"name": l["theorem"], "doc": l["doc"] or "",
                                              "statement": f"{l['binders']} : {l['statement']}".strip()})
            add(mine["theorems"], l["theorem"])
    GAMES[game["id"]] = {"id": game["id"], "title": game["title"], "caption": game["caption"],
                         "cover": game["cover"], "introduction": game["introduction"], "info": game["info"],
                         "caption_long": game["caption_long"], "prerequisites": game["prerequisites"],
                         "first": ids[0] if ids else None, "_game": game}


for _gid in gameimport.available_games():
    try:
        _register_game(gameimport.load_game(_gid))
    except Exception as _e:  # a broken game shouldn't take the built-in one down
        print(f"could not import game {_gid}: {_e}")

# Our own short text for each game's page (game_text.json): what it is, and
# what to know first — in place of the game's long introduction.
_TEXT = gameimport.read_json(os.path.join(gameimport.ROOT, "game_text.json"))
for _gid, _g in GAMES.items():
    _t = _TEXT.get(_gid, {})
    _g["summary"], _g["before"], _g["prereq"] = _t.get("intro", ""), _t.get("before", ""), _t.get("prereq", "")
    _g["emblem"], _g["world_meta"] = _t.get("emblem"), _t.get("worlds", {})
# Each imported level knows its world's one-liner (a header falls back on it).
for _lid, _l in LEVELS.items():
    if _l.get("imported"):
        _l["world_line"] = _TEXT.get(_l["game"], {}).get("worlds", {}).get(_l["world_id"], {}).get("subtitle", "")
# …and, per level, the header above the board (title, lines, note).
_titles = collections.Counter((l.get("world_id"), l["title"]) for l in LEVELS.values())
for _lid, _h in _TEXT.get("levels", {}).items():
    if _lid in LEVELS:
        LEVELS[_lid]["header"] = _h
        # A level with no name of its own ("Level 3", "Problem 2", or one its
        # world gives several levels) takes its header's title, so the level
        # list and top bar show it too.
        _t = LEVELS[_lid]["title"]
        if _h.get("title") and (re.fullmatch(r"(Level|Problem|Exercise|Intro)\s*\d*", _t)
                                or _titles[(LEVELS[_lid].get("world_id"), _t)] > 1):
            LEVELS[_lid]["title"] = _h["title"]


# Our own story (sidebar), recap (win) and popup per level: stories/<game>.json
# (see docs/stories.md). A story's refreshers, [[name]] or [[name|level-id]],
# are resolved here to the level that proved it — its place and recap, for
# the tooltip.
_STORY_DIR = os.path.join(gameimport.ROOT, "stories")
for _f in sorted(os.listdir(_STORY_DIR)) if os.path.isdir(_STORY_DIR) else []:
    if _f.endswith(".json"):
        for _lid, _s in gameimport.read_json(os.path.join(_STORY_DIR, _f)).items():
            if _lid in LEVELS:
                LEVELS[_lid].update({k: _s[k] for k in ("story", "recap", "popup") if k in _s})
# Our own levels' hints (the Hint button): the level's nudge, then the whole
# route.
for _lid, _l in LEVELS.items():
    if not _l.get("imported") and "hints" not in _l:
        _l["hints"] = [{"text": _l["hint"]}, {"text": "The whole route:\n\n" + _route(_l), "hidden": True}]
_PROVES = {}
for _lid, _l in LEVELS.items():
    if _l.get("theorem"):
        _PROVES.setdefault((_l.get("game"), _l["theorem"]), _lid)
for _lid, _l in LEVELS.items():
    _refs = {}
    for _m in re.finditer(r"\[\[([^\]|]+)(?:\|([^\]]+))?\]\]", _l.get("story", "")):
        _name, _at = _m.group(1).strip(), (_m.group(2) or "").strip()
        _at = _at or _PROVES.get((_l.get("game"), _name))
        if _at in LEVELS:
            _t = LEVELS[_at]
            _refs[_m.group(0)] = {"name": _name, "level": _at, "world": _t["world"], "number": _t["number"],
                                  "title": _t["title"], "recap": _t.get("recap", "")}
        else:
            print(f"story {_lid}: no level for {_m.group(0)}")
    if _refs:
        _l["story_refs"] = _refs


def game_map(game_id):
    """A game's worlds and levels, for the map page."""
    if game_id == "leancards":
        worlds = [{**w, "id": w["world"], "introduction": w["blurb"]} for w in world_map()]
        # our worlds build on each other in order
        deps = [(a["id"], b["id"]) for a, b in zip(worlds, worlds[1:])]
        return {**BUILTIN_GAME, "worlds": worlds, "dependencies": deps}
    g = GAMES[game_id]
    worlds = []
    for w in g["_game"]["worlds"]:
        lv = [LEVELS[f"{game_id}.{w['id']}.{l['number']}"] for l in w["levels"]]
        worlds.append({"id": w["id"], "world": w["title"], "blurb": _first_paragraph(w["introduction"]),
                       "introduction": w["introduction"],
                       "levels": [{k: x[k] for k in ("id", "number", "title", "theorem", "learn")} for x in lv]})
    ids = {w["id"] for w in worlds}
    deps = [(a, b) for a, b in g["_game"]["dependencies"] if a in ids and b in ids]
    return {k: v for k, v in g.items() if not k.startswith("_")} | {"worlds": worlds, "dependencies": deps}


def _first_paragraph(md):
    paras = [p.strip() for p in md.strip().split("\n\n") if p.strip() and not p.strip().startswith("#")]
    return paras[0] if paras else ""
