"""The curriculum: worlds of levels. See docs/curriculum.md for the plan.

Every level proves one statement. A level with a `theorem` name adds that
theorem to the library: later levels can be dealt it as a card, and its Lean
proof (built from the level's `solution`) is included before them.

Level fields:
  id, title
  theorem   — name the result is saved under (None for a plain exercise)
  binders, statement — the Lean statement
  learn     — the one idea this level teaches (shown at the top)
  notes     — {name: a few words} saying what a fact or object is, shown beside it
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
    "one_eq": {"binders": "", "statement": "1 = 0 + 1", "text": "We define 1 as the number that comes after 0."},
    "two_eq": {"binders": "", "statement": "2 = 1 + 1", "text": "We define 2 as the number that comes after 1."},
    "three_eq": {"binders": "", "statement": "3 = 2 + 1", "text": "We define 3 as the number that comes after 2."},
    "four_eq": {"binders": "", "statement": "4 = 3 + 1", "text": "We define 4 as the number that comes after 3."},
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

# ---------- Parity World: even and odd, up to √2 ----------
# Mathlib's own Even and Odd, on whole numbers: Even n means n = r + r for
# some r, Odd n means n = 2 * k + 1 for some k. Cards are scripted, as in
# Limits World; "Work it out" (omega) does any adding-up the facts allow.


def _look(*what):
    """Look inside: spell out Even / Odd (in the goal and every fact)."""
    say = {"Even": "Even n means n = r + r, for some r", "Odd": "Odd n means n = 2 × k + 1, for some k"}
    return {"name": "unfold", "title": "Look inside", "art": "Even n ⇔ ∃ r, n = r + r", "kind": "mirror",
            "text": "Spell out what even or odd means.", "reuse": True, "when": {"any": "|".join(what)},
            "help": "A number is even when it's something added to itself: 14 = 7 + 7. "
                    "It's odd when it's one more than twice something: 15 = 2 × 7 + 1.",
            "pickTitle": "Spell out…", "options": [{"label": say[w], "tactic": f"unfold {w} at *"} for w in what]}


def _name(*ws, reuse=False):
    """Name it: prove a "there is a number…" by naming one."""
    return {"name": "use", "title": "Name it", "art": "∃ r", "kind": "power", "flies": True,
            "pickTitle": "Which number?", "text": "Show there is a number by naming one.",
            "help": "Even n says there's some r with n = r + r (odd: some k with n = 2 × k + 1). "
                    "To prove it, name one: the goal then asks you to show your number works.",
            **({"reuse": True} if reuse else {"once": "option"}),
            "when": {"goal": "^(∃|Even|Odd)"},
            "options": [{"label": w, "tactic": f"refine ⟨{w}, ?_⟩"} for w in ws]}


def _unpack(*pairs):
    """Unpack: a fact that says there is a number — give it a name."""
    return {"name": "obtain", "title": "Unpack", "art": "∃ r ⇒ r", "kind": "power", "once": "option",
            "pickTitle": "Unpack which fact?", "text": "A fact says there is such a number: give it a name.",
            "help": "If you know a is even, there is some r with a = r + r. Unpack it: r gets a name, "
                    "and that equation becomes a fact you can use.",
            "options": [{"label": label, "tactic": tactic} for label, tactic in pairs]}


def _suppose(label):
    return {"name": "intro", "title": "Suppose", "art": "¬A: suppose A…", "kind": "power",
            "text": "To show something can't happen, suppose it does, and find the clash.",
            "help": "¬ A means \"A can't be true\". Prove it by supposing A and reaching something impossible: "
                    "the goal then becomes False.",
            "when": {"goal": "^¬"}, "options": [{"label": label, "tactic": "intro h"}]}


def _apart(label, tactic):
    return {"name": "obtain", "title": "Take apart", "art": "A ∧ B ⇒ A, B", "kind": "swap",
            "text": "A fact that says two things: split it into two facts.",
            "options": [{"label": label, "tactic": tactic}]}


_WORK_OUT = {"name": "omega", "title": "Work it out", "art": "a = r + r ⊢ …", "kind": "finish", "reuse": True,
             "text": "Finish anything that's just adding whole numbers up, using your facts. Or spot that your facts clash.",
             "help": "Finishes the goal if it follows from your facts by adding, subtracting and comparing whole "
                     "numbers, or if your facts clash. It can't multiply two unknowns together.",
             "options": [{"label": "omega", "tactic": "omega"}]}
_EXPAND = {"name": "ring", "title": "Expand", "art": "(x + y)² = x² + 2xy + y²", "kind": "finish", "reuse": True,
           "text": "Finish an equation that's true by algebra: multiply out the brackets and collect terms.",
           "help": "Multiplies out every bracket and collects terms; if the two sides then match, it's done. It "
                   "doesn't know your facts.",
           "options": [{"label": "ring", "tactic": "ring"}]}
_CLASH = {"name": "contradiction", "title": "Clash", "art": "A, ¬A", "kind": "finish", "reuse": True,
          "text": "Finish when two of your facts say opposite things.",
          "help": "If one fact says A and another says not A, they can't both be true, so this case can't happen. "
                  "That finishes it.",
          "options": [{"label": "contradiction", "tactic": "contradiction"}]}
_SIDE = {"name": "left", "title": "Pick a side", "art": "A ∨ B", "kind": "power", "reuse": True,
         "pickTitle": "Prove which side?", "when": {"goal": "∨"},
         "text": "To prove \"A or B\", prove one of them.",
         "help": "\"A ∨ B\" means A or B (or both). Choose the one you can prove: choose wrong, and you're stuck.",
         "options": [{"label": "Even", "tactic": "left"}, {"label": "Odd", "tactic": "right"}]}
_EVEN_OR_ODD = {"name": "even_or_odd", "title": "Even or odd", "art": "Even n ∨ Odd n", "kind": "theorem",
                "text": "Every number is even or odd (you proved it): split into the two cases.",
                "help": "You proved every number is even or odd. Use it: one goal for when n is even (fact he), "
                        "one for when it's odd (ho).",
                "options": [{"label": "n is even or odd", "tactic": "rcases even_or_odd n with he | ho"}]}

_PARITY_WORLD = [
    {
        "id": "parity-1", "title": "Even", "theorem": None, "mathlib": True,
        "binders": "", "statement": "Even 14",
        "learn": "A number is even when it's something added to itself. To prove that, name the something.",
        "hint": "14 = ? + ?",
        "cards": ["look", "name", "omega"],
        "scripts": {"look": _look("Even"), "name": _name("2", "7", "14")},
        "solution": [S("name", 1), S("omega")],
    },
    {
        "id": "parity-1b", "title": "Odd", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "Odd 15",
        "learn": "Odd: one more than twice something.",
        "hint": "15 = 2 × ? + 1",
        "cards": ["look", "name", "omega"],
        "scripts": {"look": _look("Odd"), "name": _name("7", "8", "15")},
        "solution": [S("name", 0), S("omega")],
    },
    {
        "id": "parity-2", "title": "Even plus even", "theorem": "even_add_even", "mathlib": True,
        "binders": "(a b : ℕ) (ha : Even a) (hb : Even b)", "statement": "Even (a + b)",
        "learn": "A fact that says \"there is a number\" can be unpacked: give the number a name, and use it.",
        "hint": "Unpack ha and hb. Then a + b = ? + ?",
        "cards": ["look", "unpack", "name", "omega"],
        "scripts": {"look": _look("Even"),
                    "unpack": _unpack(("ha: a = r + r", "obtain ⟨r, hr⟩ := ha"), ("hb: b = s + s", "obtain ⟨s, hs⟩ := hb")),
                    "name": _name("a + b", "r * s", "r + s")},
        "solution": [S("unpack", 0), S("unpack", 1), S("name", 2), S("omega")],
    },
    {
        "id": "parity-2b", "title": "Even plus odd", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ℕ) (ha : Even a) (hb : Odd b)", "statement": "Odd (a + b)",
        "learn": "Even plus odd: which number makes a + b = 2 × ? + 1?",
        "hint": "a = r + r and b = 2k + 1.",
        "cards": ["look", "unpack", "name", "omega"],
        "scripts": {"look": _look("Even", "Odd"),
                    "unpack": _unpack(("ha: a = r + r", "obtain ⟨r, hr⟩ := ha"), ("hb: b = 2 × k + 1", "obtain ⟨k, hk⟩ := hb")),
                    "name": _name("r + k", "r + k + 1", "r * k")},
        "solution": [S("unpack", 0), S("unpack", 1), S("name", 0), S("omega")],
    },
    {
        "id": "parity-3", "title": "Odd plus odd", "theorem": "odd_add_odd", "mathlib": True,
        "binders": "(a b : ℕ) (ha : Odd a) (hb : Odd b)", "statement": "Even (a + b)",
        "learn": "Two odd numbers: the two spare 1s pair up.",
        "hint": "(2j + 1) + (2k + 1) = ? + ?",
        "cards": ["look", "unpack", "name", "omega"],
        "scripts": {"look": _look("Even", "Odd"),
                    "unpack": _unpack(("ha: a = 2 × j + 1", "obtain ⟨j, hj⟩ := ha"), ("hb: b = 2 × k + 1", "obtain ⟨k, hk⟩ := hb")),
                    "name": _name("j + k", "j + k + 1", "2 * (j + k)")},
        "solution": [S("unpack", 0), S("unpack", 1), S("name", 1), S("omega")],
    },
    {
        "id": "parity-3b", "title": "Odd plus even", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ℕ) (ha : Odd a) (hb : Even b)", "statement": "Odd (a + b)",
        "learn": "The other way round. Same idea?",
        "hint": "(2j + 1) + (s + s) = 2 × ? + 1",
        "cards": ["look", "unpack", "name", "omega"],
        "scripts": {"look": _look("Even", "Odd"),
                    "unpack": _unpack(("ha: a = 2 × j + 1", "obtain ⟨j, hj⟩ := ha"), ("hb: b = s + s", "obtain ⟨s, hs⟩ := hb")),
                    "name": _name("j + s + 1", "j + s", "j + 2 * s")},
        "solution": [S("unpack", 0), S("unpack", 1), S("name", 1), S("omega")],
    },
    {
        "id": "parity-4", "title": "Even or odd", "theorem": "even_or_odd", "mathlib": True,
        "binders": "(n : ℕ)", "statement": "Even n ∨ Odd n",
        "learn": "To prove something for every number: prove it for 0, then show each number's case gives the next.",
        "hint": "Induction on n. For n + 1: was n even, or odd?",
        "cards": ["induction", "cases", "side", "name", "omega"],
        "scripts": {"cases": {"name": "rcases", "title": "Which is it?", "art": "A ∨ B ⇒ A | B", "kind": "swap",
                              "text": "A fact says \"A or B\": take each case in turn.",
                              "help": "ih says n is even or odd. You don't know which, so deal with both: "
                                      "one goal where n = r + r, one where n = 2 × k + 1.",
                              "options": [{"label": "ih: n is even, or odd", "tactic": "rcases ih with ⟨r, hr⟩ | ⟨k, hk⟩"}]},
                    "side": _SIDE, "name": _name("0", "r", "r + 1", "k", "k + 1", reuse=True)},
        "solution": [IND("n"), S("side", 0), S("name", 0), S("omega"),
                     S("cases"), S("side", 1), S("name", 1), S("omega"),
                     S("side", 0), S("name", 4), S("omega")],
    },
    {
        "id": "parity-4b", "title": "Seven isn't even", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ Even 7",
        "learn": "To show something is impossible: suppose it, and find the clash.",
        "hint": "Suppose 7 = r + r. What could r be?",
        "cards": ["suppose", "unpack", "omega"],
        "scripts": {"suppose": _suppose("Suppose 7 is even"), "unpack": _unpack(("h: 7 = r + r", "obtain ⟨r, hr⟩ := h"))},
        "solution": [S("suppose"), S("unpack"), S("omega")],
    },
    {
        "id": "parity-5", "title": "Odd squared", "theorem": "odd_sq", "mathlib": True,
        "binders": "(n : ℕ) (h : Odd n)", "statement": "Odd (n ^ 2)",
        "learn": "Algebra finds the number for you: multiply out (2k + 1)² and look.",
        "hint": "(2k + 1)² = 4k² + 4k + 1 = 2 × (?) + 1",
        "cards": ["unpack", "name", "swap", "expand", "omega"],
        "scripts": {"unpack": _unpack(("h: n = 2 × k + 1", "obtain ⟨k, hk⟩ := h")),
                    "name": _name("2 * k", "k ^ 2", "2 * k ^ 2 + 2 * k"),
                    "swap": {"name": "rw", "title": "Swap in", "art": "n → 2k + 1", "kind": "swap",
                             "text": "Swap n for what it equals.",
                             "options": [{"label": "n → 2 × k + 1", "tactic": "rw [hk]"}]},
                    "expand": _EXPAND},
        "solution": [S("unpack"), S("name", 2), S("swap"), S("expand")],
    },
    {
        "id": "parity-5b", "title": "Even squared", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(n : ℕ) (h : Even n)", "statement": "Even (n ^ 2)",
        "learn": "And an even number squared?",
        "hint": "(r + r)² = 4r² = ? + ?",
        "cards": ["unpack", "name", "swap", "expand", "omega"],
        "scripts": {"unpack": _unpack(("h: n = r + r", "obtain ⟨r, hr⟩ := h")),
                    "name": _name("2 * r", "r ^ 2", "2 * r ^ 2"),
                    "swap": {"name": "rw", "title": "Swap in", "art": "n → r + r", "kind": "swap",
                             "text": "Swap n for what it equals.",
                             "options": [{"label": "n → r + r", "tactic": "rw [hr]"}]},
                    "expand": _EXPAND},
        "solution": [S("unpack"), S("name", 2), S("swap"), S("expand")],
    },
    {
        "id": "parity-6", "title": "Not both", "theorem": "not_even_and_odd", "mathlib": True,
        "binders": "(n : ℕ)", "statement": "¬ (Even n ∧ Odd n)",
        "learn": "Proof by contradiction: suppose it, and show it can't be.",
        "hint": "Suppose n is both. Then n = r + r and n = 2k + 1.",
        "cards": ["suppose", "apart", "unpack", "omega"],
        "scripts": {"suppose": _suppose("Suppose n is even and odd"),
                    "apart": _apart("h: n is even, and odd", "obtain ⟨he, ho⟩ := h"),
                    "unpack": _unpack(("he: n = r + r", "obtain ⟨r, hr⟩ := he"), ("ho: n = 2 × k + 1", "obtain ⟨k, hk⟩ := ho"))},
        "solution": [S("suppose"), S("apart"), S("unpack", 0), S("unpack", 1), S("omega")],
    },
    {
        "id": "parity-6b", "title": "Neither?", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(n : ℕ)", "statement": "¬ (¬ Even n ∧ ¬ Odd n)",
        "learn": "Can a number be neither even nor odd? Use what you've proved.",
        "hint": "Every number is even or odd: take each case.",
        "cards": ["suppose", "apart", "cases_eo", "clash"],
        "scripts": {"suppose": _suppose("Suppose n is neither"),
                    "apart": _apart("h: n isn't even, and isn't odd", "obtain ⟨h1, h2⟩ := h"),
                    "cases_eo": _EVEN_OR_ODD, "clash": _CLASH},
        "solution": [S("suppose"), S("apart"), S("cases_eo"), S("clash"), S("clash")],
    },
    {
        "id": "parity-7", "title": "Turned round", "theorem": "even_of_sq_even", "mathlib": True,
        "binders": "(n : ℕ) (h : Even (n ^ 2))", "statement": "Even n",
        "learn": "\"If A then B\" is the same as \"if not B, then not A\". Sometimes that way round is easier.",
        "hint": "Turn it round: if n isn't even, then n² isn't. Then: n is even or odd.",
        "cards": ["flip", "cases_eo", "clash", "suppose", "use_odd_sq", "not_both"],
        "scripts": {"flip": {"name": "contrapose", "title": "Turn it round", "art": "A ⇒ B  ⇔  ¬B ⇒ ¬A", "kind": "mirror",
                             "text": "Prove \"if not the goal, then not the fact\" instead.",
                             "help": "\"If n² is even, n is even\" says the same as \"if n isn't even, n² isn't even\". "
                                     "Turn it round: h becomes ¬ Even n, and the goal ¬ Even (n²).",
                             "options": [{"label": "h: n² even ⊢ n even  →  n not even ⊢ n² not even", "tactic": "contrapose h"}]},
                    "cases_eo": _EVEN_OR_ODD, "clash": _CLASH,
                    "suppose": _suppose("Suppose n² is even"),
                    "use_odd_sq": {"name": "odd_sq", "title": "Odd squared", "art": "Odd n ⇒ Odd (n²)", "kind": "theorem",
                               "text": "You proved it: an odd number squared is odd.",
                               "options": [{"label": "ho: n is odd, so n² is odd", "tactic": "have hsq := odd_sq n ho"}]},
                    "not_both": {"name": "not_even_and_odd", "title": "Not both", "art": "¬(Even ∧ Odd)", "kind": "finish",
                                 "text": "You proved it: no number is both even and odd.",
                                 "options": [{"label": "n² is even and odd: impossible",
                                              "tactic": "exact not_even_and_odd (n ^ 2) ⟨h, hsq⟩"}]}},
        "solution": [S("flip"), S("cases_eo"), S("clash"), S("suppose"), S("use_odd_sq"), S("not_both")],
    },
    {
        "id": "parity-7b", "title": "Too strong", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∀ a b : ℕ, Even (a * b) → Even a",
        "learn": "If a² is even, a is even. But if a × b is even, must a be? One counterexample settles it.",
        "hint": "Find a and b with a × b even, but a odd.",
        "cards": ["suppose", "try", "check"],
        "scripts": {"suppose": _suppose("Suppose it's always true"),
                    "try": {"name": "have", "title": "Try numbers", "art": "a, b = ?", "kind": "power", "once": "option",
                            "pickTitle": "Which a and b?",
                            "text": "Try the claim on numbers where a × b is even.",
                            "options": [{"label": "a = 2, b = 3", "tactic": "have h' := h 2 3 (by decide)"},
                                        {"label": "a = 3, b = 3", "tactic": "have h' := h 3 3 (by decide)"},
                                        {"label": "a = 3, b = 2", "tactic": "have h' := h 3 2 (by decide)"}]},
                    "check": {"name": "decide", "title": "Check it", "art": "Even 3?", "kind": "finish",
                              "text": "Check a fact about actual numbers: if it's false, you've found the clash.",
                              "options": [{"label": "h' is false", "tactic": "exact absurd h' (by decide)"}]}},
        "solution": [S("suppose"), S("try", 2), S("check")],
    },
    {
        "id": "parity-8", "title": "√2", "theorem": None, "mathlib": True,
        "binders": "", "statement": "¬ ∃ a b : ℕ, 0 < b ∧ a ^ 2 = 2 * b ^ 2",
        "learn": "If √2 = a/b, then a² = 2b². Show no whole numbers do that: from any pair, you'd get a smaller one.",
        "hint": "Take b as small as possible. a² is even, so a is; then b² is even, so b is: a smaller pair.",
        "cards": ["suppose", "smallest", "is_even", "use_even_sq", "halve", "smaller"],
        "scripts": {"suppose": {**_suppose("Suppose a² = 2b², with b > 0"), "options": [
                        {"label": "Suppose a² = 2b², with b > 0", "tactic": "intro ⟨a, b, hb, h⟩"}]},
                    "smallest": {"name": "induction", "title": "Smallest", "art": "b as small as can be", "kind": "power",
                                 "text": "If there's a pair, there's one with b as small as possible. Take that one.",
                                 "help": "Strong induction: you may assume there's no pair with a smaller b (ih). "
                                         "Then find one, and that's impossible.",
                                 "options": [{"label": "b as small as possible",
                                              "tactic": "induction b using Nat.strong_induction_on generalizing a with | _ b ih => ?_"}]},
                    "is_even": {"name": "have", "title": "That's even", "art": "x = 2y ⇒ Even x", "kind": "swap",
                                "pickTitle": "Which is even?", "once": "option",
                                "text": "Twice something is even.",
                                "options": [{"label": "a² = 2b², so a² is even", "tactic": "have ha2 : Even (a ^ 2) := ⟨b ^ 2, by omega⟩"},
                                            {"label": "b² = 2c², so b² is even", "tactic": "have hb2' : Even (b ^ 2) := ⟨c ^ 2, by omega⟩"}]},
                    "use_even_sq": {"name": "even_of_sq_even", "title": "Turned round", "art": "Even (n²) ⇒ Even n",
                                        "kind": "theorem", "pickTitle": "Which square?", "once": "option",
                                        "text": "You proved it: if n² is even, n is even.",
                                        "options": [{"label": "a² even, so a = c + c", "tactic": "obtain ⟨c, hc⟩ := even_of_sq_even a ha2"},
                                                    {"label": "b² even, so b = d + d", "tactic": "obtain ⟨d, hd⟩ := even_of_sq_even b hb2'"}]},
                    "halve": {"name": "nlinarith", "title": "Halve", "art": "4c² = 2b² ⇒ b² = 2c²", "kind": "swap",
                              "pickTitle": "Swap in and halve…", "once": "option",
                              "text": "Swap in what you know, and halve both sides.",
                              "options": [{"label": "(c + c)² = 2b², so b² = 2c²", "tactic": "have hb2 : b ^ 2 = 2 * c ^ 2 := by subst hc; nlinarith"},
                                          {"label": "(d + d)² = 2c²... so c² = 2d²", "tactic": "have hcd : c ^ 2 = 2 * d ^ 2 := by subst hd; nlinarith"}]},
                    "smaller": {"name": "exact", "title": "Smaller!", "art": "d < b", "kind": "finish",
                                "pickTitle": "A smaller pair:",
                                "text": "A pair with a smaller b: but b was as small as possible.",
                                "options": [{"label": "c² = 2d², and d < b", "tactic": "exact ih d (by omega) c (by omega) hcd"}]}},
        "solution": [S("suppose"), S("smallest"), S("is_even", 0), S("use_even_sq", 0), S("halve", 0),
                     S("is_even", 1), S("use_even_sq", 1), S("halve", 1), S("smaller")],
    },
    {
        "id": "parity-8b", "title": "√p", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(p : ℕ) (hp : Nat.Prime p)", "statement": "¬ ∃ a b : ℕ, 0 < b ∧ a ^ 2 = p * b ^ 2",
        "learn": "The same argument works for √3, √5, √7… the square root of any prime p.",
        "hint": "Even meant \"2 divides it\". Now p divides a², and a prime that divides a² divides a.",
        "cards": ["suppose", "smallest", "divides", "euclid", "cancel", "smaller"],
        "scripts": {"suppose": {**_suppose("Suppose a² = p × b², with b > 0"), "options": [
                        {"label": "Suppose a² = p × b², with b > 0", "tactic": "intro ⟨a, b, hb, h⟩"}]},
                    "smallest": {"name": "induction", "title": "Smallest", "art": "b as small as can be", "kind": "power",
                                 "text": "If there's a pair, there's one with b as small as possible. Take that one.",
                                 "options": [{"label": "b as small as possible",
                                              "tactic": "induction b using Nat.strong_induction_on generalizing a with | _ b ih => ?_"}]},
                    "divides": {"name": "have", "title": "p divides it", "art": "x = p × y ⇒ p ∣ x", "kind": "swap",
                                "pickTitle": "Which does p divide?", "once": "option",
                                "text": "p times something is divisible by p.",
                                "options": [{"label": "a² = p × b², so p ∣ a²", "tactic": "have ha2 : p ∣ a ^ 2 := ⟨b ^ 2, h⟩"},
                                            {"label": "b² = p × c², so p ∣ b²", "tactic": "have hb2' : p ∣ b ^ 2 := ⟨c ^ 2, hb2⟩"}]},
                    "euclid": {"name": "Nat.Prime.dvd_of_dvd_pow", "title": "Euclid", "art": "p ∣ n² ⇒ p ∣ n",
                               "kind": "theorem", "pickTitle": "Which square?", "once": "option",
                               "text": "A prime that divides n² divides n. (For p = 2: n² even means n even.)",
                               "options": [{"label": "p ∣ a², so a = p × c", "tactic": "obtain ⟨c, hc⟩ := hp.dvd_of_dvd_pow ha2"},
                                           {"label": "p ∣ b², so b = p × d", "tactic": "obtain ⟨d, hd⟩ := hp.dvd_of_dvd_pow hb2'"}]},
                    "cancel": {"name": "Nat.eq_of_mul_eq_mul_left", "title": "Cancel p", "art": "p²c² = pb² ⇒ b² = pc²",
                               "kind": "swap", "pickTitle": "Swap in and cancel…", "once": "option",
                               "text": "Swap in what you know, and divide both sides by p.",
                               "options": [{"label": "(pc)² = pb², so b² = pc²",
                                            "tactic": "have hb2 : b ^ 2 = p * c ^ 2 := by subst hc; exact (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h]; ring)).symm"},
                                           {"label": "(pd)² = pc², so c² = pd²",
                                            "tactic": "have hcd : c ^ 2 = p * d ^ 2 := by subst hd; exact (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hb2]; ring)).symm"}]},
                    "smaller": {"name": "exact", "title": "Smaller!", "art": "d < b", "kind": "finish",
                                "text": "A pair with a smaller b: but b was as small as possible.",
                                "options": [{"label": "c² = p × d², and d < b",
                                             "tactic": "exact ih d (by have := hp.two_le; rcases Nat.eq_zero_or_pos d with h0 | h0 <;> [simp [h0] at hd; skip] <;> [omega; nlinarith]) c (Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)) hcd"}]}},
        "solution": [S("suppose"), S("smallest"), S("divides", 0), S("euclid", 0), S("cancel", 0),
                     S("divides", 1), S("euclid", 1), S("cancel", 1), S("smaller")],
    },
]
for _lvl in _PARITY_WORLD:
    for _c in ("omega", "expand", "clash"):
        if _c in _lvl["cards"]:
            _lvl["scripts"].setdefault(_c, {"omega": _WORK_OUT, "expand": _EXPAND, "clash": _CLASH}[_c])

# ---------- Clockwork World: arithmetic on a clock (ZMod n) ----------
# Mathlib's ZMod n: the numbers 0 … n − 1, where n is 0. "Add up" works out
# actual numbers as if there were no clock (10 + 5 → 15); "Round the clock"
# then swaps a number for where it lands (15 → 3).

_ADD_UP = {"name": "norm_num", "title": "Add up", "art": "10 + 5 → 15", "kind": "mirror", "reuse": True,
           "text": "Work out sums and products of actual numbers, as if there were no clock.",
           "help": "Add up does the arithmetic you already know: 10 + 5 becomes 15, 4 × 4 becomes 16. "
                   "It doesn't know about the clock: going round is a separate step.",
           "options": [{"label": "work it out", "tactic": "norm_num"}]}


def _clock(n, *pairs, at=""):
    where = f" at {at}" if at else ""
    return {"name": "rw", "title": "Round the clock", "art": f"{n} → 0", "kind": "swap", "reuse": True,
            "pickTitle": "Which number goes round?",
            "text": f"On this clock, {n} is 0: going round brings you back. Swap a number for where it lands.",
            "help": f"On a clock of {n}, counting on {n} brings you back where you started: {n} is the same as 0. "
                    f"So {n} + 3 is 3, and {2 * n} is 0 too.",
            "options": [{"label": f"{x} → {y}", "tactic": f"rw [show ({x} : ZMod {n}) = {y} from rfl]{where}"} for x, y in pairs]}


_CHECK = {"name": "decide", "title": "Check", "art": "2 × 3 = 0 ✓", "kind": "finish", "reuse": True,
          "text": "Check a statement about actual numbers on the clock.",
          "help": "Check works out a statement with no unknowns in it, like 2 ≠ 0 ∧ 2 × 3 = 0, and finishes "
                  "the goal if it's true. If it's false, it says so.",
          "options": [{"label": "check it", "tactic": "decide"}]}
_ALL_CASES = {"name": "decide", "title": "Try them all", "art": "0, 1, 2, …", "kind": "finish",
              "text": "There are only so many numbers on this clock: check every one.",
              "help": "A clock has finitely many numbers, so checking every one of them is a real proof.",
              "options": [{"label": "check every number", "tactic": "decide"}]}
_ZERO_MUL = {"name": "zero_mul", "title": "Zero times", "art": "0 × a = 0", "kind": "theorem",
             "text": "Zero times anything is zero.", "options": [{"label": "0 × … → 0", "tactic": "simp only [zero_mul]"}]}
_ADD_ZERO = {"name": "add_zero", "title": "Add zero", "art": "a + 0 = a", "kind": "theorem",
             "text": "Adding zero changes nothing.", "options": [{"label": "… + 0 → …", "tactic": "simp only [add_zero]"}]}


def _try_counter(prompt, *opts, args=1):
    """Suppose / try numbers / check: a counterexample to a ∀."""
    ex = " (by decide)" if args == 2 else ""
    return {"suppose": _suppose(prompt),
            "try": {"name": "have", "title": "Try numbers", "art": "= ?", "kind": "power", "once": "option",
                    "pickTitle": "Try which?", "text": "Try the claim on some numbers.",
                    "options": [{"label": label, "tactic": f"have h' := h {xs}{ex}"} for label, xs in opts]},
            "check": {"name": "decide", "title": "Check it", "art": "false?", "kind": "finish",
                      "text": "Check a fact about actual numbers: if it's false, you've found the clash.",
                      "options": [{"label": "h' is false", "tactic": "exact absurd h' (by decide)"}]}}


_CLOCK_WORLD = [
    {
        "id": "clock-1", "title": "Around the clock", "theorem": None, "mathlib": True,
        "binders": "", "statement": "(10 + 5 : ZMod 12) = 3",
        "learn": "On a 12-hour clock, 12 is 0. 5 hours after 10 o'clock is 3 o'clock.",
        "hint": "Add up, then go round the clock.",
        "cards": ["add_up", "clock"],
        "scripts": {"add_up": _ADD_UP, "clock": _clock(12, (15, 3), (15, 5), (12, 0))},
        "solution": [S("add_up"), S("clock", 0)],
    },
    {
        "id": "clock-1b", "title": "Clock sums", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "(11 + 11 : ZMod 12) = 10 ∧ (4 * 4 : ZMod 12) = 4 ∧ (3 + 9 : ZMod 12) = 0",
        "opening": "refine ⟨?eleven, ?four, ?three⟩",
        "learn": "Three more, on the same clock.",
        "hint": "Add up each, then go round.",
        "cards": ["add_up", "clock"],
        "scripts": {"add_up": _ADD_UP, "clock": _clock(12, (22, 10), (16, 4), (12, 0), (24, 0))},
        "solution": [S("add_up"), S("clock", 0), S("add_up"), S("clock", 1), S("add_up"), S("clock", 2)],
    },
    {
        "id": "clock-1c", "title": "Its own opposite", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ x : ZMod 12, x ≠ 0 ∧ x + x = 0",
        "learn": "Find a number, not 0, that adds to itself to make 0.",
        "hint": "Halfway round.",
        "cards": ["name", "check"],
        "scripts": {"name": _name("3", "4", "6", "11"), "check": _CHECK},
        "solution": [S("name", 2), S("check")],
    },
    {
        "id": "clock-2", "title": "Twelve hours later", "theorem": None, "mathlib": True,
        "binders": "(a : ZMod 12)", "statement": "a + 12 = a",
        "learn": "Whatever the time, twelve hours later it's the same time.",
        "hint": "12 is 0 on this clock.",
        "cards": ["add_up", "clock", "plus_zero"],
        "scripts": {"add_up": _ADD_UP, "clock": _clock(12, (12, 0)), "plus_zero": _ADD_ZERO},
        "solution": [S("clock"), S("plus_zero")],
    },
    {
        "id": "clock-2b", "title": "Same destination", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ n : ℕ, 2 < n ∧ (n : ZMod 5) = 2",
        "learn": "On a 5-hour clock, which bigger number lands on 2?",
        "hint": "Go round once, or more.",
        "cards": ["name", "check"],
        "scripts": {"name": _name("5", "10", "17", "18"), "check": _CHECK},
        "solution": [S("name", 2), S("check")],
    },
    {
        "id": "clock-2c", "title": "Even, on a clock of 2", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(n : ℕ)", "statement": "Even n ↔ n % 2 = 0",
        "learn": "Even means landing on 0 on a clock of 2: the remainder after dividing by 2 is 0.",
        "hint": "Prove each way. Even → unpack. Remainder 0 → name n / 2.",
        "cards": ["both", "assume", "unpack", "name", "omega"],
        "scripts": {"both": {"name": "constructor", "title": "Both ways", "art": "A ↔ B", "kind": "power",
                             "text": "A ↔ B means A gives B, and B gives A. Prove each.", "when": {"goal": "↔"},
                             "options": [{"label": "two goals", "tactic": "constructor"}]},
                    "assume": {"name": "intro", "title": "Assume", "art": "A → B", "kind": "power", "reuse": True,
                               "text": "To prove A → B, assume A.", "when": {"goal": "→"},
                               "options": [{"label": "assume it", "tactic": "intro h"}]},
                    "unpack": _unpack(("h: n = r + r", "obtain ⟨r, hr⟩ := h")),
                    "name": _name("n", "n / 2", "2 * n"),
                    "omega": _WORK_OUT},
        "solution": [S("both"), S("assume"), S("unpack"), S("omega"), S("assume"), S("name", 1), S("omega")],
    },
    {
        "id": "clock-3", "title": "Adding up to nothing", "theorem": "z2_add_self", "mathlib": True,
        "binders": "(a : ZMod 2)", "statement": "a + a = 0",
        "learn": "On a clock of 2, every number added to itself is 0.",
        "hint": "a + a = 2 × a, and 2 is 0 here.",
        "cards": ["double", "clock", "times_zero", "plus_zero"],
        "scripts": {"double": {"name": "two_mul", "title": "Double", "art": "a + a = 2a", "kind": "theorem",
                               "text": "Something added to itself is twice it.",
                               "options": [{"label": "a + a → 2 × a", "tactic": "rw [← two_mul]"}]},
                    "clock": _clock(2, (2, 0)), "times_zero": _ZERO_MUL, "plus_zero": _ADD_ZERO},
        "solution": [S("double"), S("clock"), S("times_zero")],
    },
    {
        "id": "clock-3b", "title": "Subtraction turned round, again", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ZMod 2)", "statement": "a - b = b - a",
        "learn": "In Laws World, subtraction wasn't commutative. On a clock of 2?",
        "hint": "b + b = 0, so −b = b: taking away is adding.",
        "cards": ["minus_plus", "comm"],
        "scripts": {"minus_plus": {"name": "CharTwo.sub_eq_add", "title": "Minus is plus", "art": "a − b = a + b",
                                   "kind": "theorem",
                                   "text": "On a clock of 2, b + b = 0, so −b is b: taking away is the same as adding.",
                                   "options": [{"label": "every − → +", "tactic": "simp only [CharTwo.sub_eq_add]"}]},
                    "comm": {"name": "add_comm", "title": "Commutativity", "art": "a + b = b + a", "kind": "theorem",
                             "text": "Order doesn't matter when you add.",
                             "options": [{"label": "a + b → b + a", "tactic": "rw [add_comm]"}]}},
        "solution": [S("minus_plus"), S("comm")],
    },
    {
        "id": "clock-3c", "title": "Not subtraction, again", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b c : ZMod 2)", "statement": "a - b - c = a - (b - c)",
        "learn": "Subtraction wasn't associative either. Here?",
        "hint": "Minus is plus.",
        "cards": ["minus_plus", "assoc"],
        "scripts": {"minus_plus": {"name": "CharTwo.sub_eq_add", "title": "Minus is plus", "art": "a − b = a + b",
                                   "kind": "theorem",
                                   "text": "On a clock of 2, b + b = 0, so −b is b: taking away is the same as adding.",
                                   "options": [{"label": "every − → +", "tactic": "simp only [CharTwo.sub_eq_add]"}]},
                    "assoc": {"name": "add_assoc", "title": "Associativity", "art": "(a + b) + c = a + (b + c)",
                              "kind": "theorem", "text": "When you add three things, the brackets don't matter.",
                              "options": [{"label": "(a + b) + c → a + (b + c)", "tactic": "rw [add_assoc]"}]}},
        "solution": [S("minus_plus"), S("assoc")],
    },
    {
        "id": "clock-4", "title": "Something times something is nothing", "theorem": None, "mathlib": True,
        "binders": "", "statement": "∃ a b : ZMod 6, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0",
        "learn": "Usually, if a × b = 0 then a or b is 0. Not on every clock.",
        "hint": "Which two numbers multiply to 6?",
        "cards": ["name", "check"],
        "scripts": {"name": _name("1", "2", "3", "5", reuse=True), "check": _CHECK},
        "solution": [S("name", 1), S("name", 2), S("check")],
    },
    {
        "id": "clock-4b", "title": "Another ε", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ a : ZMod 4, a ≠ 0 ∧ a ^ 2 = 0",
        "learn": "Remember ε, not 0 but ε² = 0? There's one on a clock of 4.",
        "hint": "Which number squared is 4?",
        "cards": ["name", "check"],
        "scripts": {"name": _name("1", "2", "3"), "check": _CHECK},
        "solution": [S("name", 1), S("check")],
    },
    {
        "id": "clock-4c", "title": "Not on a clock of 5", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∀ a b : ZMod 5, a * b = 0 → a = 0 ∨ b = 0",
        "learn": "Look for two numbers, not 0, that multiply to 0 on a clock of 5. Can you?",
        "hint": "There are only 25 pairs.",
        "cards": ["all"],
        "scripts": {"all": _ALL_CASES},
        "solution": [S("all")],
    },
    {
        "id": "clock-4d", "title": "Same square", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∀ a b : ZMod 8, a ^ 2 = b ^ 2 → a = b",
        "learn": "If a² = b², must a = b? Not on a clock of 8, and not because of negatives.",
        "hint": "1² = 1. What else squares to 1?",
        "cards": ["suppose", "try", "check"],
        "scripts": _try_counter("Suppose a² = b² always gives a = b",
                                ("a = 1, b = 2", "1 2"), ("a = 1, b = 3", "1 3"), ("a = 2, b = 4", "2 4"), args=2),
        "solution": [S("suppose"), S("try", 1), S("check")],
    },
    {
        "id": "clock-5", "title": "Division without fractions", "theorem": None, "mathlib": True,
        "binders": "", "statement": "∃ x : ZMod 7, 3 * x = 1",
        "learn": "Dividing by 3 means multiplying by something that turns 3 into 1. On a clock of 7, there's a whole number that does.",
        "hint": "3 × ? lands on 1: 1, 8, 15, …",
        "cards": ["name", "check"],
        "scripts": {"name": _name("2", "3", "4", "5", "6"), "check": _CHECK},
        "solution": [S("name", 3), S("check")],
    },
    {
        "id": "clock-5b", "title": "Half", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ x : ZMod 7, 2 * x = 1",
        "learn": "What's a half, on a clock of 7?",
        "hint": "2 × ? lands on 1: 1, 8, 15, …",
        "cards": ["name", "check"],
        "scripts": {"name": _name("2", "3", "4", "5", "6"), "check": _CHECK},
        "solution": [S("name", 2), S("check")],
    },
    {
        "id": "clock-5c", "title": "Its own inverse", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ x : ZMod 7, x ≠ 1 ∧ x * x = 1",
        "learn": "1 × 1 = 1. Which other number, times itself, is 1?",
        "hint": "Think of it as −1.",
        "cards": ["name", "check"],
        "scripts": {"name": _name("2", "3", "4", "5", "6"), "check": _CHECK},
        "solution": [S("name", 4), S("check")],
    },
    {
        "id": "clock-5d", "title": "No half", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∃ x : ZMod 6, 2 * x = 1",
        "learn": "Try to find a half on a clock of 6.",
        "hint": "2 × anything is even, and the clock of 6 keeps it even.",
        "cards": ["all"],
        "scripts": {"all": _ALL_CASES},
        "solution": [S("all")],
    },
    {
        "id": "clock-6", "title": "Cancelling", "theorem": "cancel_three", "mathlib": True,
        "binders": "(a b : ZMod 7) (h : 3 * a = 3 * b)", "statement": "a = b",
        "learn": "To cancel the 3s, multiply both sides by 3's inverse: the number that turns 3 into 1.",
        "hint": "On a clock of 7, 5 × 3 = 15, which is 1.",
        "cards": ["multiply", "regroup", "add_up", "clock", "one_times", "exact"],
        "scripts": {"multiply": {"name": "congrArg", "title": "Multiply both sides", "art": "x = y ⇒ kx = ky", "kind": "power",
                                 "once": "option", "pickTitle": "Multiply both sides of h by…",
                                 "text": "If two things are equal, they're still equal after multiplying both by the same number.",
                                 "options": [{"label": f"× {k}", "tactic": f"have h' : {k} * (3 * a) = {k} * (3 * b) := by rw [h]"}
                                             for k in (2, 3, 4, 5, 6)]},
                    "regroup": {"name": "mul_assoc", "title": "Regroup", "art": "5 × (3a) = (5 × 3)a", "kind": "theorem",
                                "text": "When you multiply three things, the brackets don't matter.",
                                "options": [{"label": "in h'", "tactic": "rw [← mul_assoc, ← mul_assoc] at h'"}]},
                    "add_up": {**_ADD_UP, "options": [{"label": "in h'", "tactic": "norm_num at h'"}]},
                    "clock": _clock(7, (6, 6), (9, 2), (12, 5), (15, 1), (18, 4), at="h'"),
                    "one_times": {"name": "one_mul", "title": "One times", "art": "1 × a = a", "kind": "theorem",
                                "text": "One lot of a is a.",
                                "options": [{"label": "in h'", "tactic": "rw [one_mul, one_mul] at h'"}]}},
        "solution": [S("multiply", 3), S("regroup"), S("add_up"), S("clock", 3), S("one_times"), EXACT("h'")],
    },
    {
        "id": "clock-6b", "title": "The cancellation trap", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∀ a b : ZMod 6, 3 * a = 3 * b → a = b",
        "learn": "On a clock of 6, there's no number that turns 3 into 1. So can you cancel the 3s?",
        "hint": "3 × 1 = 3. What else does 3 × ? land on?",
        "cards": ["suppose", "try", "check"],
        "scripts": _try_counter("Suppose 3a = 3b always gives a = b",
                                ("a = 1, b = 2", "1 2"), ("a = 1, b = 3", "1 3"), ("a = 2, b = 3", "2 3"), args=2),
        "solution": [S("suppose"), S("try", 1), S("check")],
    },
    {
        "id": "clock-7", "title": "The freshman's dream", "theorem": "add_sq_z2", "mathlib": True,
        "binders": "(a b : ZMod 2)", "statement": "(a + b) ^ 2 = a ^ 2 + b ^ 2",
        "learn": "(a + b)² = a² + b² is a classic mistake. On a clock of 2, it's true.",
        "hint": "Expand the square. Where does the 2ab go?",
        "cards": ["square", "clock", "times_zero", "plus_zero"],
        "scripts": {"square": {"name": "add_sq", "title": "The square", "art": "(a + b)² = a² + 2ab + b²", "kind": "theorem",
                               "text": "You proved it in Laws World.",
                               "options": [{"label": "(a + b)² → a² + 2ab + b²", "tactic": "rw [add_sq]"}]},
                    "clock": _clock(2, (2, 0)), "times_zero": _ZERO_MUL, "plus_zero": _ADD_ZERO},
        "solution": [S("square"), S("clock"), S("times_zero"), S("plus_zero")],
    },
    {
        "id": "clock-7b", "title": "The cube", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ZMod 3)", "statement": "(a + b) ^ 3 = a ^ 3 + b ^ 3",
        "learn": "And cubes, on a clock of 3?",
        "hint": "Expand the cube: the middle terms have a 3 in front.",
        "cards": ["cube", "clock", "times_zero", "plus_zero"],
        "scripts": {"cube": {"name": "ring", "title": "The cube", "art": "(a + b)³ = a³ + 3a²b + 3ab² + b³", "kind": "theorem",
                             "text": "Multiply out (a + b)³.",
                             "options": [{"label": "(a + b)³ → a³ + 3a²b + 3ab² + b³",
                                          "tactic": "rw [show (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 by ring]"}]},
                    "clock": _clock(3, (3, 0)), "times_zero": _ZERO_MUL, "plus_zero": _ADD_ZERO},
        "solution": [S("cube"), S("clock"), S("times_zero"), S("plus_zero")],
    },
    {
        "id": "clock-7c", "title": "Fourth powers", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ZMod 2)", "statement": "(a + b) ^ 4 = a ^ 4 + b ^ 4",
        "learn": "A fourth power is a square, squared. Use your dream twice.",
        "hint": "x⁴ = (x²)².",
        "cards": ["square_square", "dream"],
        "scripts": {"square_square": {"name": "pow_mul", "title": "Square of a square", "art": "x⁴ = (x²)²", "kind": "theorem",
                                      "text": "Raising to the 4th is squaring, then squaring again.",
                                      "options": [{"label": "every x⁴ → (x²)²",
                                                   "tactic": "rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, pow_mul]"}]},
                    "dream": {"name": "add_sq_z2", "title": "The freshman's dream", "art": "(a + b)² = a² + b²",
                              "kind": "theorem", "once": "option", "pickTitle": "Which square?",
                              "text": "You proved it: on a clock of 2, (a + b)² = a² + b².",
                              "options": [{"label": "(a + b)²", "tactic": "rw [add_sq_z2 a b]"},
                                          {"label": "(a² + b²)²", "tactic": "rw [add_sq_z2 (a ^ 2) (b ^ 2)]"}]}},
        "solution": [S("square_square"), S("dream", 0), S("dream", 1)],
    },
    {
        "id": "clock-7d", "title": "Still a mistake", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∀ a b : ZMod 3, (a + b) ^ 2 = a ^ 2 + b ^ 2",
        "learn": "On a clock of 3, is the dream still true?",
        "hint": "Try small numbers.",
        "cards": ["suppose", "try", "check"],
        "scripts": _try_counter("Suppose it's always true",
                                ("a = 0, b = 1", "0 1"), ("a = 1, b = 1", "1 1"), ("a = 0, b = 0", "0 0")),
        "solution": [S("suppose"), S("try", 1), S("check")],
    },
    {
        "id": "clock-8", "title": "A strange pattern", "theorem": "fermat_five", "mathlib": True,
        "binders": "(a : ZMod 5)", "statement": "a ^ 5 = a",
        "learn": "On a clock of 5, every number to the 5th power comes back to itself. There are only five numbers: check them all.",
        "hint": "Split into every case, then check each.",
        "cards": ["cases", "check"],
        "scripts": {"cases": {"name": "rcases", "title": "Every case", "art": "a = 0, 1, 2, 3, 4", "kind": "swap",
                              "text": "a is one of the five numbers on the clock: take each in turn.",
                              "help": "You don't know which number a is, but there are only five it could be. "
                                      "Prove it for each one, and you've proved it for a.",
                              "options": [{"label": "a is 0, 1, 2, 3 or 4",
                                           "tactic": "rcases (by decide : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) a with rfl | rfl | rfl | rfl | rfl"}]},
                    "check": _CHECK},
        "solution": [S("cases"), S("check"), S("check"), S("check"), S("check"), S("check")],
    },
    {
        "id": "clock-8b", "title": "Seven", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a : ZMod 7)", "statement": "a ^ 7 = a",
        "learn": "Does the pattern hold on a clock of 7?",
        "hint": "Seven cases.",
        "cards": ["cases", "check"],
        "scripts": {"cases": {"name": "rcases", "title": "Every case", "art": "a = 0, 1, …, 6", "kind": "swap",
                              "text": "a is one of the seven numbers on the clock: take each in turn.",
                              "options": [{"label": "a is 0, 1, 2, 3, 4, 5 or 6",
                                           "tactic": "rcases (by decide : ∀ x : ZMod 7, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) a with rfl | rfl | rfl | rfl | rfl | rfl | rfl"}]},
                    "check": _CHECK},
        "solution": [S("cases")] + [S("check")] * 7,
    },
    {
        "id": "clock-8c", "title": "Six", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∀ a : ZMod 6, a ^ 6 = a",
        "learn": "And on a clock of 6?",
        "hint": "Try 2: 2⁶ = 64.",
        "cards": ["suppose", "try", "check"],
        "scripts": _try_counter("Suppose a⁶ = a always", ("a = 1", "1"), ("a = 2", "2"), ("a = 3", "3")),
        "solution": [S("suppose"), S("try", 1), S("check")],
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
        "id": "lim-1b", "title": "Not for ×", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∀ x y : ℝ, x < 3 → y < 2 → x * y < 6",
        "learn": "Inequalities add up. Do they multiply? One counterexample settles it.",
        "hint": "Real numbers can be negative.",
        "cards": ["suppose", "try", "check"],
        "scripts": {"suppose": _suppose("Suppose x < 3 and y < 2 always give x × y < 6"),
                    "try": {"name": "have", "title": "Try numbers", "art": "x, y = ?", "kind": "power", "once": "option",
                            "pickTitle": "Which x and y?", "text": "Try the claim on some numbers.",
                            "options": [{"label": "x = 2, y = 1", "tactic": "have h' := h 2 1 (by norm_num) (by norm_num)"},
                                        {"label": "x = 2.9, y = 1.9", "tactic": "have h' := h 2.9 1.9 (by norm_num) (by norm_num)"},
                                        {"label": "x = −10, y = −10", "tactic": "have h' := h (-10) (-10) (by norm_num) (by norm_num)"}]},
                    "check": {"name": "norm_num", "title": "Check it", "art": "100 < 6?", "kind": "finish",
                              "text": "Check a fact about actual numbers: if it's false, you've found the clash.",
                              "options": [{"label": "h' is false", "tactic": "exact absurd h' (by norm_num)"}]}},
        "solution": [S("suppose"), S("try", 2), S("check")],
    },
    {
        "id": "lim-dist", "title": "Distance", "theorem": None, "mathlib": True,
        "binders": "(x : ℝ) (h : |x - 5| < 1)", "statement": "4 < x",
        "learn": "|x − 5| is the distance from x to 5. Less than 1 means x is between 4 and 6.",
        "hint": "Spell out the distance, then take it apart.",
        "cards": ["distance", "apart", "linarith"],
        "scripts": {"distance": {"name": "abs_lt", "title": "Distance", "art": "|d| < ε ⇔ −ε < d < ε", "kind": "mirror",
                                 "text": "Within ε of 0 means between −ε and ε.",
                                 "help": "|x − 5| is how far x is from 5, whichever side it's on. "
                                         "|x − 5| < 1 says x − 5 is between −1 and 1.",
                                 "options": [{"label": "in h", "tactic": "rw [abs_lt] at h"}]},
                    "apart": _apart("h: −1 < x − 5, and x − 5 < 1", "obtain ⟨h1, h2⟩ := h")},
        "solution": [S("distance"), S("apart"), S("linarith")],
    },
    {
        "id": "lim-dist-b", "title": "Within 1", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(x : ℝ) (h1 : 4 < x) (h2 : x < 6)", "statement": "|x - 5| < 1",
        "learn": "The other way: between 4 and 6 means within 1 of 5.",
        "hint": "Spell out the distance in the goal, then prove each half.",
        "cards": ["distance", "split", "linarith"],
        "scripts": {"distance": {"name": "abs_lt", "title": "Distance", "art": "|d| < ε ⇔ −ε < d < ε", "kind": "mirror",
                                 "text": "Within ε of 0 means between −ε and ε.",
                                 "options": [{"label": "in the goal", "tactic": "rw [abs_lt]"}]},
                    "split": {"name": "constructor", "title": "Split", "art": "A ∧ B", "kind": "power",
                              "text": "To prove A and B, prove each.", "when": {"goal": "∧"},
                              "options": [{"label": "two goals", "tactic": "constructor"}]}},
        "solution": [S("distance"), S("split"), S("linarith"), S("linarith")],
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
        "id": "lim-2b", "title": "Eventually", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a : ℕ → ℝ) (h : ∀ n ≥ 10, a n = 7)", "statement": "TendsTo a 7",
        "learn": "A limit doesn't care how a sequence starts: only where it ends up.",
        "hint": "From the 10th term on, every term is 7.",
        "cards": ["unfold", "intro", "use_N", "use_h", "simp", "exact"],
        "scripts": {"use_N": {"name": "use", "title": "Pick N", "art": "∃ N", "kind": "swap", "pickTitle": "Which N?",
                              "text": "Name the N that wins.",
                              "options": [{"label": "N = 0", "tactic": "use 0"}, {"label": "N = 10", "tactic": "use 10"}]},
                    "use_h": {"name": "rw", "title": "Use h", "art": "a n = 7", "kind": "swap",
                              "text": "From the 10th term on, aₙ is 7.",
                              "options": [{"label": "a n → 7", "tactic": "rw [h n hn]"}]}},
        "solution": [S("unfold"), INTRO("ε", "hε"), S("use_N", 1), INTRO("n", "hn"), S("use_h"), S("simp"), EXACT("hε")],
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
        "id": "lim-3b", "title": "One step on", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a : ℕ → ℝ) (t : ℝ) (h : TendsTo a t)", "statement": "TendsTo (fun n => a (n + 1)) t",
        "learn": "Skip the first term. Same limit?",
        "hint": "h's N works: if n ≥ N then n + 1 ≥ N too.",
        "cards": ["unfold", "intro", "ask_h", "use_N", "apply_hN"],
        "scripts": {"ask_h": {"name": "obtain", "title": "Ask h", "art": "ε ↦ N", "kind": "swap", "pickTitle": "Ask h with which ε?",
                              "text": "A limit you know is a promise: for any ε > 0, there's an N after which every term stays within ε.",
                              "options": [{"label": "h with ε", "tactic": "obtain ⟨N, hN⟩ := h ε hε"}]},
                    "use_N": {"name": "use", "title": "Pick N", "art": "∃ N", "kind": "swap", "pickTitle": "Which N?",
                              "text": "Name the N that wins.",
                              "options": [{"label": "N = h's N", "tactic": "use N"}]},
                    "apply_hN": {"name": "exact", "title": "Use hN", "art": "hN n hn", "kind": "finish",
                                 "pickTitle": "Use hN at which term?",
                                 "text": "What's true for every term from N on is true for any one of them.",
                                 "options": [{"label": "hN at n", "tactic": "exact hN n hn"},
                                             {"label": "hN at n + 1", "tactic": "exact hN (n + 1) (by omega)"}]}},
        "solution": [S("unfold"), INTRO("ε", "hε"), S("ask_h"), S("use_N"), INTRO("n", "hn"), S("apply_hN", 1)],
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
        "id": "lim-4b", "title": "Standing on shoulders", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "TendsTo (fun n => 1 / (n : ℝ) + 5) 5",
        "learn": "No ε needed: put together limits you've already proved.",
        "hint": "1/n → 0. Add 5.",
        "cards": ["one_div", "promise", "tidy"],
        "scripts": {"one_div": {"name": "tendsTo_one_div", "title": "1/n → 0", "art": "1/n → 0", "kind": "theorem",
                                "text": "You proved it: 1/n tends to 0.",
                                "options": [{"label": "1/n → 0", "tactic": "have h := tendsTo_one_div"}]},
                    "promise": {"name": "tendsTo_add_const", "title": "A promise", "art": "aₙ + c → t + c", "kind": "theorem",
                                "text": "You proved it: add c to a sequence, and its limit goes up by c.",
                                "options": [{"label": "1/n + 5 → 0 + 5", "tactic": "have h2 := tendsTo_add_const _ _ 5 h"}]},
                    "tidy": {"name": "simpa", "title": "Tidy", "art": "0 + 5 = 5", "kind": "finish",
                             "text": "Tidy up a fact until it's exactly the goal.",
                             "options": [{"label": "h2 is the goal", "tactic": "simpa using h2"}]}},
        "solution": [S("one_div"), S("promise"), S("tidy")],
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
    {
        "id": "lim-5b", "title": "Twice", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a : ℕ → ℝ) (t : ℝ) (h : TendsTo a t)", "statement": "TendsTo (fun n => a n + a n) (t + t)",
        "learn": "A theorem about two sequences works when they're the same one.",
        "hint": "Half each, with a for both.",
        "cards": ["add_lim", "promise"],
        "scripts": {"add_lim": {"name": "tendsTo_add", "title": "Half each", "art": "aₙ + bₙ → s + t", "kind": "theorem",
                                "text": "You proved it: add two sequences, and you add their limits.",
                                "options": [{"label": "a and a", "tactic": "exact tendsTo_add a a t t h h"}]},
                    "promise": {"name": "tendsTo_add_const", "title": "A promise", "art": "aₙ + c → t + c", "kind": "theorem",
                                "text": "You proved it: add c to a sequence, and its limit goes up by c.",
                                "options": [{"label": "a plus t", "tactic": "exact tendsTo_add_const a t t h"}]}},
        "solution": [S("add_lim")],
    },
    {
        "id": "lim-6", "title": "Only one limit", "theorem": "limit_unique", "mathlib": True,
        "binders": "(a : ℕ → ℝ) (s t : ℝ) (hs : TendsTo a s) (ht : TendsTo a t)", "statement": "s = t",
        "learn": "A sequence can't settle near two different numbers: late enough, it would have to be close to both.",
        "hint": "Suppose s ≠ t. Ask both limits for half the gap, go far enough for both, and the triangle says the gap is less than itself.",
        "cards": ["suppose", "gap", "unfold", "ask_hs", "ask_ht", "at_n", "triangle", "linarith"],
        "scripts": {"suppose": {"name": "by_contra", "title": "Suppose not", "art": "s ≠ t…", "kind": "power",
                                "text": "Suppose the goal is false, and find the clash.",
                                "help": "To prove s = t, suppose s ≠ t and show that's impossible.",
                                "options": [{"label": "Suppose s ≠ t", "tactic": "by_contra hne"}]},
                    "gap": {"name": "abs_pos", "title": "The gap", "art": "s ≠ t ⇒ |s − t| > 0", "kind": "theorem",
                            "text": "Two different numbers are some distance apart.",
                            "options": [{"label": "half the gap, |s − t| / 2, is > 0",
                                         "tactic": "have hε : |s - t| / 2 > 0 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith"}]},
                    "ask_hs": {"name": "obtain", "title": "Ask hs", "art": "ε ↦ N₁", "kind": "swap", "pickTitle": "Ask hs with which ε?",
                               "text": "A limit you know is a promise: for any ε > 0, there's an N after which every term stays within ε.",
                               "options": [{"label": "hs with the gap", "tactic": "obtain ⟨N₁, h₁⟩ := hs |s - t| (by linarith)"},
                                           {"label": "hs with half the gap", "tactic": "obtain ⟨N₁, h₁⟩ := hs (|s - t| / 2) hε"}]},
                    "ask_ht": {"name": "obtain", "title": "Ask ht", "art": "ε ↦ N₂", "kind": "swap", "pickTitle": "Ask ht with which ε?",
                               "text": "A limit you know is a promise: for any ε > 0, there's an N after which every term stays within ε.",
                               "options": [{"label": "ht with the gap", "tactic": "obtain ⟨N₂, h₂⟩ := ht |s - t| (by linarith)"},
                                           {"label": "ht with half the gap", "tactic": "obtain ⟨N₂, h₂⟩ := ht (|s - t| / 2) hε"}]},
                    "at_n": {"name": "have", "title": "Far enough", "art": "n = max N₁ N₂", "kind": "swap",
                             "pickTitle": "Apply which promise?",
                             "text": "Take a term late enough for both promises: n = max N₁ N₂.",
                             "options": [{"label": "h₁ at max N₁ N₂", "tactic": "have k₁ := h₁ (max N₁ N₂) (le_max_left _ _)"},
                                         {"label": "h₂ at max N₁ N₂", "tactic": "have k₂ := h₂ (max N₁ N₂) (le_max_right _ _)"}]},
                    "triangle": {"name": "abs_sub_le", "title": "Triangle", "art": "|s − t| ≤ |s − x| + |x − t|", "kind": "theorem",
                                 "text": "Going from s to t via x is never shorter than going straight.",
                                 "options": [{"label": "|s − t| ≤ |aₙ − s| + |aₙ − t|",
                                              "tactic": "have tri := abs_sub_le s (a (max N₁ N₂)) t; rw [abs_sub_comm s (a (max N₁ N₂))] at tri"}]}},
        "solution": [S("suppose"), S("gap"), S("unfold"), S("ask_hs", 1), S("ask_ht", 1), S("at_n", 0), S("at_n", 1),
                     S("triangle"), S("linarith")],
    },
    {
        "id": "lim-6b", "title": "Constant again", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(c t : ℝ) (h : TendsTo (fun _ => c) t)", "statement": "t = c",
        "learn": "If c, c, c, … tends to t, what is t? Two of your theorems answer it.",
        "hint": "c, c, c, … tends to c. And a sequence has only one limit.",
        "cards": ["const", "unique"],
        "scripts": {"const": {"name": "tendsTo_const", "title": "The ε–N game", "art": "c, c, c, … → c", "kind": "theorem",
                              "text": "You proved it: a constant sequence tends to its constant.",
                              "options": [{"label": "c, c, c, … → c", "tactic": "have hc := tendsTo_const c"}]},
                    "unique": {"name": "limit_unique", "title": "Only one limit", "art": "→ s, → t ⇒ s = t", "kind": "finish",
                               "text": "You proved it: a sequence has only one limit.",
                               "options": [{"label": "h and hc: so t = c", "tactic": "exact limit_unique _ _ _ h hc"}]}},
        "solution": [S("const"), S("unique")],
    },
]

# Plain-language explanations for the Limits World's cards, shown when you
# pick one up, and how each card behaves in the hand.
_LIMIT_HELP = {
    "use_N": "∃ N, … means \"there is some N such that …\". Name one: the goal then asks you to show it works.",
    "ask_h": "h promises: for any ε > 0 there's an N after which the sequence is within ε of its limit. Ask "
             "it, and its N and promise (hN) join You.",
    "ask_ha": "ha is a limit you already know: give it any ε > 0 and it hands back an N₁ after which aₙ is within "
              "that ε of s. Which ε do you ask it for?",
    "ask_hb": "hb is a limit you already know: give it any ε > 0 and it hands back an N₂ after which bₙ is within "
              "that ε of t. Which ε do you ask it for?",
    "cancel": "(x + c) − (y + c) is just x − y: adding c to both and then subtracting changes nothing.",
    "apply_hN": "hN promises that every n from N onwards is close enough. Your n is one of those, so the promise "
                "covers it — and that's exactly the goal.",
    "archimedes": "You want N so large that 1/N is smaller than ε. Some whole number beats any real number: which "
                  "should N beat?",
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

# (worlds in files of their own: worlds/)
from worlds import bridges, hotel, machine, order, staircase, vector  # noqa: E402

_WORLDS = [(w, lv) for w, lv in [
    ("Laws World", _LAWS_WORLD),
    ("Parity World", _PARITY_WORLD),
    ("Clockwork World", _CLOCK_WORLD),
    ("Machine World", machine.WORLD),
    ("Hotel World", hotel.WORLD),
    ("Order World", order.WORLD),
    ("Staircase World", staircase.WORLD),
    ("Bridges World", bridges.WORLD),
    ("Vector World", vector.WORLD),
    ("Limits World", _LIMITS_WORLD),
] if lv]

# The map: a main road everyone walks, in order, and a few side worlds off
# it to take or skip (like a course's core and its electives).
WORLD_CORE = ["Laws World", "Parity World", "Machine World", "Order World", "Staircase World",
              "Vector World", "Limits World"]
WORLD_SIDE = {"Clockwork World": "Parity World", "Hotel World": "Machine World", "Bridges World": "Staircase World"}
WORLD_DEPS = {b: [a] for a, b in zip(WORLD_CORE, WORLD_CORE[1:])} | {w: [a] for w, a in WORLD_SIDE.items()}
WORLD_DEPS = {w: [a for a in after if any(a == x for x, _ in _WORLDS)]
              for w, after in WORLD_DEPS.items() if any(w == x for x, _ in _WORLDS)}

# What each world is about, for the map.
WORLD_BLURBS = {
    "Laws World": "Where the laws of arithmetic come from, and where they break.",
    "Parity World": "Even and odd, all the way to why √2 isn't a fraction.",
    "Clockwork World": "Arithmetic on a clock, where 12 is 0.",
    "Machine World": "Functions as machines: chain them, compare them, run them backwards.",
    "Hotel World": "An infinite hotel that's full, yet always has room.",
    "Order World": "Proving one thing is bigger than another.",
    "Staircase World": "Sequences built one step at a time.",
    "Bridges World": "Places joined by roads, and Königsberg's seven bridges.",
    "Vector World": "Arrows in the plane, up to Pythagoras.",
    "Limits World": "What \"as close as you like\" means, exactly.",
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
    # (a bonus level: the next bonus off the same level, if there's one)
    _sib = next((x[2]["id"] for x in _ALL[_k + 1:] if _parent and x[4] == _parent), None)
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
        **({"next_bonus": _sib} if _sib else {}),
        **({"branch": _branch[0]} if _branch else {}),
        # (every bonus off it, with its title, for the win screen's buttons)
        **({"branches": [{"id": b, "title": next(x[2]["title"] for x in _ALL if x[2]["id"] == b)} for b in _branch]}
           if _branch else {}),
    }
    if _lvl["theorem"]:
        THEOREMS.setdefault(_lvl["theorem"], []).append(
            {"binders": _lvl["binders"], "statement": _lvl["statement"], "position": _k, "level": _lvl["id"],
             "base": base(_lvl)})

# What the named facts and objects are, in a few words, shown beside them
# (a level's own "notes" win). By world, for names a world always uses the
# same way, then by level.
_WORLD_NOTES = {
    "Machine World": {"hf": "f's rule", "hg": "g's rule"},
    "Staircase World": {"h0": "the first step", "h1": "the second step", "hs": "the rule for the next step"},
    "Bridges World": {"G": "the map: places and roads", "V": "the places"},
}
_KONIGSBERG = {"bridge": "bridge i: its two ends", "hb": "where each bridge goes", "deg": "bridges at each place",
                  "hdeg": "deg v counts bridges at v"}
_LEVEL_NOTES = {
    "machine-7": {"hf": "f never gives two inputs one output", "hg": "nor does g"},
    "machine-8": {"hf": "f pairs inputs and outputs perfectly", "hg": "so does g"},
    "bridges-2": {"hab": "a road a–b", "hbc": "a road b–c", "hcd": "a road c–d", "hae": "a road a–e"},
    "bridges-2b": {"side": "which side of the river", "h_edge": "no road crosses the river",
                   "ha": "a is on one side", "hb": "b is on the other"},
    "bridges-3": {"h1": "a route u to v", "h2": "a route v to w"},
    "bridges-6": {"ins": "times you arrive", "outs": "times you leave", "deg": "roads at the place",
                  "hpass": "you leave as often as you arrive", "hdeg": "deg counts both"},
    "bridges-7": _KONIGSBERG,
    "bridges-8": {**_KONIGSBERG, "Trail": "a walk crossing each bridge once", "pairing": "only its two ends can be odd"},
    "bridges-8b": {**_KONIGSBERG, "Circuit": "a round trip crossing each bridge once", "all_even": "a round trip makes every place even"},
    "bridges-8c": {**_KONIGSBERG, "deg'": "deg' i v: bridges at v once bridge i is gone", "hdeg'": "what deg' counts"},
    "stair-6b": {"T": "the triangle numbers"},
}
for _k, _l in LEVELS.items():
    _n = {**_WORLD_NOTES.get(_l["world"], {}), **_LEVEL_NOTES.get(_k, {}), **_l.get("notes", {})}
    if _n:
        _l["notes"] = _n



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
                "caption": "Real maths as cards: every theorem you prove joins your hand.",
                "cover": "img/leancards-cover.svg",  # (ours is served from static/)
                "introduction": "Real maths as cards, every step checked by Lean."}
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
# — and its quiz (asked before you start) and tour (the paw's walk-through).
# (see docs/stories.md). A story's refreshers, [[name]] or [[name|level-id]],
# are resolved here to the level that proved it — its place and recap, for
# the tooltip.
_STORY_DIR = os.path.join(gameimport.ROOT, "stories")
for _f in sorted(os.listdir(_STORY_DIR)) if os.path.isdir(_STORY_DIR) else []:
    if _f.endswith(".json"):
        for _lid, _s in gameimport.read_json(os.path.join(_STORY_DIR, _f)).items():
            if _lid in LEVELS:
                LEVELS[_lid].update({k: _s[k] for k in ("story", "recap", "popup", "quiz", "tour") if k in _s})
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
        deps = [(a, b) for b, after in WORLD_DEPS.items() for a in after]
        side = [w for w in WORLD_SIDE if w in WORLD_DEPS]
        return {**BUILTIN_GAME, "worlds": worlds, "dependencies": deps, "side": side}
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
