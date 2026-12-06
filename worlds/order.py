"""Order World: see levels.py for the format; stories in stories/leancards-order.json.

Inequalities on the real numbers: what you can do to both sides, chaining
them, when multiplying flips them, why a square is never negative, the
triangle inequality, and the boss: a² + b² ≥ 2ab, from the hidden square
(a − b)². The "Multiply both sides" card always asks for the multiplier's
sign: the side condition appears as a goal of its own, first in line.
"Add up" (linarith) is dealt only once chaining given facts isn't the point.
"""
from levels import S, EXACT, _EXPAND

# ---------- cards ----------


def _both(*opts):
    """Do the same to both sides of a fact."""
    return {"name": "have", "title": "Both sides", "art": "a ≤ b ⇒ a + c ≤ b + c", "kind": "swap", "reuse": True,
            "pickTitle": "Do what to both sides?",
            "text": "Add or take away the same amount on both sides: the order stays the same.",
            "help": "If a ≤ b, then a + c ≤ b + c: lift both sides by the same amount and the lower one is still "
                    "lower. Taking away the same amount works too. The new fact is called h2.",
            "options": [{"label": label, "tactic": f"have h2 := {term}"} for label, term in opts]}


def _via(*opts):
    """Go via a middle point: one ≤ goal becomes two."""
    return {"name": "trans", "title": "Go via", "art": "a ≤ b ≤ c", "kind": "split", "reuse": True,
            "pickTitle": "Go via which?",
            "text": "To show a ≤ d, find something in between: show a ≤ b, then b ≤ d.",
            "help": "If a ≤ b and b ≤ c, then a ≤ c: a chain of steps, each going up (or staying level), "
                    "ends higher than it started. Pick the stepping stone in the middle: you get two goals, "
                    "one for each step.",
            "options": [{"label": label, "tactic": tactic} for label, tactic in opts]}


def _multiply(*opts):
    """Multiply both sides of a fact: keep the direction (needs c ≥ 0) or
    flip it (needs c ≤ 0). The sign condition becomes the first goal."""
    def tactic(fact, c, keep):
        cond = f"(0 : ℝ) ≤ {c}" if keep else f"({c} : ℝ) ≤ 0"
        lemma = "mul_le_mul_of_nonneg_left" if keep else "mul_le_mul_of_nonpos_left"
        return f"(have h2 := {lemma} {fact} (?_ : {cond}); pick_goal 2)"
    return {"name": "mul_le_mul", "title": "Multiply both sides", "art": "a ≤ b ⇒ c·a ≤ c·b  (c ≥ 0)",
            "kind": "swap", "reuse": True, "pickTitle": "Multiply which fact, by what?",
            "text": "Multiply both sides by the same number. A positive number keeps the order; a negative one flips it.",
            "help": "2 < 3, and doubling both gives 4 < 6: same order. But times −1 gives −2 and −3, and now "
                    "−2 is the bigger one: multiplying by a negative number flips the order. So this card always "
                    "asks for the sign. Keep the order and you must prove c ≥ 0; flip it and you must prove "
                    "c ≤ 0. That proof comes first, as a goal of its own. The new fact is called h2.",
            "options": [{"label": label, "tactic": tactic(fact, c, keep)} for label, fact, c, keep in opts]}


_CHECK = {"name": "norm_num", "title": "Check", "art": "0 ≤ 2 ✓", "kind": "finish", "reuse": True,
          "text": "Check a statement about actual numbers.",
          "help": "Check works out a statement with no unknowns in it, like −2 ≤ 0 or (−2)² < (−1)², and "
                  "finishes the goal if it's true. If it's false, you're left with False: there's no way on.",
          "options": [{"label": "check it", "tactic": "norm_num"}]}

_ADD_UP = {"name": "linarith", "title": "Add up", "art": "a ≤ b, c ≤ d ⊢ a + c ≤ b + d", "kind": "finish",
           "reuse": True,
           "text": "Finish when the goal follows from your facts by adding them up.",
           "help": "Add up puts together the moves you know: adding facts, adding or taking away the same thing "
                   "on both sides, chaining, multiplying by actual positive numbers. If the goal follows from your "
                   "facts that way, it's done. It can't multiply two unknowns together: x × x is just a "
                   "thing to it, and it knows nothing about it.",
           "options": [{"label": "linarith", "tactic": "linarith"}]}


def _pick(*ws):
    """Name a number for a "there are numbers…" goal (one at a time)."""
    return {"name": "use", "title": "Name it", "art": "∃ a", "kind": "power", "flies": True, "reuse": True,
            "pickTitle": "Which number?", "text": "Show there are such numbers by naming them, one at a time.",
            "help": "The goal says there are numbers with some property. Prove it by naming them: the goal then "
                    "asks you to show your numbers work. One counterexample is enough to break a rule.",
            "when": {"goal": "^∃"},
            "options": [{"label": w.replace("-", "−"), "tactic": f"refine ⟨{w}, ?_⟩"} for w in ws]}


_SQUARES = {"name": "sq_nonneg_order", "title": "Never negative", "art": "0 ≤ x²", "kind": "theorem",
            "pickTitle": "Which square?",
            "text": "You proved it: no square is negative. Pick what to square.",
            "help": "Any real number squared is at least 0. That's true whatever you square: a, a + b, a − b… "
                    "Picking the right thing to square is the whole trick."}


def _squares(*xs):
    return {**_SQUARES, "options": [{"label": f"0 ≤ ({x.replace('-', '−')})²" if " " in x else f"0 ≤ {x}²",
                                     "tactic": f"have h := sq_nonneg_order ({x})"} for x in xs]}


_ASSUME = {"name": "intro", "title": "Assume", "art": "A → B", "kind": "power", "reuse": True,
           "text": "To prove \"if A then B\", assume A and prove B.", "when": {"goal": "→"},
           "options": [{"label": "assume it", "tactic": "intro h"}]}
_BOTH_WAYS = {"name": "constructor", "title": "Both ways", "art": "A ↔ B", "kind": "power",
              "text": "A ↔ B means A gives B, and B gives A. Prove each.", "when": {"goal": "↔"},
              "help": "\"A ↔ B\" (A if and only if B) is two statements: if A then B, and if B then A. "
                      "You get one goal for each.",
              "options": [{"label": "two goals", "tactic": "constructor"}]}

# ---------- levels ----------

WORLD = [
    {
        "id": "order-1", "title": "Both sides", "theorem": None, "mathlib": True,
        "binders": "(a b c : ℝ) (h : a ≤ b)", "statement": "a + c ≤ b + c",
        "learn": "Add the same amount to both sides of an inequality, and the order stays the same.",
        "hint": "Add c to both sides of h.",
        "cards": ["both", "exact"],
        "scripts": {"both": _both(("h: add c to both sides", "add_le_add_left h c"),
                                  ("h: take c from both sides", "sub_le_sub_right h c"))},
        "solution": [S("both", 0), EXACT("h2")],
    },
    {
        "id": "order-1b", "title": "Take it away", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b c : ℝ) (h : a + c ≤ b + c)", "statement": "a ≤ b",
        "learn": "The other way: the same amount on both sides can be taken away again.",
        "hint": "Take c from both sides of h, then cancel.",
        "cards": ["both", "cancel", "exact"],
        "scripts": {"both": _both(("h: add c to both sides", "add_le_add_left h c"),
                                  ("h: take c from both sides", "sub_le_sub_right h c")),
                    "cancel": {"name": "add_sub_cancel_right", "title": "Cancel", "art": "x + c − c = x",
                               "kind": "theorem", "text": "Adding c, then taking it away, changes nothing.",
                               "options": [{"label": "in h2: … + c − c → …",
                                            "tactic": "rw [add_sub_cancel_right, add_sub_cancel_right] at h2"}]}},
        "solution": [S("both", 1), S("cancel"), EXACT("h2")],
    },
    {
        "id": "order-2", "title": "Stepping stones", "theorem": None, "mathlib": True,
        "binders": "(a b c d : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d)", "statement": "a ≤ d",
        "learn": "Inequalities chain: if a ≤ b and b ≤ c, then a ≤ c. To get far, go via the points in between.",
        "hint": "Go via b. Then from b to d, go via c.",
        "cards": ["via", "exact"],
        "scripts": {"via": _via(("via b", "refine le_trans (b := b) ?_ ?_"),
                                ("via c", "refine le_trans (b := c) ?_ ?_"))},
        "solution": [S("via", 0), EXACT("h1"), S("via", 1), EXACT("h2"), EXACT("h3")],
    },
    {
        "id": "order-2b", "title": "One strict step", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b c : ℝ) (h1 : a ≤ b) (h2 : b < c)", "statement": "a < c",
        "learn": "A chain with one strict step (<) in it is strict all the way.",
        "hint": "Go via b. Which step is the strict one?",
        "cards": ["via", "exact"],
        "scripts": {"via": _via(("via b: a < b, then b < c", "refine lt_trans (b := b) ?_ ?_"),
                                ("via b: a ≤ b, then b < c", "refine lt_of_le_of_lt (b := b) ?_ ?_"),
                                ("via b: a < b, then b ≤ c", "refine lt_of_lt_of_le (b := b) ?_ ?_"))},
        "solution": [S("via", 1), EXACT("h1"), EXACT("h2")],
    },
    {
        "id": "order-3", "title": "The flip", "theorem": None, "mathlib": True,
        "binders": "(a b : ℝ) (h : a ≤ b)", "statement": "-2 * b ≤ -2 * a",
        "learn": "Multiplying both sides by a positive number keeps the order. By a negative number, it flips.",
        "hint": "Multiply h by −2. Which way round must it come out?",
        "cards": ["multiply", "check", "exact"],
        "scripts": {"multiply": _multiply(("h × 2, keep the order (needs 0 ≤ 2)", "h", "2", True),
                                          ("h × (−2), keep the order (needs 0 ≤ −2)", "h", "-2", True),
                                          ("h × (−2), flip it (needs −2 ≤ 0)", "h", "-2", False)),
                    "check": _CHECK},
        "solution": [S("multiply", 2), S("check"), EXACT("h2")],
    },
    {
        "id": "order-3b", "title": "Mirror", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ℝ) (h : a ≤ b)", "statement": "-b ≤ -a",
        "learn": "Taking the negative is multiplying by −1. So it flips the order too.",
        "hint": "Multiply h by −1, then tidy −1 × b into −b.",
        "cards": ["multiply", "check", "tidy", "exact"],
        "scripts": {"multiply": _multiply(("h × (−1), keep the order (needs 0 ≤ −1)", "h", "-1", True),
                                          ("h × (−1), flip it (needs −1 ≤ 0)", "h", "-1", False)),
                    "check": _CHECK,
                    "tidy": {"name": "neg_one_mul", "title": "Minus one times", "art": "−1 × x = −x", "kind": "theorem",
                             "text": "−1 times something is its negative.",
                             "options": [{"label": "in h2: −1 × … → −…", "tactic": "rw [neg_one_mul, neg_one_mul] at h2"}]}},
        "solution": [S("multiply", 1), S("check"), S("tidy"), EXACT("h2")],
    },
    {
        "id": "order-3c", "title": "The square trap", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ a b : ℝ, a < b ∧ ¬ (a ^ 2 < b ^ 2)",
        "learn": "If a < b, is a² < b²? It sounds right. Find numbers where it's wrong.",
        "hint": "Squaring is multiplying, and negative numbers flip things.",
        "cards": ["name", "check"],
        "scripts": {"name": _pick("1", "2", "-2", "-1"), "check": _CHECK},
        "solution": [S("name", 2), S("name", 3), S("check")],
    },
    {
        "id": "order-3d", "title": "The upside-down trap", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a < b ∧ ¬ (1 / a > 1 / b)",
        "learn": "2 < 4, and 1/2 > 1/4: turning fractions upside down flips the order. Always?",
        "hint": "Try one negative number and one positive.",
        "cards": ["name", "check"],
        "scripts": {"name": _pick("1", "2", "4", "-1"), "check": _CHECK},
        "solution": [S("name", 3), S("name", 0), S("check")],
    },
    {
        "id": "order-4", "title": "Never negative", "theorem": "sq_nonneg_order", "mathlib": True,
        "binders": "(x : ℝ)", "statement": "0 ≤ x ^ 2",
        "learn": "A square is never negative. Positive times positive is positive, and negative times negative too: "
                 "the flip.",
        "hint": "x² = x × x. Is x ≥ 0 or ≤ 0? Either way, multiply hx by x.",
        "cards": ["square", "cases", "multiply", "times_zero", "exact"],
        "scripts": {"square": {"name": "sq", "title": "Square", "art": "x² = x × x", "kind": "theorem",
                               "text": "Squaring is multiplying by itself.",
                               "options": [{"label": "x² → x × x", "tactic": "rw [sq]"}]},
                    "cases": {"name": "le_total", "title": "Which side of 0?", "art": "0 ≤ x ∨ x ≤ 0", "kind": "swap",
                              "text": "Every number is ≥ 0 or ≤ 0: take each case in turn.",
                              "help": "You don't know whether x is positive or negative. So deal with both: "
                                      "one goal where hx says 0 ≤ x, one where hx says x ≤ 0.",
                              "options": [{"label": "x ≥ 0, or x ≤ 0", "tactic": "rcases le_total 0 x with hx | hx"}]},
                    "multiply": _multiply(("hx × x, keep the order (needs 0 ≤ x)", "hx", "x", True),
                                          ("hx × x, flip it (needs x ≤ 0)", "hx", "x", False)),
                    "times_zero": {"name": "mul_zero", "title": "Times zero", "art": "x × 0 = 0", "kind": "theorem",
                                   "text": "Anything times zero is zero.",
                                   "options": [{"label": "in h2: x × 0 → 0", "tactic": "rw [mul_zero] at h2"}]}},
        "solution": [S("square"), S("cases"), S("multiply", 0), EXACT("hx"), S("times_zero"), EXACT("h2"),
                     S("multiply", 1), EXACT("hx"), S("times_zero"), EXACT("h2")],
    },
    {
        "id": "order-4b", "title": "Only zero", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(x : ℝ)", "statement": "x ^ 2 = 0 ↔ x = 0",
        "learn": "Which number squares to 0? On a clock of 4, 2² = 0. Not here: if a product is 0, one factor is 0.",
        "hint": "Both ways. If x × x = 0, then x = 0 or x = 0.",
        "cards": ["both_ways", "assume", "square", "zero_product", "cases", "swap", "check", "exact"],
        "scripts": {"both_ways": _BOTH_WAYS, "assume": _ASSUME,
                    "square": {"name": "sq", "title": "Square", "art": "x² = x × x", "kind": "theorem",
                               "text": "Squaring is multiplying by itself.",
                               "options": [{"label": "in h: x² → x × x", "tactic": "rw [sq] at h"}]},
                    "zero_product": {"name": "mul_eq_zero", "title": "Zero product", "art": "a × b = 0 ⇔ a = 0 ∨ b = 0",
                                     "kind": "theorem",
                                     "text": "Two real numbers multiply to 0 only if one of them is 0.",
                                     "help": "On a clock of 6, 2 × 3 = 0. Real numbers never do that: if a × b = 0, "
                                             "then a = 0 or b = 0.",
                                     "options": [{"label": "in h", "tactic": "rw [mul_eq_zero] at h"}]},
                    "cases": {"name": "rcases", "title": "Which is it?", "art": "A ∨ B ⇒ A | B", "kind": "swap",
                              "text": "A fact says \"A or B\": take each case in turn.",
                              "options": [{"label": "h: x = 0, or x = 0", "tactic": "rcases h with h | h"}]},
                    "swap": {"name": "rw", "title": "Swap in", "art": "x → 0", "kind": "swap",
                             "text": "Swap x for what it equals.",
                             "options": [{"label": "x → 0", "tactic": "rw [h]"}]},
                    "check": _CHECK},
        "solution": [S("both_ways"), S("assume"), S("square"), S("zero_product"), S("cases"), EXACT("h"), EXACT("h"),
                     S("assume"), S("swap"), S("check")],
    },
    {
        "id": "order-5", "title": "The long way round", "theorem": "abs_add_order", "mathlib": True,
        "binders": "(a b : ℝ)", "statement": "|a + b| ≤ |a| + |b|",
        "learn": "|x| is the size of x, ignoring its sign: x is somewhere between −|x| and |x|. "
                 "Add the bounds for a and for b.",
        "hint": "Spell out the size in the goal: two inequalities. Bound a and b both ways, split, and add up.",
        "cards": ["size", "bounds", "split", "add_up"],
        "scripts": {"size": {"name": "abs_le", "title": "Size", "art": "|x| ≤ y ⇔ −y ≤ x ≤ y", "kind": "mirror",
                             "text": "Size at most y means between −y and y.",
                             "help": "|x| is how far x is from 0, whichever side it's on: |3| = |−3| = 3. "
                                     "So |x| ≤ y says x is no further than y from 0: −y ≤ x and x ≤ y.",
                             "options": [{"label": "in the goal", "tactic": "rw [abs_le]"}]},
                    "bounds": {"name": "abs_le", "title": "Between", "art": "−|x| ≤ x ≤ |x|", "kind": "theorem",
                               "once": "option", "pickTitle": "Bound which number?",
                               "text": "Every number is between minus its size and its size.",
                               "options": [{"label": "−|a| ≤ a ≤ |a|",
                                            "tactic": "obtain ⟨ha1, ha2⟩ : -|a| ≤ a ∧ a ≤ |a| := ⟨neg_abs_le a, le_abs_self a⟩"},
                                           {"label": "−|b| ≤ b ≤ |b|",
                                            "tactic": "obtain ⟨hb1, hb2⟩ : -|b| ≤ b ∧ b ≤ |b| := ⟨neg_abs_le b, le_abs_self b⟩"}]},
                    "split": {"name": "constructor", "title": "Split", "art": "A ∧ B", "kind": "power",
                              "text": "To prove A and B, prove each.", "when": {"goal": "∧"},
                              "options": [{"label": "two goals", "tactic": "constructor"}]},
                    "add_up": _ADD_UP},
        "solution": [S("size"), S("bounds", 0), S("bounds", 1), S("split"), S("add_up"), S("add_up")],
    },
    {
        "id": "order-5b", "title": "Not always equal", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ a b : ℝ, |a + b| ≠ |a| + |b|",
        "learn": "|a + b| ≤ |a| + |b|. Is it ever strictly less?",
        "hint": "Two numbers that cancel out.",
        "cards": ["name", "check"],
        "scripts": {"name": _pick("1", "2", "-1"), "check": _CHECK},
        "solution": [S("name", 0), S("name", 2), S("check")],
    },
    {
        "id": "order-5c", "title": "Same side", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)", "statement": "|a + b| = |a| + |b|",
        "learn": "When neither number is negative, nothing cancels: the sizes just add.",
        "hint": "A number that isn't negative is its own size.",
        "cards": ["drop"],
        "scripts": {"drop": {"name": "abs_of_nonneg", "title": "Drop |…|", "art": "|x| = x if x ≥ 0", "kind": "theorem",
                             "once": "option", "pickTitle": "Drop which?",
                             "text": "If x ≥ 0, then |x| is just x.",
                             "options": [{"label": "|a| → a (as 0 ≤ a)", "tactic": "rw [abs_of_nonneg ha]"},
                                         {"label": "|b| → b (as 0 ≤ b)", "tactic": "rw [abs_of_nonneg hb]"},
                                         {"label": "|a + b| → a + b (as 0 ≤ a + b)",
                                          "tactic": "rw [abs_of_nonneg (add_nonneg ha hb)]"}]}},
        "solution": [S("drop", 0), S("drop", 1), S("drop", 2)],
    },
    {
        "id": "order-6", "title": "A hidden square", "theorem": "two_mul_le_add_sq_order", "mathlib": True,
        "binders": "(a b : ℝ)", "statement": "a ^ 2 + b ^ 2 ≥ 2 * a * b",
        "learn": "The boss. Nothing here is a square that could help, until you invent one. "
                 "The gap between the two sides is a square.",
        "hint": "Which square, multiplied out, has a², b² and −2ab in it?",
        "cards": ["squares", "multiply_out", "add_up"],
        "scripts": {"squares": _squares("a", "b", "a + b", "a - b"),
                    "multiply_out": {"name": "sub_sq", "title": "Multiply out", "art": "(a − b)² = a² − 2ab + b²",
                                     "kind": "theorem", "reuse": True, "pickTitle": "Multiply out which?",
                                     "text": "You know these from Laws World: multiply out a squared bracket.",
                                     "options": [{"label": "in h: (a + b)² → a² + 2ab + b²", "tactic": "rw [add_sq] at h"},
                                                 {"label": "in h: (a − b)² → a² − 2ab + b²", "tactic": "rw [sub_sq] at h"}]},
                    "add_up": _ADD_UP},
        "solution": [S("squares", 3), S("multiply_out", 1), S("add_up")],
    },
    {
        "id": "order-6b", "title": "Exactly equal", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ℝ)", "statement": "a ^ 2 + b ^ 2 = 2 * a * b ↔ a = b",
        "learn": "When are the two sides equal? When the gap, (a − b)², is 0.",
        "hint": "If a² + b² = 2ab, the gap (a − b)² is 0, so a − b is 0. The other way: swap a for b.",
        "cards": ["both_ways", "assume", "gap", "zero_square", "swap", "expand", "add_up"],
        "scripts": {"both_ways": _BOTH_WAYS, "assume": _ASSUME,
                    "gap": {"name": "sub_sq", "title": "The gap", "art": "(a − b)² = a² + b² − 2ab", "kind": "theorem",
                            "text": "The gap between the two sides is (a − b)². If the sides are equal, it's 0.",
                            "options": [{"label": "(a − b)² = a² − 2ab + b² = 0, by h",
                                         "tactic": "have hg : (a - b) ^ 2 = 0 := by rw [sub_sq]; linarith"}]},
                    "zero_square": {"name": "pow_eq_zero_iff", "title": "Only zero", "art": "x² = 0 ⇒ x = 0",
                                    "kind": "theorem",
                                    "text": "Only 0 squares to 0 (on the real numbers: not on a clock of 4!).",
                                    "options": [{"label": "hg: so a − b = 0",
                                                 "tactic": "have h0 := (pow_eq_zero_iff two_ne_zero).mp hg"}]},
                    "swap": {"name": "rw", "title": "Swap in", "art": "a → b", "kind": "swap",
                             "text": "Swap a for what it equals.",
                             "options": [{"label": "a → b", "tactic": "rw [h]"}]},
                    "expand": _EXPAND, "add_up": _ADD_UP},
        "solution": [S("both_ways"), S("assume"), S("gap"), S("zero_square"), S("add_up"),
                     S("assume"), S("swap"), S("expand")],
    },
    {
        "id": "order-6c", "title": "Average beats product", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a b : ℝ)", "statement": "a * b ≤ ((a + b) / 2) ^ 2",
        "learn": "A rectangle with sides a and b, and a square with the same perimeter: the square's area is bigger. "
                 "It's the boss in disguise.",
        "hint": "((a + b)/2)² = (a² + 2ab + b²)/4. Use the boss, then add up.",
        "cards": ["boss", "add_up"],
        "scripts": {"boss": {"name": "two_mul_le_add_sq_order", "title": "A hidden square", "art": "a² + b² ≥ 2ab",
                             "kind": "theorem", "pickTitle": "For which numbers?",
                             "text": "You proved it: a² + b² ≥ 2ab, for any a and b.",
                             "options": [{"label": "a and b", "tactic": "have h := two_mul_le_add_sq_order a b"},
                                         {"label": "a + b and a − b",
                                          "tactic": "have h := two_mul_le_add_sq_order (a + b) (a - b)"}]},
                    "add_up": _ADD_UP},
        "solution": [S("boss", 0), S("add_up")],
    },
]
