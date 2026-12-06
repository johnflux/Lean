"""Staircase World: see levels.py for the format; stories in stories/leancards-staircase.json.

Sequences on Mathlib's whole numbers (ℕ → ℕ), each given by its rule as
facts: where it starts (h0) and how each step comes from the one before (hs).
Nothing here relies on Order World: the few order facts needed come as cards.
"""
from levels import IND, RW, S, _suppose, _try_counter, _EXPAND, _WORK_OUT

# ---------- cards ----------


def _steps(f, *pairs):
    """Step back: swap one term for what the rule says it is (each option names the term)."""
    return {"name": "rw", "title": "Step back", "art": f"{f}(n+1) → {f}(n)", "kind": "swap", "reuse": True,
            "pickTitle": "Which term?",
            "text": "The rule says how each step is built from the one before. Swap a term for what it's built from.",
            "help": "The rule hs says how to get the next term from the last one. So any term after the first can be "
                    "swapped for an expression in the term before it: one step back down the staircase.",
            "options": [{"label": f"{lhs} → {rhs}", "tactic": f"rewrite [show {lhs} = {rhs} from {proof}]"}
                        for lhs, rhs, proof in pairs]}


def _rule(f, label):
    """Follow the rule: the general step, for an induction."""
    return {"name": "rw", "title": "Follow the rule", "art": f"{f}(n+1) → …{f}(n)…", "kind": "swap", "reuse": True,
            "text": "Swap the next term for what the rule says it's built from.",
            "help": "The rule hs says how each term comes from the one before. Swap the term one step up for "
                    "that: then the term one step down appears, and maybe ih says something about it.",
            "options": [{"label": label, "tactic": "rewrite [hs]"}]}


def _start(label):
    return {"name": "rw", "title": "Bottom step", "art": "a₀ = 1", "kind": "swap", "reuse": True,
            "text": "Swap the very first term for its value.",
            "help": "Every sequence here starts somewhere: h0 says what its first term is. Swap it in.",
            "options": [{"label": label, "tactic": "rewrite [h0]"}]}


_ADD_UP = {"name": "norm_num", "title": "Add up", "art": "2 × (2 × 2) → 8", "kind": "finish", "reuse": True,
           "text": "Finish a statement about actual numbers by working it out.",
           "help": "Add up works out sums, products and powers of actual numbers: 2 × (2 × 2) = 8, 2⁰ = 1. "
                   "It doesn't know your facts, and it can't do anything with an unknown term like a 3.",
           "options": [{"label": "work it out", "tactic": "norm_num"}]}

_COMPARE = {"name": "linarith", "title": "Compare", "art": "x ≥ y ⇒ 2x ≥ 2y", "kind": "finish", "reuse": True,
            "text": "Finish an inequality that follows from your facts by adding them up, or doubling them.",
            "help": "Compare finishes a goal like x × 2 ≥ n + 2 when it follows from your facts by adding them, "
                    "and multiplying them by positive numbers: x ≥ n + 1 doubled is x × 2 ≥ 2n + 2, which is "
                    "at least n + 2. It treats anything it can't add up, like 2ⁿ, as a single unknown.",
            "options": [{"label": "linarith", "tactic": "linarith"}]}

# ---------- levels ----------

_DOUBLE = "(a : ℕ → ℕ) (h0 : a 0 = 1) (hs : ∀ n, a (n + 1) = 2 * a n)"
_ODD = "(S : ℕ → ℕ) (h0 : S 0 = 0) (hs : ∀ n, S (n + 1) = S n + (2 * n + 1))"
_TRI = "(T : ℕ → ℕ) (h0 : T 0 = 0) (hs : ∀ n, T (n + 1) = T n + (n + 1))"

WORLD = [
    {
        "id": "stair-1", "title": "One step at a time", "theorem": None, "mathlib": True,
        "binders": _DOUBLE, "statement": "a 3 = 8",
        "learn": "A sequence can be given by a rule: where it starts, and how each term comes from the one before.",
        "hint": "a 3 is twice a 2, which is twice a 1, which is twice a 0. And a 0 is 1.",
        "cards": ["step", "start", "add_up"],
        "scripts": {"step": _steps("a", ("a 1", "2 * a 0", "hs 0"), ("a 2", "2 * a 1", "hs 1"),
                                   ("a 3", "2 * a 2", "hs 2")),
                    "start": _start("a 0 → 1"), "add_up": _ADD_UP},
        "solution": [S("step", 2), S("step", 1), S("step", 0), S("start"), S("add_up")],
    },
    {
        "id": "stair-1b", "title": "Rabbits", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 1) (hs : ∀ n, f (n + 2) = f (n + 1) + f n)",
        "statement": "f 5 = 5",
        "learn": "A rule can look back two steps: each term is the sum of the two before it.",
        "hint": "f 5 = f 4 + f 3. Keep stepping back until only f 1 and f 0 are left.",
        "cards": ["step", "start", "add_up"],
        "scripts": {"step": {**_steps("f", ("f 2", "f 1 + f 0", "hs 0"), ("f 3", "f 2 + f 1", "hs 1"),
                                      ("f 4", "f 3 + f 2", "hs 2"), ("f 5", "f 4 + f 3", "hs 3")),
                             "art": "f(n+2) → f(n+1) + f(n)"},
                    "start": {**_start(""), "art": "f₀ = 0, f₁ = 1", "pickTitle": "Which?", "once": "option",
                              "text": "Swap one of the first two terms for its value.",
                              "options": [{"label": "f 0 → 0", "tactic": "rewrite [h0]"},
                                          {"label": "f 1 → 1", "tactic": "rewrite [h1]"}]},
                    "add_up": _ADD_UP},
        "solution": [S("step", 3), S("step", 2), S("step", 1), S("step", 0), S("start", 0), S("start", 1),
                     S("add_up")],
    },
    {
        "id": "stair-2", "title": "Every step at once", "theorem": "doubling_stair", "mathlib": True,
        "binders": _DOUBLE + " (n : ℕ)", "statement": "a n = 2 ^ n",
        "learn": "A formula for every term at once: prove it for the first, then show the rule carries it up a step.",
        "hint": "Induction on n. Step: follow the rule, then ih.",
        "cards": ["induction", "rule", "start", "rw", "add_up", "expand"],
        "scripts": {"rule": _rule("a", "a (n + 1) → 2 × a n"), "start": _start("a 0 → 1"), "add_up": _ADD_UP},
        "solution": [IND("n"), S("start"), S("add_up"), S("rule"), RW("ih"), S("expand")],
    },
    {
        "id": "stair-2b", "title": "A different start", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(b : ℕ → ℕ) (h0 : b 0 = 3) (hs : ∀ n, b (n + 1) = 2 * b n) (n : ℕ)", "statement": "b n = 3 * 2 ^ n",
        "learn": "Same doubling rule, but starting from 3.",
        "hint": "The same climb as before.",
        "cards": ["induction", "rule", "start", "rw", "add_up", "expand"],
        "scripts": {"rule": _rule("b", "b (n + 1) → 2 × b n"), "start": {**_start("b 0 → 3"), "art": "b₀ = 3"},
                    "add_up": _ADD_UP},
        "solution": [IND("n"), S("start"), S("add_up"), S("rule"), RW("ih"), S("expand")],
    },
    {
        "id": "stair-3", "title": "Growth beats counting", "theorem": "two_pow_ge_stair", "mathlib": True,
        "binders": "(n : ℕ)", "statement": "2 ^ n ≥ n + 1",
        "learn": "Induction proves inequalities too: if it's true at n, show it's still true one step up.",
        "hint": "Step: 2ⁿ⁺¹ is twice 2ⁿ. Twice ih: 2 × 2ⁿ ≥ 2 × (n + 1), and that's at least n + 2.",
        "cards": ["induction", "power", "add_up", "compare"],
        "scripts": {"power": {"name": "pow_succ", "title": "One more power", "art": "2ⁿ⁺¹ = 2ⁿ × 2", "kind": "theorem",
                              "text": "One more power of 2 is twice as much.",
                              "options": [{"label": "2 ^ (n + 1) → 2 ^ n × 2", "tactic": "rewrite [pow_succ]"}]},
                    "add_up": _ADD_UP, "compare": _COMPARE},
        "solution": [IND("n"), S("add_up"), S("power"), S("compare")],
    },
    {
        "id": "stair-3b", "title": "Too good to be true", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∀ n : ℕ, 2 ^ n = n + 1",
        "learn": "2⁰ = 0 + 1 and 2¹ = 1 + 1. Does it go on for ever? The first two steps don't make a staircase.",
        "hint": "Try the next few numbers.",
        "cards": ["suppose", "try", "check"],
        "scripts": _try_counter("Suppose 2ⁿ = n + 1 for every n", ("n = 0", "0"), ("n = 1", "1"), ("n = 2", "2"),
                                ("n = 3", "3")),
        "solution": [S("suppose"), S("try", 2), S("check")],
    },
    {
        "id": "stair-3c", "title": "No bottom step", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "(∀ n : ℕ, n = n + 1 → n + 1 = n + 1 + 1) ∧ 0 ≠ 0 + 1",
        "opening": "refine ⟨?step, ?base⟩",
        "learn": "\"n = n + 1\" climbs every step: if it's true for n, it's true for n + 1. But it has no bottom step.",
        "hint": "The step: add 1 to both sides. The bottom: 0 isn't 1.",
        "cards": ["assume", "plus_one", "omega"],
        "scripts": {"assume": {"name": "intro", "title": "Assume", "art": "A → B", "kind": "power",
                               "text": "To prove \"for every n, if A then B\": take any n, and assume A.",
                               "when": {"goal": "∀"},
                               "options": [{"label": "take n, assume n = n + 1", "tactic": "intro n h"}]},
                    "plus_one": {"name": "congrArg", "title": "Add one to both sides", "art": "x = y ⇒ x + 1 = y + 1",
                                 "kind": "finish",
                                 "text": "Equal things stay equal when you add 1 to both.",
                                 "options": [{"label": "h: n = n + 1, so n + 1 = n + 1 + 1",
                                              "tactic": "exact congrArg (· + 1) h"}]},
                    "omega": _WORK_OUT},
        "solution": [S("assume"), S("plus_one"), S("omega")],
    },
    {
        "id": "stair-4", "title": "Odd numbers build squares", "theorem": "odd_sum_stair", "mathlib": True,
        "binders": _ODD + " (n : ℕ)", "statement": "S n = n ^ 2",
        "learn": "A running total is a sequence too: each term adds the next odd number. Its formula comes by induction.",
        "hint": "Induction on n. Step: follow the rule, use ih, and (n + 1)² = n² + 2n + 1.",
        "cards": ["induction", "rule", "start", "rw", "add_up", "expand"],
        "scripts": {"rule": {**_rule("S", "S (n + 1) → S n + (2 × n + 1)"), "art": "S(n+1) → S(n) + 2n + 1"},
                    "start": {**_start("S 0 → 0"), "art": "S₀ = 0"}, "add_up": _ADD_UP},
        "solution": [IND("n"), S("start"), S("add_up"), S("rule"), RW("ih"), S("expand")],
    },
    {
        "id": "stair-4b", "title": "Check a layer", "theorem": None, "mathlib": True, "bonus": True,
        "binders": _ODD, "statement": "S 5 = 25",
        "learn": "With a formula, you don't need to climb: jump straight to the step you want.",
        "hint": "You proved S n = n². Or climb down five steps, if you like.",
        "cards": ["formula", "step", "start", "add_up"],
        "scripts": {"formula": {"name": "odd_sum_stair", "title": "Odd numbers build squares", "art": "S n = n²",
                                "kind": "theorem",
                                "text": "You proved it: the first n odd numbers add up to n².",
                                "options": [{"label": "S 5 → 5 ^ 2", "tactic": "rewrite [odd_sum_stair S h0 hs 5]"}]},
                    "step": {**_steps("S", *[(f"S {k + 1}", f"S {k} + (2 * {k} + 1)", f"hs {k}") for k in range(5)]),
                             "art": "S(n+1) → S(n) + 2n + 1"},
                    "start": {**_start("S 0 → 0"), "art": "S₀ = 0"}, "add_up": _ADD_UP},
        "solution": [S("formula"), S("add_up")],
    },
    {
        "id": "stair-5", "title": "Up and up", "theorem": "climb_stair", "mathlib": True,
        "binders": "(a : ℕ → ℕ) (hs : ∀ n, a n ≤ a (n + 1)) (m k : ℕ)", "statement": "a m ≤ a (m + k)",
        "learn": "If each step goes up (or stays level), then going k steps on can't take you down.",
        "hint": "Induction on k, the number of steps. One more step: a (m + k) ≤ a (m + k + 1), and chain it to ih.",
        "cards": ["induction", "no_steps", "one_more", "chain", "omega"],
        "scripts": {"no_steps": {"name": "Nat.add_zero", "title": "No steps", "art": "m + 0 = m", "kind": "theorem",
                                 "text": "Going 0 steps leaves you where you are.",
                                 "options": [{"label": "m + 0 → m", "tactic": "rewrite [Nat.add_zero]"}]},
                    "one_more": {"name": "have", "title": "One more step", "art": "aₙ ≤ aₙ₊₁", "kind": "power",
                                 "pickTitle": "Which step?", "once": "option",
                                 "text": "The rule hs: each term is at most the next. Use it on one step.",
                                 "help": "hs says every step goes up or stays level: a n ≤ a (n + 1), whatever n is. "
                                         "Pick which n.",
                                 "options": [{"label": f"a ({x}) ≤ a ({x} + 1)", "tactic": f"have h := hs ({x})"}
                                             for x in ("m", "k", "m + k")]},
                    "chain": {"name": "le_trans", "title": "Chain", "art": "x ≤ y ≤ z", "kind": "finish",
                              "text": "x ≤ y and y ≤ z give x ≤ z.",
                              "help": "If x is at most y, and y at most z, then x is at most z: chain the two facts. "
                                      "Here x is where you started, y where ih got you, and z one step further on.",
                              "options": [{"label": "ih, then h", "tactic": "exact le_trans ih h"}]},
                    "omega": _WORK_OUT},
        "solution": [IND("k"), S("no_steps"), S("omega"), S("one_more", 2), S("chain")],
    },
    {
        "id": "stair-5b", "title": "Doubling goes up", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(a : ℕ → ℕ) (hs : ∀ n, a (n + 1) = 2 * a n) (n : ℕ)", "statement": "a n ≤ a (n + 1)",
        "learn": "Does doubling always go up? Not always strictly: twice 0 is 0. But it never goes down.",
        "hint": "Follow the rule: is a n ≤ 2 × a n?",
        "cards": ["rule", "omega"],
        "scripts": {"rule": _rule("a", "a (n + 1) → 2 × a n"), "omega": _WORK_OUT},
        "solution": [S("rule"), S("omega")],
    },
    {
        "id": "stair-6", "title": "The triangle", "theorem": "triangle_stair", "mathlib": True,
        "binders": _TRI + " (n : ℕ)", "statement": "2 * T n = n * (n + 1)",
        "learn": "1 + 2 + … + n: two staircases fit together into a rectangle, n by n + 1.",
        "hint": "Induction on n. Step: follow the rule, then multiply out 2 × (…) so that 2 × T n appears for ih.",
        "cards": ["induction", "rule", "start", "spread", "rw", "add_up", "expand"],
        "scripts": {"rule": {**_rule("T", "T (n + 1) → T n + (n + 1)"), "art": "T(n+1) → T(n) + n + 1"},
                    "start": {**_start("T 0 → 0"), "art": "T₀ = 0"},
                    "spread": {"name": "mul_add", "title": "Multiply out", "art": "2(x + y) = 2x + 2y", "kind": "theorem",
                               "text": "Multiply out a bracket: each piece inside gets doubled.",
                               "options": [{"label": "2 × (T n + (n + 1)) → 2 × T n + 2 × (n + 1)",
                                            "tactic": "rewrite [Nat.mul_add 2 (T n) (n + 1)]"}]},
                    "add_up": _ADD_UP},
        "solution": [IND("n"), S("start"), S("add_up"), S("rule"), S("spread"), RW("ih"), S("expand")],
    },
    {
        "id": "stair-6b", "title": "Halve it", "theorem": None, "mathlib": True, "bonus": True,
        "binders": _TRI + " (n : ℕ)", "statement": "T n = n * (n + 1) / 2",
        "learn": "Now the famous formula: halve the rectangle. (Lean's ÷ on whole numbers rounds down, but here it's exact.)",
        "hint": "You proved n × (n + 1) = 2 × T n. Swap it in; half of 2 × T n is T n.",
        "cards": ["triangle", "omega"],
        "scripts": {"triangle": {"name": "triangle_stair", "title": "The triangle", "art": "2 × T n = n(n + 1)",
                                 "kind": "theorem", "text": "You proved it: twice the staircase is n × (n + 1).",
                                 "options": [{"label": "n × (n + 1) → 2 × T n",
                                              "tactic": "rewrite [← triangle_stair T h0 hs n]"}]},
                    "omega": _WORK_OUT},
        "solution": [S("triangle"), S("omega")],
    },
    {
        "id": "stair-6c", "title": "The pattern trap", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41)",
        "learn": "n² + n + 41 is prime for n = 0, 1, 2, … all the way to 39. Forty steps up. Is it prime for every n?",
        "hint": "When is n² + n + 41 a multiple of 41?",
        "cards": ["suppose", "try", "factor", "not_prime"],
        "scripts": {"suppose": _suppose("Suppose it's always prime"),
                    "try": {"name": "have", "title": "Try a number", "art": "n = ?", "kind": "power", "once": "option",
                            "pickTitle": "Try which n?", "text": "Try the claim on one number.",
                            "options": [{"label": f"n = {k}", "tactic": f"have h' := h {k}"} for k in (1, 39, 40, 41)]},
                    "factor": {"name": "norm_num", "title": "Factor", "art": "1681 = 41 × 41", "kind": "swap",
                               "pickTitle": "Which number?",
                               "text": "Work out the number, and write it as a product.",
                               "help": "A number that's a product of two smaller numbers (neither of them 1) isn't prime.",
                               "options": [{"label": f"{k}² + {k} + 41 = {k * k + k + 41} = {x} × {y}",
                                            "tactic": f"rewrite [show {k} ^ 2 + {k} + 41 = {x} * {y} by norm_num] at h'"}
                                           for k, x, y in ((40, 41, 41), (41, 41, 43))]},
                    "not_prime": {"name": "Nat.not_prime_mul", "title": "Not prime", "art": "x × y isn't prime",
                                  "kind": "finish",
                                  "text": "A product of two numbers, neither of them 1, isn't prime.",
                                  "options": [{"label": "h' says a product is prime: it isn't",
                                               "tactic": "exact Nat.not_prime_mul (by norm_num) (by norm_num) h'"}]}},
        "solution": [S("suppose"), S("try", 2), S("factor", 0), S("not_prime")],
    },
]
for _lvl in WORLD:
    for _c, _card in (("omega", _WORK_OUT), ("expand", _EXPAND)):
        if _c in _lvl["cards"]:
            _lvl["scripts"].setdefault(_c, _card)
    # (its whole-number sequences, ℕ → ℕ, drawn with subscripts: aₙ)
    _lvl["seqs"] = True
