"""Vector World: see levels.py for the format; stories in stories/leancards-vector.json.

Arrows in the plane, on Mathlib's real numbers: a vector is Fin 2 → ℝ (the
board draws it ℝ²), written out as ![x, y]. Adding and stretching work one
coordinate at a time; the dot product u ⬝ᵥ v (drawn u · v) multiplies
matching coordinates and adds. Squared length is u · u, so no square roots.
The boss: Pythagoras, from u · v = 0. Bonus levels go looking for
counterexamples, and the last two are a first look at matrices.
"""
from levels import S, EXACT

# ---------- cards ----------

_ADD = {"name": "cons_add_cons", "title": "Add coordinates", "art": "![a, b] + ![c, d] = ![a + c, b + d]",
        "kind": "mirror", "reuse": True,
        "text": "Add two vectors one coordinate at a time: firsts with firsts, seconds with seconds.",
        "help": "A vector is a list of coordinates: ![1, 2] is 1 along and 2 up. Adding two vectors adds the "
                "matching coordinates: ![1, 2] + ![3, 1] = ![1 + 3, 2 + 1]. As arrows: put the second on the end "
                "of the first.",
        "options": [{"label": "in the goal", "tactic": "simp only [Matrix.cons_add_cons, Matrix.empty_add_empty]"}]}

_STRETCH = {"name": "smul_cons", "title": "Stretch coordinates", "art": "c • ![a, b] = ![c × a, c × b]",
            "kind": "mirror", "reuse": True,
            "text": "Stretch a vector by a number: every coordinate gets multiplied by it.",
            "help": "c • v is v stretched c times: 2 • ![1, 3] = ![2 × 1, 2 × 3], twice as long, the same "
                    "way. A negative number turns it round as well. The • is there because this isn't "
                    "multiplying two numbers: a number and a vector go in, a vector comes out.",
            "options": [{"label": "in the goal", "tactic": "simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]"}]}

_CHECK = {"name": "norm_num", "title": "Check", "art": "![1 + 3, 2 + 1] = ![4, 3] ✓", "kind": "finish", "reuse": True,
          "text": "Work out the sums with actual numbers in them, and finish if both sides then match.",
          "help": "Check works out arithmetic on actual numbers, like 1 + 3 or 2 × 4, wherever it is, even "
                  "inside a vector. If both sides then match, the goal is done. It doesn't know what a vector "
                  "sum or a dot product is: spell those out first.",
          "options": [{"label": "check it", "tactic": "norm_num only"}]}

_TIDY = {"name": "mul_one", "title": "Tidy", "art": "x × 1 + y × 0 → x", "kind": "finish", "reuse": True,
         "text": "Times 1 changes nothing, times 0 is 0, and adding 0 changes nothing.",
         "help": "Tidies away the dull parts: x × 1 becomes x, y × 0 becomes 0, and x + 0 becomes x. If both "
                 "sides then match, the goal is done.",
         "options": [{"label": "tidy up", "tactic": "simp only [mul_one, mul_zero, add_zero, zero_add]"}]}

_COORDS = {"name": "funext", "title": "One coordinate at a time", "art": "u = v ⇐ uᵢ = vᵢ", "kind": "power",
           "text": "Two vectors are equal when every coordinate matches. Pick any coordinate i, and show that one.",
           "help": "A vector is its coordinates, nothing more. So to show two vectors are equal, show they "
                   "agree at an unknown coordinate i (it could be the first or the second): then they agree "
                   "everywhere. (v i is coordinate i of v.)",
           "options": [{"label": "pick a coordinate i", "tactic": "ext i"}]}


def _read(*lemmas, extra=""):
    """Read off coordinate i: of a sum, of a stretch (…)."""
    return {"name": "Pi.add_apply", "title": "Read coordinate", "art": "(u + v) i = u i + v i", "kind": "mirror",
            "text": "Coordinate i of a sum is the sum of the coordinates i; of a stretch, the stretched coordinate."
                    + extra,
            "help": "This is how vectors were made to work: (u + v) i = u i + v i, and (c • u) i = c × u i. "
                    "Read each side of the goal at coordinate i, and what's left is about plain numbers.",
            "options": [{"label": "at coordinate i", "tactic": f"simp only [{', '.join(lemmas)}]"}]}


_SPELL = {"name": "dotProduct", "title": "Multiply and add", "art": "u · v = u₀v₀ + u₁v₁", "kind": "mirror",
          "reuse": True, "pickTitle": "Where?",
          "text": "The dot product: multiply the matching coordinates, then add.",
          "help": "u · v multiplies the first coordinates, multiplies the second coordinates, and adds: "
                  "![1, 2] · ![3, 4] = 1 × 3 + 2 × 4 = 11. Two vectors go in, but a number comes out, not a "
                  "vector. (Lean writes u ⬝ᵥ v.)",
          "options": [{"label": "in the goal",
                       "tactic": "simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, "
                                 "Matrix.cons_val_fin_one]"},
                      {"label": "in h",
                       "tactic": "simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, "
                                 "Matrix.cons_val_fin_one] at h"}]}

_ADD_UP = {"name": "linarith", "title": "Add up", "art": "a ≤ b, c ≤ d ⊢ a + c ≤ b + d", "kind": "finish",
           "reuse": True,
           "text": "Finish when the goal follows from your facts by adding them up.",
           "help": "Add up puts together what you know: adding facts, taking the same thing from both sides, "
                   "multiplying by actual numbers. If the goal follows from your facts that way, it's done. A "
                   "dot product like u · v is just a number to it: it can't look inside.",
           "options": [{"label": "linarith", "tactic": "linarith"}]}


def _never_negative(*xs):
    """Order World's 0 ≤ x², for a square written x × x."""
    return {"name": "sq_nonneg_order", "title": "Never negative", "art": "0 ≤ x²", "kind": "theorem",
            "once": "option", "pickTitle": "Which square?",
            "text": "You proved it in Order World: no square is negative.",
            "help": "Any real number squared is at least 0: positive times positive is positive, and negative "
                    "times negative too. The new fact says so for the number you pick.",
            "options": [{"label": f"0 ≤ {lbl} × {lbl}",
                         "tactic": f"(have {h} := sq_nonneg_order ({x}); rewrite [sq] at {h})"}
                        for lbl, x, h in xs]}


def _name(*ws, check=None):
    """Name a vector (or a number) for a "there is…" goal, one at a time."""
    return {"name": "use", "title": "Name it", "art": "∃ v", "kind": "power", "flies": True, "reuse": True,
            "pickTitle": "Which?", "text": "Show there is such a thing by naming it, one at a time.",
            "help": "The goal says there are vectors (or numbers) with some property. Prove it by naming "
                    "them: the goal then asks you to show your choice works. One example is enough.",
            "when": {"goal": "^∃"},
            "options": [{"label": w.replace("-", "−"), "tactic": f"refine ⟨{w}, ?_⟩"} for w in ws]}


def _check_all(*lemmas):
    """Check, knowing how vectors (or matrices) are built: for a bonus's named example."""
    return {"name": "norm_num", "title": "Check", "art": "![1, 2] ≠ ![1, −2] ✓", "kind": "finish", "reuse": True,
            "text": "Work it all out with the actual vectors, coordinate by coordinate.",
            "help": "Check works out everything about actual vectors: sums, stretches, dot products, which "
                    "coordinates differ. If your example works, the goal is done. If it doesn't, you're left "
                    "with False: try another.",
            "options": [{"label": "check it", "tactic": f"norm_num [{', '.join(lemmas)}]"}]}


def _spread(at=""):
    where = f" at {at}" if at else ""
    return {"name": "add_dotProduct", "title": "Spread", "art": "(u + v) · w = u · w + v · w", "kind": "theorem",
            "reuse": True, "pickTitle": "Spread which?",
            "text": "A dot product with a sum in it spreads over the sum, as times spreads over plus.",
            "help": "(u + v) · w = u · w + v · w, and u · (v + w) = u · v + u · w: like a × (b + c) = a × b + a × c, "
                    "because a dot product is just multiplying and adding, coordinate by coordinate.",
            "options": [{"label": f"{'in h: ' if at else ''}(u + v) · w → u · w + v · w",
                         "tactic": f"rw [add_dotProduct]{where}"},
                        {"label": f"{'in h: ' if at else ''}u · (v + w) → u · v + u · w",
                         "tactic": f"rw [dotProduct_add]{where}"}]}


def _turn(at=""):
    where = f" at {at}" if at else ""
    return {"name": "dot_comm_vector", "title": "Turn it round", "art": "u · v = v · u", "kind": "theorem",
            "reuse": True, "pickTitle": "Turn which?",
            "text": "You proved it: the order in a dot product doesn't matter.",
            "options": [{"label": f"{'in h: ' if at else ''}v · u → u · v", "tactic": f"rw [dot_comm_vector v u]{where}"},
                        {"label": f"{'in h: ' if at else ''}u · v → v · u", "tactic": f"rw [dot_comm_vector u v]{where}"}]}


_MATRIX_CHECK = _check_all("Matrix.mul_fin_two", "← Matrix.ext_iff", "Fin.forall_fin_two")
_MATRIX_CHECK = {**_MATRIX_CHECK, "art": "!![a, b; c, d] × … ✓",
                 "text": "Work out the matrix products with the actual numbers, entry by entry.",
                 "help": "Check multiplies out actual matrices (row times column, for each entry) and compares "
                         "them entry by entry. If your example works, the goal is done. If not, you're left "
                         "with False: try another."}

# ---------- levels ----------

WORLD = [
    {
        "id": "vector-1", "title": "Two directions", "theorem": None, "mathlib": True,
        "binders": "", "statement": "![(1 : ℝ), 2] + ![3, 1] = ![4, 3]",
        "learn": "A vector is an arrow, written by its coordinates: ![1, 2] is 1 along and 2 up. "
                 "Vectors add one coordinate at a time.",
        "hint": "Add the coordinates, then check the sums.",
        "cards": ["add", "check"],
        "scripts": {"add": _ADD, "check": _CHECK},
        "solution": [S("add"), S("check")],
    },
    {
        "id": "vector-1b", "title": "Either way round", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(u v : Fin 2 → ℝ)", "statement": "u + v = v + u",
        "learn": "Walk u then v, or v then u: you end up in the same place. Because, coordinate by coordinate, "
                 "it's just adding numbers.",
        "hint": "Look at one coordinate i. Then it's numbers: turn the sum round.",
        "cards": ["coords", "read", "turn"],
        "scripts": {"coords": _COORDS, "read": _read("Pi.add_apply"),
                    "turn": {"name": "add_comm", "title": "Turn round", "art": "a + b = b + a", "kind": "theorem",
                             "text": "Order doesn't matter when you add numbers.",
                             "options": [{"label": "u i + v i → v i + u i", "tactic": "rw [add_comm (u i)]"}]}},
        "solution": [S("coords"), S("read"), S("turn")],
    },
    {
        "id": "vector-2", "title": "Stretch a vector", "theorem": None, "mathlib": True,
        "binders": "", "statement": "(3 : ℝ) • ![(1 : ℝ), 2] = ![3, 6]",
        "learn": "A number times a vector stretches it: every coordinate gets multiplied. "
                 "That's a new kind of times, written •.",
        "hint": "Stretch each coordinate, then check.",
        "cards": ["stretch", "add", "check"],
        "scripts": {"stretch": _STRETCH, "add": _ADD, "check": _CHECK},
        "solution": [S("stretch"), S("check")],
    },
    {
        "id": "vector-2b", "title": "Stretch by nothing", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(u : Fin 2 → ℝ)", "statement": "(0 : ℝ) • u = 0",
        "learn": "Stretch any arrow by 0 and it shrinks to nothing: the zero vector, ![0, 0].",
        "hint": "Look at one coordinate i: 0 × u i.",
        "cards": ["coords", "read", "zero_times"],
        "scripts": {"coords": _COORDS, "read": _read("Pi.smul_apply", "smul_eq_mul", "Pi.zero_apply",
                                                     extra=" And every coordinate of 0 is 0."),
                    "zero_times": {"name": "zero_mul", "title": "Zero times", "art": "0 × a = 0", "kind": "theorem",
                                   "text": "0 times anything is 0.",
                                   "options": [{"label": "0 × u i → 0", "tactic": "rw [zero_mul]"}]}},
        "solution": [S("coords"), S("read"), S("zero_times")],
    },
    {
        "id": "vector-3", "title": "Stretch a sum", "theorem": None, "mathlib": True,
        "binders": "(a : ℝ) (u v : Fin 2 → ℝ)", "statement": "a • (u + v) = a • u + a • v",
        "learn": "Stretching the sum is the sum of the stretches: the whole parallelogram scales. "
                 "In each coordinate it's an old law: a × (x + y) = a × x + a × y.",
        "hint": "Look at one coordinate i, read off both sides, and spread the a.",
        "cards": ["coords", "read", "spread"],
        "scripts": {"coords": _COORDS, "read": _read("Pi.add_apply", "Pi.smul_apply", "smul_eq_mul"),
                    "spread": {"name": "mul_add", "title": "Spread", "art": "a × (b + c) = a × b + a × c",
                               "kind": "theorem", "text": "Times spreads over plus: the law from Laws World.",
                               "options": [{"label": "a × (u i + v i) → a × u i + a × v i", "tactic": "rw [mul_add]"}]}},
        "solution": [S("coords"), S("read"), S("spread")],
    },
    {
        "id": "vector-4", "title": "Build from a basis", "theorem": None, "mathlib": True,
        "binders": "(x y : ℝ)", "statement": "![x, y] = x • ![1, 0] + y • ![0, 1]",
        "learn": "Every arrow is so far along plus so far up: x steps of ![1, 0] and y steps of ![0, 1]. "
                 "Those two make a basis, and x and y are the coordinates.",
        "hint": "Stretch, add, and tidy the ones and zeros away.",
        "cards": ["stretch", "add", "check", "tidy"],
        "scripts": {"stretch": _STRETCH, "add": _ADD, "check": _CHECK, "tidy": _TIDY},
        "solution": [S("stretch"), S("add"), S("tidy")],
    },
    {
        "id": "vector-4b", "title": "A tilted basis", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ a b : ℝ, ![(3 : ℝ), 1] = a • ![1, 1] + b • ![1, -1]",
        "learn": "![1, 0] and ![0, 1] aren't the only basis. With ![1, 1] and ![1, −1], the same arrow "
                 "![3, 1] gets different coordinates.",
        "hint": "Two of ![1, 1] and one of ![1, −1]?",
        "cards": ["name", "check"],
        "scripts": {"name": _name("1", "2", "3", "-1"),
                    "check": _check_all("Matrix.vecCons_inj")},
        "solution": [S("name", 1), S("name", 0), S("check")],
    },
    {
        "id": "vector-5", "title": "A new kind of product", "theorem": None, "mathlib": True,
        "binders": "", "statement": "![(1 : ℝ), 2] ⬝ᵥ ![3, 4] = 11",
        "learn": "The dot product: multiply the matching coordinates and add. Two vectors go in; "
                 "out comes a number.",
        "hint": "Multiply and add, then check.",
        "cards": ["dot", "add", "check"],
        "scripts": {"dot": {**_SPELL, "options": _SPELL["options"][:1]}, "add": _ADD, "check": _CHECK},
        "solution": [S("dot"), S("check")],
    },
    {
        "id": "vector-5b", "title": "Equal isn't the same", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ v w : Fin 2 → ℝ, v ≠ w ∧ ![(1 : ℝ), 0] ⬝ᵥ v = ![1, 0] ⬝ᵥ w",
        "learn": "For numbers, if 2 × v = 2 × w then v = w: you can cancel. Can you cancel a dot product?",
        "hint": "![1, 0] · v only sees v's first coordinate.",
        "cards": ["name", "check"],
        "scripts": {"name": _name("![1, 2]", "![2, 1]", "![1, -2]"),
                    "check": _check_all("dotProduct", "Fin.sum_univ_two")},
        "solution": [S("name", 0), S("name", 2), S("check")],
    },
    {
        "id": "vector-6", "title": "Turn it round", "theorem": "dot_comm_vector", "mathlib": True,
        "binders": "(u v : Fin 2 → ℝ)", "statement": "u ⬝ᵥ v = v ⬝ᵥ u",
        "learn": "The order in a dot product doesn't matter: each coordinate is plain multiplying, "
                 "and that doesn't care about order.",
        "hint": "Multiply and add on both sides, then turn round each product on the left.",
        "cards": ["dot", "turn"],
        "scripts": {"dot": {**_SPELL, "options": _SPELL["options"][:1]},
                    "turn": {"name": "mul_comm", "title": "Turn round", "art": "a × b = b × a", "kind": "theorem",
                             "once": "option", "pickTitle": "Turn which?",
                             "text": "Order doesn't matter when you multiply numbers.",
                             "options": [{"label": "u₀ × v₀ → v₀ × u₀", "tactic": "rw [mul_comm (u 0) (v 0)]"},
                                         {"label": "u₁ × v₁ → v₁ × u₁", "tactic": "rw [mul_comm (u 1) (v 1)]"}]}},
        "solution": [S("dot"), S("turn", 0), S("turn", 1)],
    },
    {
        "id": "vector-7", "title": "At right angles", "theorem": None, "mathlib": True,
        "binders": "", "statement": "![(1 : ℝ), 1] ⬝ᵥ ![1, -1] = 0",
        "learn": "![1, 1] points up and right; ![1, −1] down and right. They meet at a right angle, "
                 "and their dot product is 0. That's what 0 means: at right angles.",
        "hint": "Multiply and add, then check.",
        "cards": ["dot", "check"],
        "scripts": {"dot": {**_SPELL, "options": _SPELL["options"][:1]}, "check": _CHECK},
        "solution": [S("dot"), S("check")],
    },
    {
        "id": "vector-7b", "title": "Zero from nothing?", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ u v : Fin 2 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ u ⬝ᵥ v = 0",
        "learn": "For numbers, a × b = 0 only when a or b is 0. Is that true of the dot product?",
        "hint": "Along, and up.",
        "cards": ["name", "check"],
        "scripts": {"name": _name("![0, 0]", "![1, 0]", "![1, 1]", "![0, 1]"),
                    "check": _check_all("dotProduct", "Fin.sum_univ_two")},
        "solution": [S("name", 1), S("name", 3), S("check")],
    },
    {
        "id": "vector-8", "title": "Measure length", "theorem": None, "mathlib": True,
        "binders": "(u : Fin 2 → ℝ)", "statement": "0 ≤ u ⬝ᵥ u",
        "learn": "u · u is x² + y²: by Pythagoras, the squared length of the arrow. "
                 "Lengths can't be negative, and this is why.",
        "hint": "Multiply and add. Each part is a square, so never negative. Add up.",
        "cards": ["dot", "squares", "add_up"],
        "scripts": {"dot": {**_SPELL, "options": _SPELL["options"][:1]},
                    "squares": _never_negative(("u₀", "u 0", "h0"), ("u₁", "u 1", "h1")),
                    "add_up": _ADD_UP},
        "solution": [S("dot"), S("squares", 0), S("squares", 1), S("add_up")],
    },
    {
        "id": "vector-8b", "title": "Same length", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ u v : Fin 2 → ℝ, u ≠ v ∧ u ⬝ᵥ u = v ⬝ᵥ v",
        "learn": "Two numbers with the same square are equal or opposite. Two arrows of the same length "
                 "can point anywhere.",
        "hint": "Along, and up: both 1 long.",
        "cards": ["name", "check"],
        "scripts": {"name": _name("![1, 0]", "![1, 1]", "![0, 1]"),
                    "check": _check_all("dotProduct", "Fin.sum_univ_two")},
        "solution": [S("name", 0), S("name", 2), S("check")],
    },
    {
        "id": "vector-8c", "title": "No length at all", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(u : Fin 2 → ℝ) (h : u ⬝ᵥ u = 0)", "statement": "u 0 = 0 ∧ u 1 = 0",
        "learn": "The only arrow of length 0 is the zero vector: if x² + y² = 0, both squares must be 0.",
        "hint": "Spell out h. Both squares are never negative, and they add to 0, so each is 0. "
                "Only 0 squares to 0.",
        "cards": ["dot", "squares", "split", "only_zero", "add_up"],
        "scripts": {"dot": _SPELL,
                    "squares": _never_negative(("u₀", "u 0", "h0"), ("u₁", "u 1", "h1")),
                    "split": {"name": "constructor", "title": "Split", "art": "A ∧ B", "kind": "power",
                              "text": "To prove A and B, prove each.", "when": {"goal": "∧"},
                              "options": [{"label": "two goals", "tactic": "constructor"}]},
                    "only_zero": {"name": "mul_self_eq_zero", "title": "Only zero", "art": "x × x = 0 ⇔ x = 0",
                                  "kind": "theorem", "reuse": True,
                                  "text": "Only 0 squares to 0. So to show x = 0, show x × x = 0.",
                                  "options": [{"label": "x = 0 ⇐ x × x = 0", "tactic": "rw [← mul_self_eq_zero]"}]},
                    "add_up": _ADD_UP},
        "solution": [S("dot", 1), S("squares", 0), S("squares", 1), S("split"),
                     S("only_zero"), S("add_up"), S("only_zero"), S("add_up")],
    },
    {
        "id": "vector-9", "title": "Pythagoras", "theorem": None, "mathlib": True,
        "binders": "(u v : Fin 2 → ℝ) (h : u ⬝ᵥ v = 0)", "statement": "(u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + v ⬝ᵥ v",
        "learn": "The boss. Two arrows at right angles make a right-angled triangle with u + v. "
                 "The square on the long side is the sum of the squares on the other two.",
        "hint": "Spread the dot product out: four pieces. The two middle ones are u · v and v · u. "
                "Turn one round, and h says both are 0.",
        "cards": ["spread", "turn", "add_up"],
        "scripts": {"spread": _spread(), "turn": _turn(), "add_up": _ADD_UP},
        "solution": [S("spread", 0), S("spread", 1), S("spread", 1), S("turn", 0), S("add_up")],
    },
    {
        "id": "vector-9b", "title": "And back", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(u v : Fin 2 → ℝ) (h : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + v ⬝ᵥ v)", "statement": "u ⬝ᵥ v = 0",
        "learn": "The other way: if the squares add up, the angle is a right angle.",
        "hint": "Spread out h. What's left over is 2 × (u · v) = 0.",
        "cards": ["spread", "turn", "add_up"],
        "scripts": {"spread": _spread("h"), "turn": _turn("h"), "add_up": _ADD_UP},
        "solution": [S("spread", 0), S("spread", 1), S("spread", 1), S("turn", 0), S("add_up")],
    },
    {
        "id": "vector-9c", "title": "Order matters", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A",
        "learn": "A matrix is a grid of numbers that moves arrows around: !![a, b; c, d] has rows a b and c d. "
                 "Multiplying matrices is doing one move, then the other. Does the order matter?",
        "hint": "A matrix with a single 1 in it, and the same 1 in the opposite corner.",
        "cards": ["name", "check"],
        "scripts": {"name": _name("!![1, 0; 0, 1]", "!![0, 1; 0, 0]", "!![0, 0; 1, 0]"),
                    "check": _MATRIX_CHECK},
        "solution": [S("name", 1), S("name", 2), S("check")],
    },
    {
        "id": "vector-9d", "title": "A square that's zero", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ A : Matrix (Fin 2) (Fin 2) ℝ, A ≠ 0 ∧ A * A = 0",
        "learn": "No real number but 0 squares to 0. A matrix can: do it twice and everything is gone.",
        "hint": "A move that pushes up onto along, and along onto nothing.",
        "cards": ["name", "check"],
        "scripts": {"name": _name("!![1, 0; 0, 1]", "!![1, 0; 0, 0]", "!![0, 1; 0, 0]"),
                    "check": _MATRIX_CHECK},
        "solution": [S("name", 2), S("check")],
    },
]
