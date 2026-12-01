"""Level definitions. Each level is a Lean theorem the player proves by playing cards."""

LEVELS = {
    "tutorial-2": {
        "world": "Tutorial World",
        "number": 2,
        "total": 8,
        "title": "the rw tactic",
        # Lean binders and statement. ℕ is Lean's built-in Nat.
        "binders": "(x y : ℕ) (h : y = x + 7)",
        "statement": "2 * y = 2 * (x + 7)",
        "intro": "If x and y are natural numbers, and y = x + 7, then 2y = 2(x + 7).",
        "steps": ["Rewrite using h.", "Finish with rfl."],
        "hint": "Replace y with x + 7 using h.",
        "hand": ["rw", "rfl"],
    },
}
