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
        "steps": ["Play rw to swap y for x + 7.", "Both sides match — play rfl to finish!"],
        "hint": "Your fact h says y is the same as x + 7.",
        "hand": ["rw", "rfl"],
    },
}
