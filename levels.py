"""Level definitions. Each level is a Lean theorem the player proves by playing cards.

Levels play in the order listed; numbering and "next level" come from that order.
Each level has either `steps` (one line per card played) or a single `quest`
line, plus a `hint`. `hand` is the cards dealt; each card can be played once.
"""

_WORLD = "Tutorial World"

_LEVELS = [
    {
        "id": "tutorial-1",
        "title": "Swap",
        # Lean binders and statement. ℕ is Lean's built-in Nat.
        "binders": "(x y : ℕ) (h : y = x + 7)",
        "statement": "2 * y = 2 * (x + 7)",
        "steps": ["Play rw to swap y for x + 7.", "Both sides match — play rfl to finish!"],
        "hint": "Your fact h says y is the same as x + 7.",
        "hand": ["rw", "rfl"],
    },
    {
        "id": "tutorial-2",
        "title": "Pick a fact",
        "binders": "(x y z : ℕ) (h1 : x = 4) (h2 : y = 9) (h3 : z = 2)",
        "statement": "2 * y = 2 * 9",
        "quest": "Only one of your facts helps here.",
        "hint": "Which number in the goal do you know something about?",
        "hand": ["rw", "rfl"],
    },
    {
        "id": "tutorial-3",
        "title": "Two steps",
        "binders": "(a b : ℕ) (h1 : a = b + 1) (h2 : b = 3)",
        "statement": "a = 3 + 1",
        "quest": "You have two swaps this time.",
        "hint": "Swap a first, then see what's left.",
        "hand": ["rw", "rw", "rfl"],
    },
    {
        "id": "tutorial-4",
        "title": "Backwards",
        "binders": "(x y : ℕ) (h1 : y = x + 3) (h2 : y = 7)",
        "statement": "x + 3 = 7",
        "quest": "There's no y in the goal to swap…",
        "hint": "A swap can go the other way: ← h1 turns x + 3 into y.",
        "hand": ["rw", "rw", "rfl"],
    },
    {
        "id": "tutorial-5",
        "title": "Everywhere at once",
        "binders": "(x y : ℕ) (h : x = y + 1)",
        "statement": "x + x * x = (y + 1) + (y + 1) * (y + 1)",
        "quest": "Lots of x's, only one swap.",
        "hint": "One swap changes every x at once.",
        "hand": ["rw", "rfl"],
    },
    {
        "id": "tutorial-6",
        "title": "Chain",
        "binders": "(a b c d : ℕ) (h1 : a = b) (h2 : b = c) (h3 : c = d)",
        "statement": "a = d",
        "quest": "Follow the chain from a to d.",
        "hint": "Each swap moves you one link along.",
        "hand": ["rw", "rw", "rw", "rfl"],
    },
    {
        "id": "tutorial-7",
        "title": "Order matters",
        "binders": "(x y : ℕ) (h1 : x = y) (h2 : y = 3)",
        "statement": "x + y = 3 + 3",
        "quest": "The order you play your cards in matters.",
        "hint": "If you get stuck, press B to take a card back.",
        "hand": ["rw", "rw", "rfl"],
    },
    {
        "id": "tutorial-8",
        "title": "Boss",
        "binders": "(w x y z : ℕ) (h1 : 10 = x + y) (h2 : z = x + y) (h3 : w = z) (h4 : y = 4)",
        "statement": "w + w = 10 + 10",
        "quest": "Everything you've learned. Not every fact is your friend.",
        "hint": "Work from w towards 10. h4 is a trap.",
        "hand": ["rw", "rw", "rw", "rfl"],
    },
]

LEVELS = {}
for _i, _lvl in enumerate(_LEVELS):
    LEVELS[_lvl["id"]] = {
        **_lvl,
        "world": _WORLD,
        "number": _i + 1,
        "total": len(_LEVELS),
        "prev": _LEVELS[_i - 1]["id"] if _i > 0 else None,
        "next": _LEVELS[_i + 1]["id"] if _i + 1 < len(_LEVELS) else None,
    }

FIRST = _LEVELS[0]["id"]
