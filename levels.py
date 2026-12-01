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
        "title": "Match",
        "binders": "(x y : ℕ) (h1 : x = y + 1) (h2 : y + 1 = 5)",
        "statement": "x = 5",
        "quest": "New card: exact wins if the goal is exactly one of your facts.",
        "hint": "Swap x first. Does the goal look like one of your facts now?",
        "hand": ["rw", "exact"],
    },
    {
        "id": "tutorial-5",
        "title": "Backwards",
        "binders": "(x y : ℕ) (h1 : y = x + 3) (h2 : y = 7)",
        "statement": "x + 3 = 7",
        "quest": "There's no y in the goal to swap…",
        "hint": "A swap can go the other way: ← h1 turns x + 3 into y.",
        "hand": ["rw", "exact"],
    },
    {
        "id": "tutorial-6",
        "title": "Mirror",
        "binders": "(x y z : ℕ) (h1 : x = y + 1) (h2 : (y + 1) + (y + 1) = z)",
        "statement": "z = x + x",
        "quest": "New card: symm swaps the left and right sides of the goal.",
        "hint": "h2 has z on the right. One swap changes every x at once.",
        "hand": ["symm", "rw", "exact"],
    },
    {
        "id": "tutorial-7",
        "title": "Chain",
        "binders": "(a b c d : ℕ) (h1 : a = b) (h2 : b = c) (h3 : d = c)",
        "statement": "a = d",
        "quest": "Follow the chain from a to d — the last link points the wrong way.",
        "hint": "Two swaps get you to c. Then make the goal look like h3.",
        "hand": ["rw", "rw", "symm", "exact"],
    },
    {
        "id": "tutorial-8",
        "title": "Boss",
        "binders": "(v w x y z : ℕ) (h1 : x + y = 10) (h2 : z = x + y) (h3 : w = z) (h4 : y = 4) (h5 : 10 + 10 = v)",
        "statement": "v = w + w",
        "quest": "Everything you've learned. Not every fact is your friend.",
        "hint": "Work from w towards 10, and finish with h5. h4 is a trap.",
        "hand": ["symm", "rw", "rw", "rw", "exact"],
    },
]

_ALGEBRA = [
    {
        "id": "algebra-1",
        "title": "Flip",
        "binders": "(a b c : ℕ)",
        "statement": "a + b + c = c + (b + a)",
        "quest": "New card: add_comm flips the two sides of a +.",
        "hint": "a + b + c really means (a + b) + c. Which + do you flip?",
        "hand": ["add_comm", "add_comm", "rfl"],
    },
    {
        "id": "algebra-2",
        "title": "Flip ×",
        "binders": "(a b c d : ℕ)",
        "statement": "a * b + c * d = d * c + a * b",
        "quest": "New card: mul_comm flips the two sides of a ×.",
        "hint": "A flip changes that piece everywhere it appears — on both sides.",
        "hand": ["add_comm", "mul_comm", "rfl"],
    },
    {
        "id": "algebra-3",
        "title": "Spread",
        "binders": "(a b c : ℕ)",
        "statement": "a * (b + c) = c * a + a * b",
        "quest": "New card: mul_add multiplies out a bracket.",
        "hint": "Plan the flips before you spend them.",
        "hand": ["mul_add", "add_comm", "mul_comm", "rfl"],
    },
    {
        "id": "algebra-4",
        "title": "Gather",
        "binders": "(a b c : ℕ)",
        "statement": "a * b + c * a = (c + b) * a",
        "quest": "New card: ← mul_add pulls out a shared factor — if the pieces line up.",
        "hint": "Gather only works when the shared number is in the same place in both.",
        "hand": ["factor", "add_comm", "mul_comm", "rfl"],
    },
    {
        "id": "algebra-5",
        "title": "Don't tidy up",
        "binders": "(a b : ℕ) (h : a + 0 = b)",
        "statement": "0 + a = b",
        "quest": "New card: add_zero throws away a + 0. But is that what you want?",
        "hint": "exact needs the goal to look exactly like h.",
        "hand": ["add_zero", "add_comm", "symm", "exact"],
    },
    {
        "id": "algebra-6",
        "title": "Regroup",
        "binders": "(a b c : ℕ)",
        "statement": "a + (b + c) = (a + c) + b",
        "quest": "New card: add_assoc slides the brackets over. Flips can't move c out of its brackets — only this can.",
        "hint": "Slide brackets — on either side — until both sides group the same pair. Then flip.",
        "hand": ["add_assoc", "add_comm", "add_comm", "rfl"],
    },
    {
        "id": "algebra-7",
        "title": "Wrong way round",
        "binders": "(a b c y : ℕ) (h1 : y = a + b) (h2 : 2 * a = c)",
        "statement": "y * 2 = b * 2 + c",
        "quest": "To use h2 you need a 2 × a — but only one of the 2s may move.",
        "hint": "Spread while the 2 is still behind; flip only the piece that becomes 2 × a.",
        "hand": ["rw", "rw", "mul_add", "factor", "mul_comm", "add_comm", "rfl"],
    },
    {
        "id": "algebra-8",
        "title": "Boss",
        "binders": "(w x y z : ℕ) (h1 : y = x + 0) (h2 : 2 * x + 2 * z = w)",
        "statement": "w = (z + y) * 2",
        "quest": "Turn the goal into h2. Not every card is your friend.",
        "hint": "Mirror first. Spread last.",
        "hand": ["symm", "rw", "add_zero", "mul_comm", "add_comm", "mul_add", "factor", "add_assoc", "exact"],
    },
]

_WORLDS = [(_WORLD, _LEVELS), ("Algebra World", _ALGEBRA)]

# Flatten the worlds into one chain of levels; "next" runs on into the next world.
_ALL = [(world, i, lvl, len(lvls)) for world, lvls in _WORLDS for i, lvl in enumerate(lvls)]
LEVELS = {}
for _k, (_world, _i, _lvl, _total) in enumerate(_ALL):
    _next = _ALL[_k + 1] if _k + 1 < len(_ALL) else None
    LEVELS[_lvl["id"]] = {
        **_lvl,
        "world": _world,
        "number": _i + 1,
        "total": _total,
        "prev": _ALL[_k - 1][2]["id"] if _k > 0 else None,
        "next": _next[2]["id"] if _next else None,
        "world_end": _next is None or _next[0] != _world,
    }

FIRST = _ALL[0][2]["id"]
