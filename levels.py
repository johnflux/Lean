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
        "binders": "(x y : ℕ)",
        "statement": "x + y = y + x",
        "quest": "New card: add_comm flips the two sides of a +.",
        "hint": "Flip either side so they match.",
        "hand": ["add_comm", "rfl"],
    },
    {
        "id": "algebra-2",
        "title": "Flip ×",
        "binders": "(a b c : ℕ)",
        "statement": "a * b + c = c + b * a",
        "quest": "New card: mul_comm flips the two sides of a ×.",
        "hint": "Flip the × on one side and the + on the other.",
        "hand": ["mul_comm", "add_comm", "rfl"],
    },
    {
        "id": "algebra-3",
        "title": "Clean up",
        "binders": "(x : ℕ)",
        "statement": "(x + 0) * 1 = 1 * x",
        "quest": "New cards: throw away + 0 and × 1.",
        "hint": "Finish only works when both sides are exactly the same — 1 × x isn't x yet.",
        "hand": ["add_zero", "mul_one", "mul_one", "rfl"],
    },
    {
        "id": "algebra-4",
        "title": "Regroup",
        "binders": "(a b c : ℕ)",
        "statement": "a + b + c = a + (c + b)",
        "quest": "New card: add_assoc moves the brackets in a sum.",
        "hint": "a + b + c really means (a + b) + c.",
        "hand": ["add_comm", "add_assoc", "rfl"],
    },
    {
        "id": "algebra-5",
        "title": "Spread",
        "binders": "(a b c : ℕ)",
        "statement": "a * (b + c) = a * c + a * b",
        "quest": "New card: mul_add multiplies out a bracket.",
        "hint": "Spread first, then tidy up the order.",
        "hand": ["mul_add", "add_comm", "rfl"],
    },
    {
        "id": "algebra-6",
        "title": "Wrong way round",
        "binders": "(a b y : ℕ) (h : y = a + b)",
        "statement": "y * 2 = 2 * a + 2 * b",
        "quest": "Spreading too early leaves you with too much to flip.",
        "hint": "Get the 2 in front before you spread.",
        "hand": ["rw", "mul_add", "mul_comm", "rfl"],
    },
    {
        "id": "algebra-7",
        "title": "Make it match",
        "binders": "(x y : ℕ) (h : 2 * x + 1 = y)",
        "statement": "y = 1 + x * 2",
        "quest": "Turn the goal into h, exactly.",
        "hint": "Mirror first, then make the left side look like h's.",
        "hand": ["symm", "add_comm", "mul_comm", "exact"],
    },
    {
        "id": "algebra-8",
        "title": "Boss",
        "binders": "(a b c : ℕ) (h1 : a = b + 0) (h2 : 1 * b = c)",
        "statement": "b * b = a * c",
        "quest": "Swap, clean up, finish. One card is a decoy.",
        "hint": "h2 points the wrong way for c.",
        "hand": ["rw", "rw", "add_zero", "mul_one", "mul_comm", "rfl"],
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
