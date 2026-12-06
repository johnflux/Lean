"""Hotel World: see levels.py for the format; stories in stories/leancards-hotel.json.

The Infinite Hotel: rooms 0, 1, 2, …, every one taken, and yet there's
always room for more. Sizes of infinite sets, through maps the player
chooses. A map is chosen as a rule (a fact hf: "guest n goes to room
n + 1"), so the goal keeps a plain f and the rule is followed when wanted.
Injective: no two guests share a room. Surjective: every room has someone
in it. Bijective: both. The boss is Cantor's diagonal.
"""
from levels import S, _suppose, _name, _WORK_OUT


# ---------- cards ----------

def _move(dom, *opts, title="Move everyone", pick="Guest n moves to…"):
    """Choose the map: each option is (label, the rule as a Lean fact, a function that obeys it).
    The goal then speaks of f, and the rule is the fact hf."""
    return {"name": "use", "title": title, "art": "n ↦ ?", "kind": "power", "when": {"goal": "^∃"},
            "pickTitle": pick, "text": "Choose where every guest goes: one rule for all of them at once.",
            "help": "A map sends each guest to a room. Choose its rule: the goal then asks about f, "
                    "and the rule is a fact, hf, you can follow when you need it.",
            "options": [{"label": label,
                         "tactic": f"obtain ⟨f, hf⟩ : ∃ f : {dom}, {rule} := {build}; refine ⟨f, ?_⟩"}
                        for label, rule, build in opts]}


def _rule(art):
    return {"name": "simp", "title": "Follow the rule", "art": art, "kind": "swap", "reuse": True,
            "text": "Swap f of something for where the rule sends it.",
            "help": "hf is the map's rule. Following it turns f a into the room it names, in the goal "
                    "(and in h, if there's an h about f).",
            "options": [{"label": "follow hf", "tactic": "first | simp only [hf] at h ⊢ | simp only [hf]"}]}


_BOTH = {"name": "constructor", "title": "Both", "art": "A ∧ B", "kind": "power",
         "when": {"goal": "∧|^Function.Bijective"},
         "text": "Two things to prove: take them one at a time.",
         "help": "A ∧ B means A and B: prove each. Bijective means two things: injective (no two guests "
                 "share a room) and surjective (every room has someone in it).",
         "options": [{"label": "one at a time", "tactic": "constructor"}]}

_TWO_GUESTS = {"name": "intro", "title": "Two guests", "art": "f a = f b ⇒ a = b", "kind": "power",
               "when": {"goal": "^Function.Injective"},
               "text": "Injective: no two guests share a room. Take two guests in the same room, "
                       "and show they're the same guest.",
               "help": "Injective f means: if f a = f b then a = b. Two different guests never end up "
                       "in the same room. To prove it, take any a and b with f a = f b (fact h), "
                       "and show a = b.",
               "options": [{"label": "guests a and b, in the same room", "tactic": "intro a b h"}]}

_EVERY = {"name": "intro", "title": "Every guest", "art": "∀ n", "kind": "power", "when": {"goal": "^∀"},
          "text": "To prove something for every guest, take any guest n.",
          "options": [{"label": "any guest n", "tactic": "intro n"}]}

_ANY_ROOM = {"name": "intro", "title": "Any room", "art": "∀ m, ∃ a, f a = m", "kind": "power",
             "when": {"goal": "^Function.Surjective"},
             "text": "Surjective: every room has a guest in it. Take any room m, and say who's in it.",
             "help": "Surjective f means: for every room m, there's a guest a with f a = m. To prove it, "
                     "take any room m; the goal becomes ∃ a, f a = m. Then name the guest.",
             "options": [{"label": "any room m", "tactic": "intro m"}]}


def _no_sharing(pattern, *ctor):
    """Injective, checked case by case: who is a, who is b, then follow the rule."""
    return {"name": "rintro", "title": "No sharing", "art": "f a = f b ⇒ a = b", "kind": "finish",
            "when": {"goal": "^Function.Injective"},
            "text": "Check no two guests share a room: every kind of guest against every kind.",
            "help": "Injective: if f a = f b, then a = b. This card takes two guests a and b in the same "
                    "room, works out each case of who they are (by following the rule) and checks they're "
                    "the same guest. Any case it can't finish is left for you to look at: "
                    "a sign the map puts two guests in one room.",
            "options": [{"label": "check every pair",
                         "tactic": f"rintro {pattern} {pattern.replace('a', 'b')} h <;> "
                                   f"simp only [hf, {', '.join(ctor)}, reduceCtorEq] at h ⊢ <;> try omega"}]}


def _who(*pairs, reuse=True):
    """Name the guest in this room."""
    return {"name": "use", "title": "Who's in it?", "art": "∃ a, f a = m", "kind": "power", "flies": True,
            "pickTitle": "Which guest?", "when": {"goal": "^∃"},
            "text": "Say which guest is in this room.",
            "help": "To show room m has a guest, name the guest. Then the goal asks you to check "
                    "that guest really goes to room m.",
            **({"reuse": True} if reuse else {"once": "option"}),
            "options": [{"label": label, "tactic": f"refine ⟨{x}, ?_⟩"} for label, x in pairs]}


def _ask(*pairs):
    """A claimed list: ask it who's in some room."""
    return {"name": "obtain", "title": "Who's in room…?", "art": "∃ n, f n = m", "kind": "power",
            "once": "option", "pickTitle": "Ask about which room?",
            "text": "The map is supposed to reach every room. Ask it who's in one.",
            "help": "If the map reaches every room, then for the room you ask about there's a guest n "
                    "sent there (fact hn). Ask about the right room, and hn will be impossible.",
            "options": [{"label": label, "tactic": f"obtain ⟨n, hn⟩ := h {x}; beta_reduce at hn"}
                        for label, x in pairs]}


# Cantor's diagonal (the boss, and its bonus): suppose, build d, find it, look, clash.
def _cantor(var, suppose, places=("0", "k", "k + 1"), dom="ℕ"):
    return {
        "suppose": suppose,
        "build": {"name": "obtain", "title": "Build a sequence", "art": "d", "kind": "power", "once": "option",
                  "pickTitle": "Which sequence d?",
                  "text": "Make a new sequence of trues and falses, one place at a time, from the list.",
                  "help": "f lists sequences: guest n's is f n, and its place m is f n m. Build a sequence "
                          "d that can't be anyone's: make it differ from each guest's somewhere.",
                  "options": [{"label": f"d {var} = f {var} {var}: the diagonal",
                               "tactic": f"obtain ⟨d, hd⟩ : ∃ d : {dom} → Bool, ∀ {var}, d {var} = f {var} {var} := ⟨_, fun _ => rfl⟩"},
                              {"label": f"d {var} = !f {var} {var}: the diagonal, flipped",
                               "tactic": f"obtain ⟨d, hd⟩ : ∃ d : {dom} → Bool, ∀ {var}, d {var} = !f {var} {var} := ⟨_, fun _ => rfl⟩"},
                              {"label": "d = true everywhere",
                               "tactic": f"obtain ⟨d, hd⟩ : ∃ d : {dom} → Bool, ∀ {var}, d {var} = true := ⟨_, fun _ => rfl⟩"}]},
        "find": {"name": "obtain", "title": "Find it on the list", "art": "f k = d", "kind": "power",
                 "text": "Every sequence is on the list (hf), so d is too: it's guest k's.",
                 "options": [{"label": "d is guest k's sequence", "tactic": "obtain ⟨k, hk⟩ := hf d"}]},
        "look": {"name": "congrFun", "title": "Look at one place", "art": "f k k = d k", "kind": "power",
                 "once": "option", "pickTitle": "Which place?",
                 "text": "Two equal sequences agree at every place. Look at one.",
                 "options": [{"label": f"place {x}", "tactic": f"have h := congrFun hk ({x})"}
                             for x in places]},
        "rule": {"name": "rw", "title": "Follow the rule", "art": "d k → !f k k", "kind": "swap",
                 "text": "Swap d's value for what its rule says.",
                 "options": [{"label": "in h", "tactic": "rw [hd] at h"}]},
        "flip": {"name": "decide", "title": "True or false?", "art": "b = !b ✗", "kind": "finish",
                 "text": "f k k is true or false. Either way, check h.",
                 "help": "A true or false value is never equal to its own flip: true isn't !true, false "
                         "isn't !false. If h says it is, that's impossible.",
                 "options": [{"label": "f k k is true, or false", "tactic": "revert h; cases f k k <;> decide"}]},
    }


# ---------- levels ----------

WORLD = [
    {
        "id": "hotel-1", "title": "Room for one more", "theorem": "room_for_one_hotel", "mathlib": True,
        "binders": "", "statement": "∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ n, f n ≠ 0",
        "learn": "A map sends every guest to a room. Injective: no two guests share one.",
        "hint": "Move everyone along one. Then: two guests in the same room were already in the same room; "
                "and nobody is in room 0.",
        "cards": ["move", "both", "two_guests", "every", "rule", "omega"],
        "scripts": {"move": _move("ℕ → ℕ",
                                  ("room n (stay put)", "∀ n, f n = n", "⟨_, fun _ => rfl⟩"),
                                  ("room n + 1", "∀ n, f n = n + 1", "⟨_, fun _ => rfl⟩"),
                                  ("room 2 × n", "∀ n, f n = 2 * n", "⟨_, fun _ => rfl⟩"),
                                  ("room n − 1", "∀ n, f n = n - 1", "⟨_, fun _ => rfl⟩")),
                    "both": _BOTH, "two_guests": _TWO_GUESTS, "every": _EVERY,
                    "rule": _rule("f n → n + 1"), "omega": _WORK_OUT},
        "solution": [S("move", 1), S("both"), S("two_guests"), S("rule"), S("omega"),
                     S("every"), S("rule"), S("omega")],
    },
    {
        "id": "hotel-1b", "title": "A small inn", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ ∃ f : Fin 6 → Fin 5, Function.Injective f",
        "learn": "Six guests, five rooms: someone has to share. Only an infinite hotel escapes that.",
        "hint": "Suppose there's such a map. If nobody shares, there are at least as many rooms as guests.",
        "cards": ["suppose", "pigeons", "omega"],
        "scripts": {"suppose": {**_suppose("Suppose six guests fit in five rooms"), "options": [
                        {"label": "Suppose f fits six guests in five rooms", "tactic": "intro ⟨f, hf⟩"}]},
                    "pigeons": {"name": "Fintype.card_le_of_injective", "title": "Count the rooms",
                                "art": "guests ≤ rooms", "kind": "theorem",
                                "text": "If no two guests share a room, there are at least as many rooms as guests.",
                                "help": "Each guest has a room of their own, so the guests use up that many "
                                        "different rooms. (The pigeonhole principle.)",
                                "options": [{"label": "f is injective, so 6 ≤ 5",
                                             "tactic": "have h : 6 ≤ 5 := by simpa using Fintype.card_le_of_injective f hf"}]},
                    "omega": _WORK_OUT},
        "solution": [S("suppose"), S("pigeons"), S("omega")],
    },
    {
        "id": "hotel-2", "title": "Even rooms", "theorem": "even_rooms_hotel", "mathlib": True,
        "binders": "", "statement": "∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ n, Even (f n)",
        "learn": "Move everyone into the even rooms: nobody shares, and every odd room is free.",
        "hint": "Guest n to room 2 × n. Even (2 × n): name the half.",
        "cards": ["move", "both", "two_guests", "every", "rule", "name", "omega"],
        "scripts": {"move": _move("ℕ → ℕ",
                                  ("room n + 1", "∀ n, f n = n + 1", "⟨_, fun _ => rfl⟩"),
                                  ("room n + 2", "∀ n, f n = n + 2", "⟨_, fun _ => rfl⟩"),
                                  ("room 2 × n", "∀ n, f n = 2 * n", "⟨_, fun _ => rfl⟩"),
                                  ("room 3 × n", "∀ n, f n = 3 * n", "⟨_, fun _ => rfl⟩")),
                    "both": _BOTH, "two_guests": _TWO_GUESTS, "every": _EVERY,
                    "rule": _rule("f n → 2 × n"), "name": _name("n", "2 * n", "n + 1"), "omega": _WORK_OUT},
        "solution": [S("move", 2), S("both"), S("two_guests"), S("rule"), S("omega"),
                     S("every"), S("rule"), S("name", 0), S("omega")],
    },
    {
        "id": "hotel-3", "title": "Every room taken", "theorem": "one_more_guest_hotel", "mathlib": True,
        "binders": "", "statement": "∃ f : Option ℕ → ℕ, Function.Bijective f",
        "learn": "Surjective: every room has someone in it. To show it, say who's in each room.",
        "hint": "The newcomer to room 0, old guest n to room n + 1. Room 0, or a room k + 1: who's there?",
        "cards": ["move", "both", "no_sharing", "any_room", "split_room", "who", "rule"],
        "scripts": {"move": _move("Option ℕ → ℕ",
                                  ("newcomer → room 0, old guest n → room n",
                                   "f none = 0 ∧ ∀ n, f (some n) = n", "⟨fun x => x.elim 0 id, rfl, fun _ => rfl⟩"),
                                  ("newcomer → room 0, old guest n → room n + 1",
                                   "f none = 0 ∧ ∀ n, f (some n) = n + 1", "⟨fun x => x.elim 0 (· + 1), rfl, fun _ => rfl⟩"),
                                  ("newcomer → room 0, old guest n → room n + 2",
                                   "f none = 0 ∧ ∀ n, f (some n) = n + 2", "⟨fun x => x.elim 0 (· + 2), rfl, fun _ => rfl⟩"),
                                  pick="Where does everyone go?"),
                    "both": _BOTH, "no_sharing": _no_sharing("(_ | a)", "Option.some.injEq"),
                    "any_room": _ANY_ROOM,
                    "split_room": {"name": "rcases", "title": "Room 0, or later?", "art": "m = 0 | m = k + 1",
                                   "kind": "swap", "when": {"goal": "^∃"},
                                   "text": "Room m is room 0, or one of the rooms after it: take each case.",
                                   "options": [{"label": "room 0, or room k + 1", "tactic": "rcases m with _ | k"}]},
                    "who": _who(("the newcomer", "none"), ("old guest k", "some k"), ("old guest k + 1", "some (k + 1)"),
                                ("old guest 0", "some 0")),
                    "rule": _rule("f (some n) → n + 1")},
        "solution": [S("move", 1), S("both"), S("no_sharing"), S("any_room"), S("split_room"),
                     S("who", 0), S("rule"), S("who", 1), S("rule")],
    },
    {
        "id": "hotel-4", "title": "A busload", "theorem": "busload_hotel", "mathlib": True,
        "binders": "", "statement": "∃ f : ℕ ⊕ ℕ → ℕ, Function.Bijective f",
        "learn": "Infinitely many newcomers: the old guests take the even rooms, the bus the odd ones.",
        "hint": "Old guest n to room 2n, passenger n to room 2n + 1. Room m: is m even or odd?",
        "cards": ["move", "both", "no_sharing", "any_room", "even_odd", "who", "rule", "omega"],
        "scripts": {"move": _move("ℕ ⊕ ℕ → ℕ",
                                  ("old guest n → room n + 1, passenger n → room 0",
                                   "(∀ n, f (.inl n) = n + 1) ∧ ∀ n, f (.inr n) = 0",
                                   "⟨Sum.elim (· + 1) (fun _ => 0), fun _ => rfl, fun _ => rfl⟩"),
                                  ("old guest n → room n, passenger n → room n + 1",
                                   "(∀ n, f (.inl n) = n) ∧ ∀ n, f (.inr n) = n + 1",
                                   "⟨Sum.elim id (· + 1), fun _ => rfl, fun _ => rfl⟩"),
                                  ("old guest n → room 2n, passenger n → room 2n + 1",
                                   "(∀ n, f (.inl n) = 2 * n) ∧ ∀ n, f (.inr n) = 2 * n + 1",
                                   "⟨Sum.elim (2 * ·) (2 * · + 1), fun _ => rfl, fun _ => rfl⟩"),
                                  pick="Where does everyone go?"),
                    "both": _BOTH, "no_sharing": _no_sharing("(a | a)", "Sum.inl.injEq", "Sum.inr.injEq"),
                    "any_room": _ANY_ROOM,
                    "even_odd": {"name": "even_or_odd", "title": "Even or odd", "art": "Even m ∨ Odd m",
                                 "kind": "theorem", "when": {"goal": "^∃"},
                                 "text": "Every number is even or odd (you proved it): take each case.",
                                 "help": "You proved every number is even or odd. Room m is m = r + r, "
                                         "or m = 2 × k + 1: deal with each.",
                                 "options": [{"label": "room m is even, or odd",
                                              "tactic": "rcases even_or_odd m with ⟨r, hr⟩ | ⟨k, hk⟩"}]},
                    "who": _who(("old guest r", "Sum.inl r"), ("passenger r", "Sum.inr r"),
                                ("old guest k", "Sum.inl k"), ("passenger k", "Sum.inr k")),
                    "rule": _rule("f (inl n) → 2n"), "omega": _WORK_OUT},
        "solution": [S("move", 2), S("both"), S("no_sharing"), S("any_room"), S("even_odd"),
                     S("who", 0), S("rule"), S("omega"), S("who", 3), S("rule"), S("omega")],
    },
    {
        "id": "hotel-4b", "title": "Two more buses", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ f : ℕ ⊕ ℕ ⊕ ℕ → ℕ, Function.Bijective f",
        "learn": "Three groups: the old guests, bus A and bus B. Count in threes.",
        "hint": "Rooms 3q, 3q + 1, 3q + 2. Room m: what's left over when you divide by 3?",
        "cards": ["move", "both", "no_sharing", "any_room", "threes", "who", "rule", "omega"],
        "scripts": {"move": _move("ℕ ⊕ ℕ ⊕ ℕ → ℕ",
                                  ("old guest n → 2n, bus A → 2n + 1, bus B → 2n + 2",
                                   "(∀ n, f (.inl n) = 2 * n) ∧ (∀ n, f (.inr (.inl n)) = 2 * n + 1) ∧ "
                                   "∀ n, f (.inr (.inr n)) = 2 * n + 2",
                                   "⟨Sum.elim (2 * ·) (Sum.elim (2 * · + 1) (2 * · + 2)), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩"),
                                  ("old guest n → 3n, bus A → 3n + 1, bus B → 3n + 2",
                                   "(∀ n, f (.inl n) = 3 * n) ∧ (∀ n, f (.inr (.inl n)) = 3 * n + 1) ∧ "
                                   "∀ n, f (.inr (.inr n)) = 3 * n + 2",
                                   "⟨Sum.elim (3 * ·) (Sum.elim (3 * · + 1) (3 * · + 2)), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩"),
                                  pick="Where does everyone go?"),
                    "both": _BOTH, "no_sharing": _no_sharing("(a | a | a)", "Sum.inl.injEq", "Sum.inr.injEq"),
                    "any_room": _ANY_ROOM,
                    "threes": {"name": "obtain", "title": "Count in threes", "art": "m = 3q + 0, 1, 2", "kind": "swap",
                               "when": {"goal": "^∃"},
                               "text": "Divide m by 3: it's 3q, 3q + 1 or 3q + 2. Take each case.",
                               "options": [{"label": "m = 3q, 3q + 1 or 3q + 2",
                                            "tactic": "obtain ⟨q, hq | hq | hq⟩ : ∃ q, m = 3 * q ∨ m = 3 * q + 1 ∨ "
                                                      "m = 3 * q + 2 := ⟨m / 3, by omega⟩"}]},
                    "who": _who(("old guest q", "Sum.inl q"), ("bus A's passenger q", "Sum.inr (Sum.inl q)"),
                                ("bus B's passenger q", "Sum.inr (Sum.inr q)")),
                    "rule": _rule("f (inl n) → 3n"), "omega": _WORK_OUT},
        "solution": [S("move", 1), S("both"), S("no_sharing"), S("any_room"), S("threes"),
                     S("who", 0), S("rule"), S("omega"), S("who", 1), S("rule"), S("omega"),
                     S("who", 2), S("rule"), S("omega")],
    },
    {
        "id": "hotel-5", "title": "Negative rooms", "theorem": "every_integer_hotel", "mathlib": True,
        "binders": "", "statement": "∃ f : ℕ → ℤ, Function.Surjective f",
        "learn": "Rooms both ways, …, −2, −1, 0, 1, 2, …: alternate sides, and every room gets a guest.",
        "hint": "0, −1, 1, −2, 2, …: guest 2k to room k, guest 2k + 1 to room −(k + 1).",
        "cards": ["move", "any_room", "side", "who", "rule"],
        "scripts": {"move": _move("ℕ → ℤ",
                                  ("guest n → room n", "∀ n, f n = n", "⟨_, fun _ => rfl⟩"),
                                  ("guest n → room −n", "∀ n, f n = -n", "⟨_, fun _ => rfl⟩"),
                                  ("0, −1, 1, −2, 2, …: guest 2k → room k, guest 2k + 1 → room −(k + 1)",
                                   "(∀ k, f (2 * k) = k) ∧ ∀ k, f (2 * k + 1) = -(k + 1)",
                                   "⟨fun n => if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) + 1 : ℤ), "
                                   "fun k => by dsimp only; split_ifs <;> omega, fun k => by dsimp only; split_ifs <;> omega⟩"),
                                  pick="Where does guest n go?"),
                    "any_room": {**_ANY_ROOM, "art": "∀ z, ∃ n, f n = z",
                                 "options": [{"label": "any room z", "tactic": "intro z"}]},
                    "side": {"name": "obtain", "title": "Which side of 0?", "art": "z = k | z = −(k + 1)", "kind": "swap",
                             "when": {"goal": "^∃"},
                             "text": "Room z is 0 or above (z = k), or below (z = −(k + 1)). Take each case.",
                             "options": [{"label": "z = k, or z = −(k + 1)",
                                          "tactic": "obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, z = k ∨ z = -(k + 1) := "
                                                    "⟨if 0 ≤ z then z.toNat else (-z - 1).toNat, by split_ifs <;> omega⟩"}]},
                    "who": _who(("guest k", "k"), ("guest 2k", "2 * k"), ("guest 2k + 1", "2 * k + 1")),
                    "rule": _rule("f (2k) → k")},
        "solution": [S("move", 2), S("any_room"), S("side"), S("who", 1), S("rule"), S("who", 2), S("rule")],
    },
    {
        "id": "hotel-5b", "title": "Not every integer", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ Function.Surjective (fun n : ℕ => (n : ℤ))",
        "learn": "Guest n to room n fills infinitely many rooms, but not all of them.",
        "hint": "Which room does nobody get?",
        "cards": ["suppose", "ask", "omega"],
        "scripts": {"suppose": _suppose("Suppose every room gets a guest"),
                    "ask": _ask(("room −1", "(-1)"), ("room 0", "0"), ("room 7", "7")), "omega": _WORK_OUT},
        "solution": [S("suppose"), S("ask", 0), S("omega")],
    },
    {
        "id": "hotel-6", "title": "A hotel of hotels", "theorem": "grid_hotel", "mathlib": True,
        "binders": "", "statement": "∃ f : ℕ × ℕ → ℕ, Function.Bijective f",
        "learn": "A way back proves a bijection: if every guest can be sent back where they came from, "
                 "nobody shares a room and no room is empty.",
        "hint": "Walk round the squares. The way back is unpair. Follow the rule, then undo.",
        "cards": ["move", "way_back", "rule", "undo"],
        "scripts": {"move": _move("ℕ × ℕ → ℕ",
                                  ("(a, b) → room a + b", "∀ p, f p = p.1 + p.2", "⟨_, fun _ => rfl⟩"),
                                  ("(a, b) → room a", "∀ p, f p = p.1", "⟨_, fun _ => rfl⟩"),
                                  ("round the squares: (a, b) → room pair a b",
                                   "∀ p, f p = Nat.pair p.1 p.2", "⟨_, fun _ => rfl⟩"),
                                  pick="Guest (a, b) moves to…"),
                    "way_back": {"name": "Function.bijective_iff_has_inverse", "title": "A way back",
                                 "art": "g (f p) = p, f (g n) = n", "kind": "power", "once": "option",
                                 "when": {"goal": "^Function.Bijective"}, "pickTitle": "Room n goes back to…",
                                 "text": "Give a way back, g: each guest p goes to f p and back to p, "
                                         "and each room n goes to g n and back to n.",
                                 "help": "If g undoes f (g (f p) = p), two guests can't share a room: g would "
                                         "send that room back to both. If f undoes g (f (g n) = n), every room "
                                         "n has a guest: g n. So f is a bijection.",
                                 "options": [{"label": "(n, 0)",
                                              "tactic": "refine Function.bijective_iff_has_inverse.mpr "
                                                        "⟨fun n => (n, 0), fun p => ?_, fun n => ?_⟩ <;> dsimp only"},
                                             {"label": "unpair n: back round the squares",
                                              "tactic": "refine Function.bijective_iff_has_inverse.mpr "
                                                        "⟨Nat.unpair, fun p => ?_, fun n => ?_⟩"}]},
                    "rule": _rule("f p → pair p.1 p.2"),
                    "undo": {"name": "Nat.unpair_pair", "title": "There and back", "art": "unpair (pair a b) = (a, b)",
                             "kind": "theorem", "once": "option", "pickTitle": "Which?",
                             "text": "pair and unpair undo each other: walking round the squares forward, "
                                     "then back, gets you where you started.",
                             "options": [{"label": "unpair (pair a b) = (a, b)", "tactic": "exact Nat.unpair_pair _ _"},
                                         {"label": "pair (unpair n) = n", "tactic": "exact Nat.pair_unpair _"}]}},
        "solution": [S("move", 2), S("way_back", 1), S("rule"), S("undo", 0), S("rule"), S("undo", 1)],
    },
    {
        "id": "hotel-6b", "title": "One floor at a time", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "¬ Function.Surjective (fun n : ℕ => ((0, n) : ℕ × ℕ))",
        "learn": "List the guests of floor 0 first, then floor 1? You never finish floor 0.",
        "hint": "Who on the list is (1, 0)?",
        "cards": ["suppose", "ask", "compare"],
        "scripts": {"suppose": _suppose("Suppose the list reaches everyone"),
                    "ask": {**_ask(("(1, 0)", "(1, 0)"), ("(0, 5)", "(0, 5)"), ("(0, 0)", "(0, 0)")),
                            "pickTitle": "Ask about which guest?"},
                    "compare": {"name": "simp", "title": "Compare", "art": "(a, b) = (c, d)", "kind": "finish",
                                "text": "Two pairs are equal when both parts are. Check them.",
                                "options": [{"label": "compare both parts of hn",
                                             "tactic": "simp only [Prod.mk.injEq] at hn; omega"}]}},
        "solution": [S("suppose"), S("ask", 0), S("compare")],
    },
    {
        "id": "hotel-7", "title": "The missing sequence", "theorem": "cantor_hotel", "mathlib": True,
        "binders": "", "statement": "¬ ∃ f : ℕ → (ℕ → Bool), Function.Surjective f",
        "learn": "Some infinities are bigger: no list of guests can include every endless sequence of "
                 "trues and falses. Flip the diagonal.",
        "hint": "Make d differ from guest n's sequence at place n. If d were guest k's, look at place k.",
        "cards": ["suppose", "build", "find", "look", "rule", "flip"],
        "scripts": _cantor("n", {**_suppose("Suppose some list f has every sequence"), "options": [
            {"label": "Suppose some list f has every sequence", "tactic": "intro ⟨f, hf⟩"}]}),
        "solution": [S("suppose"), S("build", 1), S("find"), S("look", 1), S("rule"), S("flip")],
    },
    {
        "id": "hotel-7b", "title": "Any hotel at all", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(X : Type) (f : X → X → Bool)", "statement": "¬ Function.Surjective f",
        "learn": "The same trick works for any set of guests X, finite or infinite: there are always more "
                 "ways to pick some of them than there are guests.",
        "hint": "Exactly as before: flip the diagonal.",
        "cards": ["suppose", "build", "find", "look", "rule", "flip"],
        "scripts": _cantor("x", {**_suppose("Suppose f reaches every sequence"), "options": [
            {"label": "Suppose f reaches every sequence", "tactic": "intro hf"}]}, places=("k",), dom="X"),
        "solution": [S("suppose"), S("build", 1), S("find"), S("look", 0), S("rule"), S("flip")],
    },
]
