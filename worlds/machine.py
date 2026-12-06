"""Machine World: see levels.py for the format; stories in stories/leancards-machine.json.

Functions as machines: an input goes in, an output comes out. Mathlib's own
∘ (one machine feeding the next), Function.Injective (no two inputs share
an output), Function.Surjective (every output is reached) and
Function.Bijective (both). A machine with a rule is given as a fact,
hf : ∀ x, f x = 2 * x + 1: "Run the machine" swaps f x for what the rule
says. Cards are scripted, as in Parity World.
"""
from levels import EXACT, INTRO, S, _CLASH, _WORK_OUT, _name, _suppose  # noqa: F401


def _run(*opts):
    """Run the machine: swap f x for what its rule says (rewrite, not rw, so
    the arithmetic is left for Work it out)."""
    return {"name": "rw", "title": "Run the machine", "art": "f x → 2x + 1", "kind": "swap", "reuse": True,
            "pickTitle": "Run which machine?",
            "text": "Swap a machine's output for what its rule says it is.",
            "help": "hf says what f does to any input: f x = 2 × x + 1. So wherever f is given an input, "
                    "you can swap it for the rule's answer: f 3 becomes 2 × 3 + 1. (Lean writes f(3) as f 3.)",
            "options": [{"label": label, "tactic": tactic} for label, tactic in opts]}


def _chain(*opts):
    """Feed through: (g ∘ f) x is g (f x)."""
    opts = opts or (("(g ∘ f) x → g (f x)", "simp only [Function.comp_apply]"),)
    return {"name": "Function.comp_apply", "title": "Feed through", "art": "(g ∘ f) x → g (f x)", "kind": "mirror",
            "reuse": True, "when": {"any": "∘"}, "pickTitle": "Where?",
            "text": "g ∘ f is f, then g: the input goes through f, and f's output into g.",
            "help": "g ∘ f (\"g after f\") is a machine made of two: put x in, f turns it into f x, and that goes "
                    "straight into g. So (g ∘ f) x is g (f x). Feed through spells that out, everywhere it can.",
            "options": [{"label": label, "tactic": tactic} for label, tactic in opts]}


_SAME = {"name": "funext", "title": "Same everywhere", "art": "∀ x, f x = g x ⇒ f = g", "kind": "power",
         "reuse": True, "when": {"goal": "="},
         "text": "Two machines are the same if they give the same output for every input.",
         "help": "To prove two functions are equal, you can't look inside them: you check what they do. "
                 "Take any input x; if both give the same output for it, they're the same machine. "
                 "The goal becomes: their outputs for x are equal.",
         "options": [{"label": "any input x", "tactic": "funext x"}]}
_ID = {"name": "id_eq", "title": "Do nothing", "art": "id x → x", "kind": "mirror", "reuse": True,
       "when": {"any": "id"},
       "text": "id is the machine that gives back what you put in.",
       "help": "id x = x for every x: the do-nothing machine.",
       "options": [{"label": "id x → x", "tactic": "simp only [id_eq]"}]}
_BOTH = {"name": "constructor", "title": "Both", "art": "A ∧ B", "kind": "power", "when": {"goal": "∧"},
         "text": "To prove A and B, prove each in turn.",
         "options": [{"label": "two goals", "tactic": "constructor"}]}
# (decide: plain numbers, for when a counterexample is checked)
_WORK_NUMS = {"name": "decide", "title": "Work it out", "art": "(0 + 1)² → 1", "kind": "finish", "reuse": True,
              "text": "Work out a statement about actual numbers, and finish if it's true.",
              "help": "Work it out does the arithmetic: (1 + 1)² is 4. If the statement is true, that finishes "
                      "it; if it's false, it says so.",
              "options": [{"label": "work it out", "tactic": "decide"}]}


def _look(*what):
    say = {"Injective": ("Injective f: f a = f b only when a = b", "Function.Injective"),
           "Surjective": ("Surjective f: every y has an x with f x = y", "Function.Surjective"),
           "Bijective": ("Bijective f: injective and surjective", "Function.Bijective")}
    return {"name": "unfold", "title": "Look inside", "art": "Injective f ⇔ …", "kind": "mirror", "reuse": True,
            "when": {"any": "|".join(what)}, "pickTitle": "Spell out…",
            "text": "Spell out what injective or surjective means.",
            "help": "Injective: no two inputs share an output (if f a = f b, then a = b). "
                    "Surjective: every output is reached (for every y there's an x with f x = y). "
                    "Bijective: both.",
            "options": [{"label": say[w][0], "tactic": f"unfold {say[w][1]} at *"} for w in what]}


def _two(label="a and b, with f a = f b"):
    """Injective: take two inputs that give the same output."""
    return {"name": "intro", "title": "Two inputs", "art": "f a = f b ⊢ a = b", "kind": "power",
            "when": {"goal": "Injective|^∀ ⦃"},
            "text": "To show no two inputs share an output: take any two that do, and show they're the same.",
            "help": "Injective f says: whenever f a = f b, a = b. So take any a and b, suppose f a = f b "
                    "(that's h), and prove a = b.",
            "options": [{"label": label, "tactic": "intro a b h"}]}


def _target(name="y"):
    """Surjective: take any target."""
    return {"name": "intro", "title": "Any target", "art": "∀ y, ∃ x, f x = y", "kind": "power",
            "when": {"goal": "Surjective|^∀"},
            "text": "To show every output is reached: take any target, and find an input that reaches it.",
            "help": "Surjective f says: for every y there's an x with f x = y. So take any y; the goal "
                    "becomes ∃ x, f x = y, and you name the x.",
            "options": [{"label": f"any target {name}", "tactic": f"intro {name}"}]}


def _try(prompt, *opts):
    """Suppose it's injective / two functions are equal, try inputs, check."""
    return {"suppose": {**_suppose(prompt), "when": {"goal": "^¬|≠"}},
            "try": {"name": "have", "title": "Try inputs", "art": "= ?", "kind": "power", "once": "option",
                    "pickTitle": "Try which?", "text": "Try what you're supposing on some inputs.",
                    "options": [{"label": label, "tactic": tactic} for label, tactic in opts]}}


def _check(tactic="exact absurd (h' (by decide)) (by decide)"):
    return {"name": "decide", "title": "Check it", "art": "1 = −1?", "kind": "finish", "reuse": True,
            "text": "Check a fact about actual numbers: if it can't be true, you've found the clash.",
            "help": "If h' says a true thing about actual numbers gives a false one, that's impossible: "
                    "Check it finishes. If it doesn't, try other inputs.",
            "options": [{"label": "h' can't be true", "tactic": tactic}]}


def _ask(*opts):
    return {"name": "obtain", "title": "Ask for a target", "art": "∃ x, f x = 0", "kind": "power", "once": "option",
            "pickTitle": "Which target?",
            "text": "Surjective promises an input for every target: ask it for one.",
            "help": "If f is surjective, then for any target y there's an input n with f n = y. Pick a y: you "
                    "get n, and the fact hn: f n = y.",
            "options": [{"label": label, "tactic": tactic} for label, tactic in opts]}


_F21 = "(f : ℕ → ℕ) (hf : ∀ x, f x = 2 * x + 1)"
_RUN21 = _run(("f x → 2 × x + 1", "rewrite [hf]"))

WORLD = [
    {
        "id": "machine-1", "title": "The machine", "theorem": None, "mathlib": True,
        "binders": _F21, "statement": "f 3 = 7",
        "learn": "A function is a machine: put a number in, get one out. Its rule says what comes out.",
        "hint": "Run the machine on 3, then work it out.",
        "cards": ["run", "omega"],
        "scripts": {"run": _RUN21, "omega": _WORK_OUT},
        "solution": [S("run"), S("omega")],
    },
    {
        "id": "machine-1b", "title": "Backwards", "theorem": None, "mathlib": True, "bonus": True,
        "binders": _F21, "statement": "∃ x, f x = 11",
        "learn": "Which input gives 11? Name it.",
        "hint": "2 × ? + 1 = 11",
        "cards": ["name", "run", "omega"],
        "scripts": {"name": _name("4", "5", "6", "11"), "run": _RUN21, "omega": _WORK_OUT},
        "solution": [S("name", 1), S("run"), S("omega")],
    },
    {
        "id": "machine-1c", "title": "Always odd", "theorem": None, "mathlib": True, "bonus": True,
        "binders": _F21, "statement": "∀ x, Odd (f x)",
        "learn": "Whatever goes in, this machine's output is odd.",
        "hint": "Take any x. Run the machine: 2 × x + 1 = 2 × ? + 1",
        "cards": ["intro", "run", "name", "omega"],
        "scripts": {"run": _RUN21, "name": _name("x", "x + 1", "2 * x"), "omega": _WORK_OUT},
        "solution": [INTRO("x"), S("run"), S("name", 0), S("omega")],
    },
    {
        "id": "machine-2", "title": "Machines in series", "theorem": None, "mathlib": True,
        "binders": "(f g : ℕ → ℕ) (hf : ∀ x, f x = x + 1) (hg : ∀ x, g x = 2 * x) (x : ℕ)",
        "statement": "(g ∘ f) x = 2 * x + 2",
        "learn": "g ∘ f is a new machine: f, then g. The input goes into f, and f's output goes into g.",
        "hint": "Feed through, then run both machines.",
        "cards": ["chain", "run", "omega"],
        "scripts": {"chain": _chain(),
                    "run": _run(("f: f x → x + 1", "rewrite [hf]"), ("g: g x → 2 × x", "rewrite [hg]")),
                    "omega": _WORK_OUT},
        "solution": [S("chain"), S("run", 0), S("run", 1), S("omega")],
    },
    {
        "id": "machine-2b", "title": "Order matters", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(f g : ℕ → ℕ) (hf : ∀ x, f x = x + 1) (hg : ∀ x, g x = x ^ 2)",
        "statement": "∃ x, (g ∘ f) x ≠ (f ∘ g) x",
        "learn": "Add one then square, or square then add one: is it the same machine?",
        "hint": "Try an input. Watch out: for one of them, the two orders agree.",
        "cards": ["name", "chain", "run", "work"],
        "scripts": {"name": _name("0", "1", "2"), "chain": _chain(),
                    "run": _run(("f: f x → x + 1, both of them", "rewrite [hf, hf]"),
                                ("g: g x → x², both of them", "rewrite [hg, hg]")),
                    "work": _WORK_NUMS},
        "solution": [S("name", 1), S("chain"), S("run", 0), S("run", 1), S("work")],
    },
    {
        "id": "machine-3", "title": "The same machine", "theorem": None, "mathlib": True,
        "binders": "", "statement": "(fun x : ℕ => 2 * x) = (fun x => x + x)",
        "learn": "Two machines are equal when they give the same output for every input, however they're built.",
        "hint": "Take any input x. Then: 2 × x = x + x?",
        "cards": ["same", "omega"],
        "scripts": {"same": _SAME, "omega": _WORK_OUT},
        "solution": [S("same"), S("omega")],
    },
    {
        "id": "machine-3b", "title": "Doing nothing", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "{A B : Type} (f : A → B)", "statement": "f ∘ id = f ∧ id ∘ f = f",
        "opening": "refine ⟨?id_first, ?id_after⟩",
        "learn": "id does nothing. Doing nothing before f, or after it, leaves f.",
        "hint": "Same everywhere, feed through, then id x is x.",
        "cards": ["same", "chain", "id"],
        "scripts": {"same": _SAME, "chain": _chain(("(f ∘ g) x → f (g x)", "simp only [Function.comp_apply]")),
                    "id": _ID},
        "solution": [S("same"), S("chain"), S("id"), S("same"), S("chain"), S("id")],
    },
    {
        "id": "machine-3c", "title": "Brackets", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "{A B C D : Type} (f : A → B) (g : B → C) (h : C → D)", "statement": "h ∘ (g ∘ f) = (h ∘ g) ∘ f",
        "learn": "Order matters for ∘. Brackets don't.",
        "hint": "Follow one input x through both.",
        "cards": ["same", "chain"],
        "scripts": {"same": _SAME, "chain": _chain(("(f ∘ g) x → f (g x)", "simp only [Function.comp_apply]"))},
        "solution": [S("same"), S("chain")],
    },
    {
        "id": "machine-3d", "title": "Agreeing isn't enough", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "(fun x : ℕ => x * x) ≠ (fun x => 2 * x)",
        "learn": "Two machines that agree on some inputs can still be different. One input where they don't is enough.",
        "hint": "Suppose they're equal: then they agree on every input. Try a few.",
        "cards": ["suppose", "try", "check"],
        "scripts": {**_try("Suppose they're the same machine",
                           ("x = 0: 0 × 0 = 2 × 0", "have h' : 0 * 0 = 2 * 0 := congrFun h 0"),
                           ("x = 1: 1 × 1 = 2 × 1", "have h' : 1 * 1 = 2 * 1 := congrFun h 1"),
                           ("x = 2: 2 × 2 = 2 × 2", "have h' : 2 * 2 = 2 * 2 := congrFun h 2")),
                    "check": _check("exact absurd h' (by decide)")},
        "solution": [S("suppose"), S("try", 1), S("check")],
    },
    {
        "id": "machine-4", "title": "No collisions", "theorem": None, "mathlib": True,
        "binders": "(f : ℕ → ℕ) (hf : ∀ x, f x = 2 * x)", "statement": "Function.Injective f",
        "learn": "Injective: no two inputs share an output. If f a = f b, then a = b.",
        "hint": "Take two inputs with the same output. Run the machine in h, and cancel the 2s.",
        "cards": ["look", "two", "run", "cancel"],
        "scripts": {"look": _look("Injective"), "two": _two(),
                    "run": _run(("in h: f a, f b → 2 × a, 2 × b", "rewrite [hf, hf] at h")),
                    "cancel": {"name": "Nat.eq_of_mul_eq_mul_left", "title": "Cancel", "art": "2a = 2b ⇒ a = b",
                               "kind": "finish",
                               "text": "If twice one number is twice another, they're the same number.",
                               "help": "You can divide both sides of 2 × a = 2 × b by 2 (it isn't 0): a = b.",
                               "options": [{"label": "h: 2 × a = 2 × b, so a = b",
                                            "tactic": "exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num) h"}]}},
        "solution": [S("two"), S("run"), S("cancel")],
    },
    {
        "id": "machine-4b", "title": "A collision", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(f : ℤ → ℤ) (hf : ∀ x, f x = x ^ 2)", "statement": "¬ Function.Injective f",
        "learn": "Squaring isn't injective. Find two inputs that collide.",
        "hint": "Which number has the same square as 1?",
        "cards": ["suppose", "try", "run", "check"],
        "scripts": {**_try("Suppose squaring is injective",
                           ("a = 0, b = 1", "have h' := @h 0 1"),
                           ("a = 1, b = 2", "have h' := @h 1 2"),
                           ("a = 1, b = −1", "have h' := @h 1 (-1)")),
                    "run": _run(("in h': f a, f b → a², b²", "rewrite [hf, hf] at h'")),
                    "check": _check()},
        "solution": [S("suppose"), S("try", 2), S("run"), S("check")],
    },
    {
        "id": "machine-5", "title": "Reach every number", "theorem": None, "mathlib": True,
        "binders": "(f : ℤ → ℤ) (hf : ∀ x, f x = x + 1)", "statement": "Function.Surjective f",
        "learn": "Surjective: every output is reached. For each target y, name an input that lands on it.",
        "hint": "Take any target y. Which x gives x + 1 = y?",
        "cards": ["look", "target", "name", "run", "omega"],
        "scripts": {"look": _look("Surjective"), "target": _target(), "name": _name("y", "y + 1", "y - 1"),
                    "run": _run(("f x → x + 1", "rewrite [hf]")), "omega": _WORK_OUT},
        "solution": [S("target"), S("name", 2), S("run"), S("omega")],
    },
    {
        "id": "machine-5b", "title": "Missed", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(f : ℕ → ℕ) (hf : ∀ x, f x = 2 * x)", "statement": "¬ Function.Surjective f",
        "learn": "Doubling has no collisions. But does it reach every number?",
        "hint": "Suppose it does, and ask for a number it can't make.",
        "cards": ["suppose", "ask", "run", "omega"],
        "scripts": {"suppose": _suppose("Suppose doubling reaches every number"),
                    "ask": _ask(("target 0", "obtain ⟨n, hn⟩ := h 0"), ("target 1", "obtain ⟨n, hn⟩ := h 1"),
                                ("target 2", "obtain ⟨n, hn⟩ := h 2")),
                    "run": _run(("in hn: f n → 2 × n", "rewrite [hf] at hn")), "omega": _WORK_OUT},
        "solution": [S("suppose"), S("ask", 1), S("run"), S("omega")],
    },
    {
        "id": "machine-5c", "title": "Halving", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(f : ℕ → ℕ) (hf : ∀ x, f x = x / 2)", "statement": "Function.Surjective f ∧ ¬ Function.Injective f",
        "learn": "Halving, rounding down (5 / 2 = 2): it reaches every number, but it has collisions.",
        "hint": "To land on y, start from twice y. For a collision: what is 1 / 2, rounded down?",
        "cards": ["both", "target", "name", "run", "omega", "suppose", "try", "check"],
        "scripts": {"both": _BOTH, "target": _target(), "name": _name("y", "y / 2", "2 * y"),
                    "run": _run(("f x → x / 2", "rewrite [hf]"), ("in h': f a, f b → a / 2, b / 2", "rewrite [hf, hf] at h'")),
                    "omega": _WORK_OUT,
                    **_try("Suppose halving is injective",
                           ("a = 0, b = 1", "have h' := @h 0 1"), ("a = 1, b = 2", "have h' := @h 1 2"),
                           ("a = 2, b = 4", "have h' := @h 2 4")),
                    "check": _check()},
        "solution": [S("both"), S("target"), S("name", 2), S("run", 0), S("omega"),
                     S("suppose"), S("try", 0), S("run", 1), S("check")],
    },
    {
        "id": "machine-6", "title": "Reverse the machine", "theorem": None, "mathlib": True,
        "binders": "(f : ℤ → ℤ) (hf : ∀ x, f x = x + 1)",
        "statement": "∃ g : ℤ → ℤ, (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y",
        "learn": "A machine can be named too. Build one that undoes f, whichever comes first.",
        "hint": "f adds 1. What undoes that?",
        "cards": ["name", "both", "intro", "run", "omega"],
        "scripts": {"name": {**_name(), "pickTitle": "Which machine?",
                             "text": "Show there is a machine by building one.",
                             "help": "To prove there is a machine g that does something, build one: say what g does "
                                     "to any input y. The goal then asks you to show your g works.",
                             "options": [{"label": f"g y = {e}", "tactic": f"refine ⟨fun y => {t}, ?_⟩; beta_reduce"}
                                         for e, t in (("y + 1", "y + 1"), ("y − 1", "y - 1"), ("−y", "-y"))]},
                    "both": _BOTH, "run": _run(("f x → x + 1", "rewrite [hf]")), "omega": _WORK_OUT},
        "solution": [S("name", 1), S("both"), INTRO("x"), S("run"), S("omega"), INTRO("y"), S("run"), S("omega")],
    },
    {
        "id": "machine-6b", "title": "Halfway back", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(f g : ℕ → ℕ) (hf : ∀ n, f n = n + 1) (hg : ∀ n, g n = n - 1)",
        "statement": "(∀ n, g (f n) = n) ∧ ¬ ∀ n, f (g n) = n",
        "learn": "On whole numbers, 0 − 1 is 0: there's nothing below 0. So taking 1 away undoes adding 1, but not the other way round.",
        "hint": "The second part: which n goes wrong?",
        "cards": ["both", "intro", "run", "omega", "suppose", "try"],
        "scripts": {"both": _BOTH,
                    "run": _run(("f n → n + 1", "rewrite [hf]"), ("g n → n − 1", "rewrite [hg]"),
                                ("in h': both", "rewrite [hg, hf] at h'")),
                    "omega": _WORK_OUT, "suppose": _suppose("Suppose f (g n) = n always"),
                    "try": {"name": "have", "title": "Try a number", "art": "n = ?", "kind": "power", "once": "option",
                            "pickTitle": "Try which?", "text": "Try what you're supposing on a number.",
                            "options": [{"label": f"n = {n}", "tactic": f"have h' := h {n}"} for n in (0, 1, 5)]}},
        "solution": [S("both"), INTRO("n"), S("run", 0), S("run", 1), S("omega"),
                     S("suppose"), S("try", 0), S("run", 2), S("omega")],
    },
    {
        "id": "machine-7", "title": "Collisions don't chain", "theorem": "injective_comp_machine", "mathlib": True,
        "binders": "{A B C : Type} (f : A → B) (g : B → C) (hf : Function.Injective f) (hg : Function.Injective g)",
        "statement": "Function.Injective (g ∘ f)",
        "learn": "Neither machine has collisions, so the chain has none: work back through g, then through f.",
        "hint": "Take a and b with g (f a) = g (f b). g has no collisions, so f a = f b. And f has none…",
        "cards": ["two", "chain", "undo", "exact"],
        "scripts": {"two": _two("a and b, with (g ∘ f) a = (g ∘ f) b"),
                    "chain": _chain(("in h", "simp only [Function.comp_apply] at h")),
                    "undo": {"name": "have", "title": "No collisions", "art": "f a = f b ⇒ a = b", "kind": "swap",
                             "once": "option", "pickTitle": "Which machine?",
                             "text": "A machine with no collisions: if its outputs are equal, so were its inputs.",
                             "options": [{"label": "f: f a = f b gives a = b", "tactic": "have h2 := hf h1"},
                                         {"label": "g: g (f a) = g (f b) gives f a = f b", "tactic": "have h1 := hg h"}]}},
        "solution": [S("two"), S("chain"), S("undo", 1), S("undo", 0), EXACT("h2")],
    },
    {
        "id": "machine-8", "title": "Bijections compose", "theorem": "bijective_comp_machine", "mathlib": True,
        "binders": "{A B C : Type} (f : A → B) (g : B → C) (hf : Function.Bijective f) (hg : Function.Bijective g)",
        "statement": "Function.Bijective (g ∘ f)",
        "learn": "Bijective: injective and surjective. Chain two, and you get one: no collisions, and every target reached.",
        "hint": "No collisions: you proved it. Every target c: ask g for a b that reaches c, then ask f for an a that reaches b.",
        "cards": ["look", "apart", "both", "use_inj", "target", "ask", "name", "chain", "swap", "exact"],
        "scripts": {"look": _look("Bijective", "Injective", "Surjective"),
                    "apart": {"name": "obtain", "title": "Take apart", "art": "A ∧ B ⇒ A, B", "kind": "swap",
                              "once": "option", "pickTitle": "Take apart which?",
                              "text": "Bijective is two facts: injective and surjective. Split it.",
                              "options": [{"label": "hf: f is injective, and surjective", "tactic": "obtain ⟨hfi, hfs⟩ := hf"},
                                          {"label": "hg: g is injective, and surjective", "tactic": "obtain ⟨hgi, hgs⟩ := hg"}]},
                    "both": {**_BOTH, "when": {"goal": "∧|Bijective"},
                             "text": "To prove A and B, prove each in turn. Bijective is two things: injective, and surjective."},
                    "use_inj": {"name": "injective_comp_machine", "title": "Collisions don't chain",
                                "art": "Injective f, g ⇒ Injective (g ∘ f)", "kind": "finish",
                                "text": "You proved it: if f and g have no collisions, nor does g ∘ f.",
                                "options": [{"label": "f and g are injective, so g ∘ f is",
                                             "tactic": "exact injective_comp_machine f g hfi hgi"}]},
                    "target": _target("c"),
                    "ask": {**_ask(("g, for c: some b with g b = c", "obtain ⟨b, hb⟩ := hgs c"),
                                   ("f, for b: some a with f a = b", "obtain ⟨a, ha⟩ := hfs b")),
                            "pickTitle": "Ask which machine?"},
                    "name": _name("a", "b"),
                    "chain": _chain(),
                    "swap": {"name": "rw", "title": "Swap in", "art": "f a → b", "kind": "swap",
                             "text": "Swap f a for what it equals.",
                             "options": [{"label": "f a → b", "tactic": "rewrite [ha]"}]}},
        "solution": [S("apart", 0), S("apart", 1), S("both"), S("use_inj"), S("target"), S("ask", 0), S("ask", 1),
                     S("name", 0), S("chain"), S("swap"), EXACT("hb")],
    },
    {
        "id": "machine-8b", "title": "Not the other way", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(f g : ℕ → ℕ) (hf : ∀ n, f n = n + 1) (hg : ∀ n, g n = n - 1)",
        "statement": "g ∘ f = id ∧ ¬ Function.Surjective f",
        "learn": "If g ∘ f does nothing, it's certainly a bijection. Must f be one? No.",
        "hint": "The first: same everywhere. The second: which target does adding 1 never reach?",
        "cards": ["both", "same", "chain", "id", "run", "omega", "suppose", "ask"],
        "scripts": {"both": _BOTH, "same": _SAME, "chain": _chain(), "id": _ID,
                    "run": _run(("f n → n + 1", "rewrite [hf]"), ("g n → n − 1", "rewrite [hg]"),
                                ("in hn: f n → n + 1", "rewrite [hf] at hn")),
                    "omega": _WORK_OUT, "suppose": _suppose("Suppose f reaches every number"),
                    "ask": _ask(("target 0", "obtain ⟨n, hn⟩ := h 0"), ("target 1", "obtain ⟨n, hn⟩ := h 1"),
                                ("target 5", "obtain ⟨n, hn⟩ := h 5"))},
        "solution": [S("both"), S("same"), S("chain"), S("id"), S("run", 0), S("run", 1), S("omega"),
                     S("suppose"), S("ask", 0), S("run", 2), S("omega")],
    },
]
