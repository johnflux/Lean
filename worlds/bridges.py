"""Bridges World: see levels.py for the format; stories in stories/leancards-bridges.json.

Graph theory: places joined by roads. Mathlib's SimpleGraph for the first
levels (G.Adj u v: a road joins u and v; G.Reachable u v: a route leads from
u to v; G.degree v: how many roads meet at v), up to the handshake lemma and
"odd places come in pairs". A simple graph can't have two roads between the
same two places, so Königsberg is a multigraph of our own: seven bridges with
ids (bridge : Fin 7 → Fin 4 × Fin 4, its two ends), and deg v counts the
bridges with an end at v. An Euler trail is supplied with its one property
(pairing: a place that isn't an end of the walk has even degree), which an
earlier level motivates. Cards are scripted, as in Parity World.
"""
from levels import EXACT, INTRO, S, _CLASH, _WORK_OUT, _name, _suppose  # noqa: F401


# ---------- cards ----------

def _opts(*pairs):
    return [{"label": label, "tactic": tactic} for label, tactic in pairs]


_BACK = {"name": "SimpleGraph.Adj.symm", "title": "Cross back", "art": "u — v ⇒ v — u", "kind": "finish",
         "reuse": True, "when": {"goal": "Adj"},
         "text": "Roads go both ways: a road from u to v is a road from v to u.",
         "help": "G.Adj u v says a road joins u and v. In this kind of map (a graph) roads have no direction, "
                 "so the same road joins v and u.",
         "options": _opts(("h, the other way round", "exact h.symm"))}

_CHECK = {"name": "decide", "title": "Check", "art": "0 ≠ 1 ✓", "kind": "finish", "reuse": True,
          "text": "Check a statement about a small, fully known map, place by place.",
          "help": "When everything is known (a few places, every road listed), Check works it all out and "
                  "finishes if the statement is true. If it's false, it says so.",
          "options": _opts(("check it", "decide"))}


def _cross(*pairs):
    return {"name": "SimpleGraph.Reachable.trans", "title": "Cross a road", "art": "a — b ⋯ d", "kind": "power",
            "reuse": True, "when": {"goal": "Reachable"}, "pickTitle": "Cross which road?",
            "text": "Take one road from where you stand. Then you only need a route from the other end.",
            "help": "G.Reachable a d says there's a route from a to d. If a road joins a and b, take it: "
                    "now you need a route from b to d. A road that doesn't start where you are can't be taken.",
            "options": _opts(*pairs)}


_ARRIVE = {"name": "SimpleGraph.Reachable.refl", "title": "You're there", "art": "d ⋯ d", "kind": "finish",
           "reuse": True, "when": {"goal": "Reachable"},
           "text": "A route from a place to itself: stay put.",
           "help": "G.Reachable d d: you're already there. The empty route, with no roads at all, does it.",
           "options": _opts(("stay put", "exact SimpleGraph.Reachable.refl _"))}


def _build(*pairs, title="Build a town"):
    return {"name": "use", "title": title, "art": "∃ G", "kind": "power", "once": "option",
            "when": {"goal": "^∃"}, "pickTitle": "Which roads?",
            "text": "Show there is such a map by drawing one.",
            "help": "The goal says there's a map (a graph) with some property. Prove it by drawing one: say which "
                    "places a road joins. The goal then asks you to show your map works.",
            "options": _opts(*pairs)}


def _theorem(name, title, art, text, *pairs, kind="swap"):
    return {"name": name, "title": title, "art": art, "kind": kind, "reuse": True,
            "text": text, "options": _opts(*pairs)}


def _handshake(*pairs):
    return _theorem("handshake_bridges", "Handshakes", "∑ deg = 2 × roads",
                    "You proved it: add up the degrees of every place, and you get twice the number of roads.",
                    *pairs)


def _same():
    return {"name": "funext", "title": "Place by place", "art": "∀ v, f v = g v", "kind": "power",
            "when": {"goal": "^deg ="},
            "text": "Two lists of degrees are equal if they agree at every place.",
            "help": "deg = ![5, 3, 3, 3] says: place 0 has degree 5, places 1, 2 and 3 have degree 3. "
                    "To prove it, take any place v and show deg v is what the list says.",
            "options": _opts(("any place v", "funext v"))}


def _count(*pairs):
    return {"name": "rw", "title": "List the bridges", "art": "deg v → #{bridges at v}", "kind": "swap",
            "reuse": True, "pickTitle": "Where?",
            "text": "Swap deg for its meaning (the bridges with an end there), and bridge for the actual list.",
            "help": "hdeg says what deg v is: the number of bridges i with an end at v. hb says what the "
                    "bridges are: bridge 0 joins place 0 and place 1, and so on. Swap both in, and "
                    "everything is plain counting.",
            "options": _opts(*pairs)}


_BRIDGES = ("(bridge : Fin 7 → Fin 4 × Fin 4) "
            "(hb : bridge = ![(0, 1), (0, 1), (0, 2), (0, 2), (0, 3), (1, 3), (2, 3)]) ")
_DEG = "(deg : Fin 4 → ℕ) (hdeg : ∀ v, deg v = (Finset.univ.filter fun i => (bridge i).1 = v ∨ (bridge i).2 = v).card)"
_FINITE = "(V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]"
_KONIGSBERG = _theorem("konigsberg_degrees_bridges", "Königsberg's degrees", "deg = ![5, 3, 3, 3]",
                       "You counted them: the island has 5 bridges, the other three places 3 each.",
                       ("deg = ![5, 3, 3, 3], in key", "rewrite [konigsberg_degrees_bridges bridge hb deg hdeg] at key"))

WORLD = [
    {
        "id": "bridges-1", "title": "Both ways", "theorem": None, "mathlib": True,
        "binders": "(V : Type) (G : SimpleGraph V) (u v : V)", "statement": "G.Adj u v → G.Adj v u",
        "learn": "A graph is places joined by roads. G.Adj u v: a road joins u and v. Roads go both ways.",
        "hint": "Assume the road h from u to v. Then cross it the other way.",
        "cards": ["intro", "exact", "back"],
        "scripts": {"back": _BACK},
        "solution": [INTRO("h"), S("back")],
    },
    {
        "id": "bridges-1b", "title": "One-way streets", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ R : Fin 2 → Fin 2 → Prop, R 0 1 ∧ ¬ R 1 0",
        "learn": "With one-way streets, a street from 0 to 1 needn't come back. Draw such a map.",
        "hint": "Two places, 0 and 1. Which streets do you want?",
        "cards": ["build", "check"],
        "scripts": {"build": _build(("every street both ways: a → b whenever a ≠ b",
                                     "refine ⟨fun a b => a ≠ b, ?_⟩; beta_reduce"),
                                    ("one street, from 0 to 1", "refine ⟨fun a b => a = 0 ∧ b = 1, ?_⟩; beta_reduce"),
                                    ("a street between any two", "refine ⟨fun a b => True, ?_⟩; beta_reduce"),
                                    title="Draw the streets"),
                    "check": _CHECK},
        "solution": [S("build", 1), S("check")],
    },
    {
        "id": "bridges-1c", "title": "No loops", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(V : Type) (G : SimpleGraph V) (v : V)", "statement": "¬ G.Adj v v",
        "learn": "In a simple graph a road joins two different places: no road goes from a place back to itself.",
        "hint": "Suppose there's a road from v to v. That breaks the rule for roads.",
        "cards": ["suppose", "back", "loop"],
        "scripts": {"suppose": _suppose("Suppose a road joins v to itself"), "back": _BACK,
                    "loop": {"name": "SimpleGraph.irrefl", "title": "No loops", "art": "¬ v — v", "kind": "finish",
                             "text": "A road always joins two different places.",
                             "help": "G.irrefl says no place has a road to itself. If h says one does, the two clash.",
                             "options": _opts(("h breaks the rule", "exact G.irrefl h"))}},
        "solution": [S("suppose"), S("loop")],
    },
    {
        "id": "bridges-2", "title": "Find a route", "theorem": None, "mathlib": True,
        "binders": "(V : Type) (G : SimpleGraph V) (a b c d e : V) "
                   "(hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hae : G.Adj a e)",
        "statement": "G.Reachable a d",
        "learn": "G.Reachable a d: there's a route from a to d, one road after another. Show it by walking it.",
        "hint": "From a, two roads. One leads on, one leads nowhere.",
        "cards": ["cross", "arrive"],
        "scripts": {"cross": _cross(("hab: from a to b", "refine hab.reachable.trans ?_"),
                                    ("hae: from a to e", "refine hae.reachable.trans ?_"),
                                    ("hbc: from b to c", "refine hbc.reachable.trans ?_"),
                                    ("hcd: from c to d", "refine hcd.reachable.trans ?_")),
                    "arrive": _ARRIVE},
        "solution": [S("cross", 0), S("cross", 2), S("cross", 3), S("arrive")],
    },
    {
        "id": "bridges-2b", "title": "Cut off", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "(V : Type) (G : SimpleGraph V) (a b : V) (side : V → Bool) "
                   "(h_edge : ∀ x y, G.Adj x y → side x = side y) (ha : side a = true) (hb : side b = false)",
        "statement": "¬ G.Reachable a b",
        "learn": "To show there's no route, find something no road changes: here, which side of the river you're on.",
        "hint": "Suppose there's a route. Every road keeps you on your side, so a and b are on the same side.",
        "cards": ["suppose", "follow", "swap", "clash"],
        "scripts": {"suppose": _suppose("Suppose a route leads from a to b"),
                    "follow": {"name": "have", "title": "Follow the route", "art": "side a = side b", "kind": "swap",
                               "text": "Walk the route one road at a time: no road changes the side, so the walk ends where it started.",
                               "help": "h_edge says a road never crosses the river: its two ends have the same side. "
                                       "A route is roads one after another, so its two ends have the same side too. "
                                       "The new fact is h'.",
                               "options": _opts(("along h: side a = side b",
                                                 "have h' : side a = side b := by obtain ⟨w⟩ := h; clear ha hb; "
                                                 "induction w with | nil => rfl | cons hadj _ ih => exact (h_edge _ _ hadj).trans ih"))},
                    "swap": {"name": "rw", "title": "Swap in", "art": "side a → true", "kind": "swap",
                             "text": "Swap in which side a and b are on.",
                             "options": _opts(("in h': side a → true, side b → false", "rewrite [ha, hb] at h'"))},
                    "clash": _CLASH},
        "solution": [S("suppose"), S("follow"), S("swap"), S("clash")],
    },
    {
        "id": "bridges-3", "title": "Connect the connections", "theorem": None, "mathlib": True,
        "binders": "(V : Type) (G : SimpleGraph V) (u v w : V) (h1 : G.Reachable u v) (h2 : G.Reachable v w)",
        "statement": "G.Reachable u w",
        "learn": "A route from u to v, then one from v to w, makes a route from u to w.",
        "hint": "Take out both routes, and glue them in the right order.",
        "cards": ["route", "glue"],
        "scripts": {"route": {"name": "obtain", "title": "Take the route", "art": "Reachable ⇒ walk", "kind": "swap",
                              "once": "option", "pickTitle": "Which route?",
                              "text": "Reachable says a route exists: take it out, and give it a name.",
                              "help": "G.Reachable u v promises a walk from u to v (G.Walk u v): a list of roads, "
                                      "each starting where the last one ended. Take it out to use it.",
                              "options": _opts(("h1: a walk p from u to v", "obtain ⟨p⟩ := h1"),
                                               ("h2: a walk q from v to w", "obtain ⟨q⟩ := h2"))},
                    "glue": {"name": "SimpleGraph.Walk.append", "title": "Glue", "art": "u ⋯ v ⋯ w", "kind": "finish",
                             "pickTitle": "Glue which way?",
                             "text": "Walk one route, then the other: if the first ends where the second starts.",
                             "help": "p.append q is p, then q. It's only a walk if p ends where q starts.",
                             "options": _opts(("p, then q", "exact ⟨p.append q⟩"), ("q, then p", "exact ⟨q.append p⟩"))}},
        "solution": [S("route", 0), S("route", 1), S("glue", 0)],
    },
    {
        "id": "bridges-3b", "title": "Neighbours of neighbours", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ G : SimpleGraph (Fin 3), G.Adj 0 1 ∧ G.Adj 1 2 ∧ ¬ G.Adj 0 2",
        "learn": "Routes chain together. Roads don't: a road from 0 to 1 and one from 1 to 2 needn't mean one from 0 to 2.",
        "hint": "Three places, 0, 1 and 2. Draw roads so that 0 and 2 aren't next door.",
        "cards": ["build", "check"],
        "scripts": {"build": _build(("a road between every two places",
                                     "refine ⟨SimpleGraph.fromRel (fun a b : Fin 3 => True), ?_⟩"),
                                    ("a row: 0 — 1 — 2",
                                     "refine ⟨SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val), ?_⟩"),
                                    ("no roads at all", "refine ⟨SimpleGraph.fromRel (fun a b : Fin 3 => False), ?_⟩")),
                    "check": {**_CHECK, "options": _opts(("check it", "simp only [SimpleGraph.fromRel_adj]; decide"))}},
        "solution": [S("build", 1), S("check")],
    },
    {
        "id": "bridges-4", "title": "Count every handshake", "theorem": "handshake_bridges", "mathlib": True,
        "binders": _FINITE, "statement": "∑ v, G.degree v = 2 * G.edgeFinset.card",
        "learn": "Add up how many roads meet at each place: you count every road twice, once at each end.",
        "hint": "Count the road-ends two ways: by place, then by road.",
        "cards": ["places", "roads"],
        "scripts": {"places": _theorem("SimpleGraph.dart_card_eq_sum_degrees", "Count ends by place",
                                       "∑ deg = #ends",
                                       "Each place has as many road-ends as roads meeting there: its degree. "
                                       "So the degrees add up to the number of road-ends.",
                                       ("∑ deg → the number of road-ends", "rewrite [← G.dart_card_eq_sum_degrees]")),
                    "roads": _theorem("SimpleGraph.dart_card_eq_twice_card_edges", "Count ends by road",
                                      "#ends = 2 × roads",
                                      "Every road has two ends: so there are twice as many road-ends as roads.",
                                      ("the road-ends are twice the roads",
                                       "exact G.dart_card_eq_twice_card_edges"), kind="finish")},
        "solution": [S("places"), S("roads")],
    },
    {
        "id": "bridges-4b", "title": "How many roads?", "theorem": None, "mathlib": True, "bonus": True,
        "binders": f"{_FINITE} (hsum : ∑ v, G.degree v = 16)", "statement": "G.edgeFinset.card = 8",
        "learn": "Count the roads without counting the roads: add up the degrees, and halve.",
        "hint": "Use the handshake theorem on hsum, then work it out.",
        "cards": ["handshake", "omega"],
        "scripts": {"handshake": _handshake(("in hsum", "rewrite [handshake_bridges V G] at hsum")),
                    "omega": _WORK_OUT},
        "solution": [S("handshake"), S("omega")],
    },
    {
        "id": "bridges-5", "title": "Odd ones come in pairs", "theorem": "odd_pairs_bridges", "mathlib": True,
        "binders": _FINITE, "statement": "Even (Finset.univ.filter fun v => Odd (G.degree v)).card",
        "learn": "In any map, the places where an odd number of roads meet come in pairs: there's an even number of them.",
        "hint": "A sum is even when it has an even number of odd parts. And this sum is twice something.",
        "cards": ["parts", "handshake", "twice"],
        "scripts": {"parts": _theorem("Finset.even_sum_iff_even_card_odd", "Odd parts", "Even ∑ ⇔ even # odd parts",
                                      "A sum of whole numbers is even exactly when an even number of its parts are odd.",
                                      ("even # odd degrees → Even ∑ deg",
                                       "rewrite [← Finset.even_sum_iff_even_card_odd]")),
                    "handshake": _handshake(("∑ deg → 2 × roads", "rewrite [handshake_bridges V G]")),
                    "twice": _theorem("even_two_mul", "Twice is even", "Even (2 × n)", "Twice anything is even.",
                                      ("2 × n is even", "exact even_two_mul _"), kind="finish")},
        "solution": [S("parts"), S("handshake"), S("twice")],
    },
    {
        "id": "bridges-5b", "title": "Seven friends", "theorem": None, "mathlib": True, "bonus": True,
        "binders": f"{_FINITE} (hcard : Fintype.card V = 7) (hdeg : ∀ v, G.degree v = 3)", "statement": "False",
        "learn": "Seven people, each shaking hands with exactly three others: it can't be done.",
        "hint": "Handshakes: the degrees add up to twice the roads. Add up seven 3s.",
        "cards": ["handshake", "add", "omega"],
        "scripts": {"handshake": _handshake(("the fact h: ∑ deg = 2 × roads", "have h := handshake_bridges V G")),
                    "add": {"name": "Finset.sum_const", "title": "Add up", "art": "3 + 3 + ⋯ + 3 = 7 × 3",
                            "kind": "swap",
                            "text": "Every degree is 3, and there are 7 places: add them up.",
                            "options": _opts(("in h: ∑ deg → 7 × 3",
                                              "simp only [hdeg, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at h"))},
                    "omega": _WORK_OUT},
        "solution": [S("handshake"), S("add"), S("omega")],
    },
    {
        "id": "bridges-5c", "title": "A lonely odd one", "theorem": None, "mathlib": True, "bonus": True,
        "binders": _FINITE, "statement": "(Finset.univ.filter fun v => Odd (G.degree v)).card ≠ 1",
        "learn": "No map has just one odd place.",
        "hint": "The odd places come in pairs: r + r of them. Can r + r be 1?",
        "cards": ["pairs", "unpack", "omega"],
        "scripts": {"pairs": _theorem("odd_pairs_bridges", "Odd ones in pairs", "Even #odd",
                                      "You proved it: the number of odd places is even.",
                                      ("the fact h: their number is even", "have h := odd_pairs_bridges V G")),
                    "unpack": {"name": "obtain", "title": "Unpack", "art": "Even n ⇒ n = r + r", "kind": "power",
                               "text": "Even says the number is r + r, for some r: give r a name.",
                               "options": _opts(("h: their number is r + r", "obtain ⟨r, hr⟩ := h"))},
                    "omega": _WORK_OUT},
        "solution": [S("pairs"), S("unpack"), S("omega")],
    },
    {
        "id": "bridges-5d", "title": "All odd", "theorem": None, "mathlib": True, "bonus": True,
        "binders": "", "statement": "∃ G : SimpleGraph (Fin 4), ∀ v, Odd (G.neighborSet v).ncard",
        "learn": "Odd places come in pairs. So can every place be odd? With four places, try.",
        "hint": "(G.neighborSet v).ncard is how many neighbours v has: its degree. You want 1 or 3 at every place.",
        "cards": ["build", "check"],
        "scripts": {"build": _build(("no roads at all", "refine ⟨⊥, ?_⟩"),
                                    ("a row: 0 — 1 — 2 — 3",
                                     "refine ⟨SimpleGraph.fromRel (fun a b : Fin 4 => a.val + 1 = b.val), ?_⟩"),
                                    ("a road between every two places", "refine ⟨⊤, ?_⟩")),
                    "check": {**_CHECK, "options": _opts(("check every place",
                                                         "intro v; rewrite [Set.ncard_eq_toFinset_card']; revert v; decide"))}},
        "solution": [S("build", 2), S("check")],
    },
    {
        "id": "bridges-6", "title": "In and out", "theorem": None, "mathlib": True,
        "binders": "(ins outs deg : ℕ) (hpass : ins = outs) (hdeg : deg = ins + outs)", "statement": "Even deg",
        "learn": "Walk through a place without starting or stopping there: every time you come in, you go out.",
        "hint": "Each visit uses one bridge in and one out. So deg is ins + ins.",
        "cards": ["name", "omega"],
        "scripts": {"name": _name("ins", "deg", "2"), "omega": _WORK_OUT},
        "solution": [S("name", 0), S("omega")],
    },
    {
        "id": "bridges-7", "title": "Count the bridges", "theorem": "konigsberg_degrees_bridges", "mathlib": True,
        "binders": _BRIDGES + _DEG, "statement": "deg = ![5, 3, 3, 3]",
        "learn": "Königsberg's seven bridges, each with a number: two can join the same two places, and still be two bridges.",
        "hint": "Place by place: list the bridges, then check.",
        "cards": ["same", "count", "check"],
        "scripts": {"same": _same(), "count": _count(("deg v → bridges at v; bridge → the list", "rewrite [hdeg, hb]")),
                    "check": {**_CHECK, "options": _opts(("check every place", "revert v; decide"))}},
        "solution": [S("same"), S("count"), S("check")],
    },
    {
        "id": "bridges-8", "title": "Seven bridges", "theorem": None, "mathlib": True,
        "binders": _BRIDGES + _DEG + " (Trail : Fin 4 → Fin 4 → Prop) "
                   "(pairing : ∀ s t, Trail s t → ∀ v, v ≠ s → v ≠ t → Even (deg v))",
        "statement": "¬ ∃ s t, Trail s t",
        "learn": "No walk crosses each of Königsberg's bridges exactly once. Four odd places, and a walk has only two ends.",
        "hint": "Suppose there's such a walk. Every place but its two ends must be even. Count the bridges, then try every start and finish.",
        "cards": ["suppose", "pass", "degrees", "check"],
        "scripts": {"suppose": {**_suppose("Suppose a walk from s to t crosses every bridge once"),
                                "options": _opts(("Suppose a walk from s to t crosses every bridge once",
                                                  "rintro ⟨s, t, h⟩"))},
                    "pass": _theorem("pairing", "Passing through", "v ≠ s, t ⇒ Even (deg v)",
                                     "A place the walk only passes through has even degree: in, out, in, out.",
                                     ("the fact key: places other than s and t are even", "have key := pairing s t h")),
                    "degrees": _KONIGSBERG,
                    "check": {**_CHECK, "title": "Try every start and finish",
                              "text": "Check every choice of start s and finish t, against what key says.",
                              "options": _opts(("every s and t", "clear h; revert s t; decide"))}},
        "solution": [S("suppose"), S("pass"), S("degrees"), S("check")],
    },
    {
        "id": "bridges-8b", "title": "Round trip", "theorem": None, "mathlib": True, "bonus": True,
        "binders": _BRIDGES + _DEG + " (Circuit : Prop) (all_even : Circuit → ∀ v, Even (deg v))",
        "statement": "¬ Circuit",
        "learn": "A round trip over every bridge once, ending where it began: every place is passed through, so every place is even.",
        "hint": "Suppose there's a round trip. Then every place is even. Is the island?",
        "cards": ["suppose", "pass", "degrees", "pick", "check"],
        "scripts": {"suppose": _suppose("Suppose there's a round trip"),
                    "pass": _theorem("all_even", "Passing through", "Circuit ⇒ Even (deg v)",
                                     "A round trip passes through every place: so every degree is even.",
                                     ("the fact key: every place is even", "have key := all_even h")),
                    "degrees": _KONIGSBERG,
                    "pick": {"name": "have", "title": "Look at a place", "art": "Even (deg v)", "kind": "power",
                             "once": "option", "pickTitle": "Which place?",
                             "text": "key is about every place: look at one.",
                             "options": _opts(("the island (place 0)", "have k := key 0"),
                                              ("the north bank (place 1)", "have k := key 1"))},
                    "check": {**_CHECK, "options": _opts(("k can't be true", "exact absurd k (by decide)"))}},
        "solution": [S("suppose"), S("pass"), S("degrees"), S("pick", 0), S("check")],
    },
    {
        "id": "bridges-8c", "title": "Knock one down", "theorem": None, "mathlib": True, "bonus": True,
        "binders": _BRIDGES + "(deg' : Fin 7 → Fin 4 → ℕ) "
                   "(hdeg' : ∀ i v, deg' i v = (Finset.univ.filter fun j => j ≠ i ∧ ((bridge j).1 = v ∨ (bridge j).2 = v)).card)",
        "statement": "∃ i, (Finset.univ.filter fun v => Odd (deg' i v)).card = 2",
        "learn": "Knock down one bridge, and only two places are odd. Then a walk can start at one and finish at the other.",
        "hint": "deg' i v is the degree of v once bridge i is gone. Pick a bridge, then count.",
        "cards": ["knock", "check"],
        "scripts": {"knock": {"name": "use", "title": "Knock down", "art": "bridge i ✗", "kind": "power", "once": "option",
                              "when": {"goal": "^∃"}, "pickTitle": "Which bridge?",
                              "text": "Pick a bridge to knock down.",
                              "options": _opts(("bridge 0: island to north bank", "refine ⟨0, ?_⟩"),
                                               ("bridge 4: island to east island", "refine ⟨4, ?_⟩"),
                                               ("bridge 5: north bank to east island", "refine ⟨5, ?_⟩"),
                                               ("bridge 6: south bank to east island", "refine ⟨6, ?_⟩"))},
                    "check": {**_CHECK, "options": _opts(("count the odd places",
                                                         "simp only [hdeg', hb]; decide"))}},
        "solution": [S("knock", 3), S("check")],
    },
]
