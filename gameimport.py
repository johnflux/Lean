"""Import games written for lean4game (github.com/leanprover-community/lean4game).

A lean4game game is a Lean project: Game.lean (title, introduction, world
order), one file per world (its levels, in order), one file per level, and
Doc files (explanations of tactics, theorems and definitions). They use the
GameServer's commands (World, Level, Statement, Hint, ...), which need that
server to compile. We don't run those: we *read* them, and give Lean only
what it needs to check a move:

  header  = the game's own Lean definitions (e.g. Metadata.lean, a
            Definitions file) + every theorem proved in an earlier level
            (stated, with `sorry` — each was checked in its own level)
  level   = the level's statement, proved by the moves played so far

Games live in games/<id>/ (a clone of the game's repository; not committed).
"""
import os
import re

ROOT = os.path.dirname(os.path.abspath(__file__))
GAMES_DIR = os.path.join(ROOT, "games")

# Every GameServer command (anything else at the top of a level file is
# real Lean, and is kept).
GAME_COMMANDS = {"World", "Level", "Title", "Introduction", "Conclusion", "Statement", "Info", "Languages",
                 "CaptionShort", "CaptionLong", "CoverImage", "Dependency", "MakeGame", "TacticDoc",
                 "TheoremDoc", "DefinitionDoc", "LemmaDoc", "Hint", "Branch", "Template", "Hole", "import"}
# Commands that are the GameServer's, not Lean's: their arguments are read,
# then the command is dropped from anything sent to Lean.
DSL_ARGS = ("NewTactic", "NewTheorem", "NewDefinition", "NewHiddenTactic", "DisabledTactic",
            "DisabledTheorem", "OnlyTactic", "OnlyTheorem", "TheoremTab", "LemmaTab")


# ---------- reading Lean source ----------

def lean_string(src, i):
    """Read a Lean string literal starting at src[i] == '"'. Returns (text, end)."""
    assert src[i] == '"'
    out, j = [], i + 1
    while j < len(src):
        c = src[j]
        if c == "\\" and j + 1 < len(src):
            nxt = src[j + 1]
            out.append({"n": "\n", "t": "\t", '"': '"', "\\": "\\"}.get(nxt, "\\" + nxt))
            j += 2
            continue
        if c == '"':
            return "".join(out), j + 1
        out.append(c)
        j += 1
    raise ValueError("unterminated string")


def command_string(src, name):
    """The string argument of a top-level command like `Title "..."`."""
    m = re.search(rf'^{name}\s+"', src, re.M)
    if not m:
        return None
    return lean_string(src, m.end() - 1)[0]


def strip_comments_and_strings(src):
    """Blank out strings and comments (keeping length), to search code safely."""
    out = list(src)
    i = 0
    while i < len(src):
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = len(src) if j < 0 else j
        elif src.startswith("/-", i):
            j = src.find("-/", i + 2)
            j = len(src) if j < 0 else j + 2
        elif src[i] == '"':
            j = lean_string(src, i)[1]
        else:
            i += 1
            continue
        for k in range(i, j):
            if out[k] != "\n":
                out[k] = " "
        i = j
    return "".join(out)


def imports(src):
    return re.findall(r"^import\s+(\S+)", src, re.M)


def module_path(game_dir, module):
    return os.path.join(game_dir, *module.split(".")) + ".lean"


def doc_before(src, pos):
    """The /-- doc -/ comment right before position pos, if any."""
    before = src[:pos].rstrip()
    if not before.endswith("-/"):
        return None
    start = before.rfind("/--")
    return before[start + 3:-2].strip() if start >= 0 else None


# ---------- docs: tactics, theorems, definitions ----------

def read_docs(game_dir):
    docs = {"tactic": {}, "theorem": {}, "definition": {}}
    for dirpath, _, files in os.walk(os.path.join(game_dir, "Game")):
        for f in files:
            if not f.endswith(".lean"):
                continue
            src = open(os.path.join(dirpath, f), encoding="utf-8").read()
            for kind, cmd in (("tactic", "TacticDoc"), ("theorem", "TheoremDoc"), ("definition", "DefinitionDoc")):
                for m in re.finditer(rf"^{cmd}\s+(\S+)(?:\s+as\s+\"([^\"]*)\")?(?:\s+in\s+\"([^\"]*)\")?", src, re.M):
                    docs[kind][m.group(1)] = {"text": doc_before(src, m.start()) or "",
                                              "display": m.group(2) or m.group(1), "tab": m.group(3)}
    return docs


# ---------- levels ----------

def lean_commands(src, code):
    """The real Lean in a stretch of a level file (e.g. `alias x := y`): every
    top-level command that isn't one of the GameServer's. `code` is `src`
    with strings and comments blanked, so command boundaries are reliable."""
    lines, kept, cur, keep = code.split("\n"), [], [], False
    src_lines = src.split("\n")

    def flush():
        if keep and cur:
            kept.append("\n".join(src_lines[k] for k in cur))

    for k, line in enumerate(lines):
        if line and not line[0].isspace():  # a new top-level command
            flush()
            cur, keep = [k], line.split()[0] not in GAME_COMMANDS and line.split()[0] not in DSL_ARGS
        elif cur:
            cur.append(k)
    flush()
    return "\n".join(kept)

def strip_game_tactics(proof):
    """Remove the GameServer's in-proof commands from a reference proof:
    Hint "..." (possibly over several lines) and Branch blocks (alternative
    paths for its hint system, indented under `Branch`)."""
    lines, out, i = proof.split("\n"), [], 0
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        indent = len(line) - len(line.lstrip())
        if s.startswith("Branch"):
            i += 1
            while i < len(lines) and (not lines[i].strip() or len(lines[i]) - len(lines[i].lstrip()) > indent):
                i += 1
            continue
        if s.startswith("· Hint"):
            # a bullet whose first line is a hint: keep the bullet, lose the hint
            text = "\n".join(lines[i:])
            q = text.index('"')
            end = lean_string(text, q)[1]
            out.append(line[:indent] + "·")
            i += text[:end].count("\n") + 1
            continue
        if s.startswith("Hint"):
            # skip to the end of its string, which may span lines
            text = "\n".join(lines[i:])
            q = text.index('"')
            end = lean_string(text, q)[1]
            i += text[:end].count("\n") + 1
            continue
        out.append(line)
        i += 1
    # drop blank lines, keep the rest exactly (indentation matters)
    return "\n".join(l for l in out if l.strip())


def parse_level(path):
    src = open(path, encoding="utf-8").read()
    code = strip_comments_and_strings(src)
    level = {
        "file": path,
        "world": (re.search(r'^World\s+"([^"]+)"', src, re.M) or [None, None])[1],
        "number": int(re.search(r"^Level\s+(\d+)", src, re.M).group(1)),
        "title": command_string(src, "Title") or "",
        "introduction": command_string(src, "Introduction") or "",
        "conclusion": command_string(src, "Conclusion") or "",
    }
    for cmd in DSL_ARGS:
        level[cmd] = [n for m in re.finditer(rf"^{cmd}\s+(.+)$", code, re.M) for n in m.group(1).split()]
    # Statement [name] binders : goal := by proof
    m = re.search(r"^Statement\b", code, re.M)
    start = m.end()
    by = code.index(":= by", start)
    head = src[start:by].strip()
    name = None
    nm = re.match(r"([^\s(\[{:]+)\s*", head)
    if nm and nm.group(1) not in (":",):
        name, head = nm.group(1), head[nm.end():]
    # split binders from goal at the first top-level ":" (outside brackets)
    depth, split = 0, None
    for k, ch in enumerate(head):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and depth == 0:
            split = k
            break
    level["theorem"] = name
    level["binders"] = head[:split].strip()
    level["statement"] = re.sub(r"\s+", " ", head[split + 1:]).strip()
    level["doc"] = doc_before(src, m.start())
    level["lean"] = lean_commands(src[:m.start()], code[:m.start()])
    concl = re.search(r"^Conclusion\b", code[by:], re.M)
    proof = src[by + len(":= by"): by + concl.start() if concl else len(src)]
    level["proof"] = strip_game_tactics(proof)
    return level


# ---------- the game ----------

def load_game(game_id):
    game_dir = os.path.join(GAMES_DIR, game_id)
    main = open(os.path.join(game_dir, "Game.lean"), encoding="utf-8").read()
    world_modules = [m for m in imports(main) if m.startswith("Game.Levels.")]
    deps = re.findall(r"^Dependency\s+(.+)$", strip_comments_and_strings(main), re.M)
    edges = [tuple(x.strip() for x in d.split("→")) for d in deps]

    worlds = {}
    for mod in world_modules:
        wsrc = open(module_path(game_dir, mod), encoding="utf-8").read()
        wid = re.search(r'^World\s+"([^"]+)"', wsrc, re.M).group(1)
        levels = [parse_level(module_path(game_dir, lm)) for lm in imports(wsrc) if lm.startswith(mod + ".")]
        levels.sort(key=lambda l: l["number"])
        worlds[wid] = {"id": wid, "title": command_string(wsrc, "Title") or wid,
                       "introduction": command_string(wsrc, "Introduction") or "", "levels": levels}

    # World order: a topological sort of the Dependency arrows, ties broken
    # by the order Game.lean imports them.
    order, placed = [], set()
    ids = list(worlds)
    while len(order) < len(ids):
        for w in ids:
            if w not in placed and all(a in placed for a, b in edges if b == w):
                order.append(w)
                placed.add(w)
                break
        else:  # a cycle: just append the rest in import order
            order += [w for w in ids if w not in placed]
            break

    # The game's own Lean (definitions, notations, tactic macros): every
    # Game.* module the levels import that isn't a level, world or doc file.
    level_files = {l["file"] for w in worlds.values() for l in w["levels"]}
    support, seen = [], set()

    def visit(mod):
        if mod in seen or not mod.startswith("Game."):
            return
        seen.add(mod)
        path = module_path(game_dir, mod)
        if not os.path.exists(path) or path in level_files or ".Doc." in mod or mod in world_modules:
            return
        src = open(path, encoding="utf-8").read()
        for dep in imports(src):
            visit(dep)
        support.append(re.sub(r"^import\s+\S+\s*$", "", src, flags=re.M))

    for w in worlds.values():
        for l in w["levels"]:
            for mod in imports(open(l["file"], encoding="utf-8").read()):
                visit(mod)

    # Notations the game defines, by the name they stand for: the pieces of
    # text that give each away in a goal (ModEq → "≡", "(mod").
    prelude = "\n".join(support)
    notations = {}
    for m in re.finditer(r"^notation[^\n]*?=>\s*([A-Za-z_][\w.']*)", prelude, re.M):
        pieces = [p.strip() for p in re.findall(r'"([^"]*)"', m.group(0)) if p.strip()]
        notations.setdefault(m.group(1), []).extend(pieces)

    cover = re.search(r'^CoverImage\s+"([^"]+)"', main, re.M)
    return {
        "id": game_id,
        "dir": game_dir,
        "title": command_string(main, "Title") or game_id,
        "introduction": command_string(main, "Introduction") or "",
        "info": command_string(main, "Info") or "",
        "caption": command_string(main, "CaptionShort") or "",
        "cover": cover.group(1) if cover else None,
        "worlds": [worlds[w] for w in order],
        "dependencies": edges,
        "prelude": prelude,
        "notations": notations,
        "docs": read_docs(game_dir),
    }


def available_games():
    if not os.path.isdir(GAMES_DIR):
        return []
    return sorted(d for d in os.listdir(GAMES_DIR) if os.path.exists(os.path.join(GAMES_DIR, d, "Game.lean")))


# ---------- Lean source for a level ----------

def flat_levels(game):
    return [l for w in game["worlds"] for l in w["levels"]]


def library(game, level):
    """Every theorem proved in an earlier level, stated with `sorry`: each was
    checked in its own level, so here it only needs to exist."""
    out = []
    for l in flat_levels(game):
        if l.get("lean"):  # Lean the level file defines (aliases, ...): this level and later
            out.append(l["lean"] + "\n")
        if l is level:
            break
        if l["theorem"]:
            out.append(f"theorem {l['theorem']} {l['binders']} : {l['statement']} := by\n  sorry\n")
    return "\n".join(out)


def level_header(game, level):
    return f"{game['prelude']}\n\n{library(game, level)}"


def level_body(level, tactics):
    body = "\n".join(f"  {t}" for t in tactics) or "  skip"
    return f"theorem level {level['binders']} : {level['statement']} := by\n{body}\n"
