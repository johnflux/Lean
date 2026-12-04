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
import json
import os
import re
import textwrap

ROOT = os.path.dirname(os.path.abspath(__file__))
GAMES_DIR = os.path.join(ROOT, "games")


def read_json(path, default=None):
    """A JSON file's contents — or `default` ({}), if it's missing or unreadable."""
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {} if default is None else default

# Every GameServer command (anything else at the top of a level file is
# real Lean, and is kept).
GAME_COMMANDS = {"World", "Level", "Title", "Introduction", "Conclusion", "Statement", "Info", "Languages",
                 "CaptionShort", "CaptionLong", "CoverImage", "Dependency", "MakeGame", "TacticDoc",
                 "TheoremDoc", "DefinitionDoc", "LemmaDoc", "Hint", "Branch", "Template", "Hole", "import",
                 "extend_docs"}
# (those written inside a proof)
IN_PROOF = {"Hint", "Branch", "Template", "Hole"}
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


# Some games (Robo) write their text as keys, translated by .i18n/<lang>/
# Game.json; the English is used when there is one.
_translations = {}


_SPANS = re.compile(r"```.*?```|\$\$.*?\$\$|\$[^$\n]*\$|`[^`\n]*`", re.S)


def tr(text):
    """The English for a game's text, if it has a translation. Keys have
    their maths and code replaced by §0, §1, … (put back afterwards), and
    may differ from the text by surrounding spaces."""
    if not text or not _translations:
        return text
    for t in (text, text.strip()):
        if t in _translations:
            return _translations[t]
    spans = _SPANS.findall(text)
    if spans:
        k = iter(range(len(spans)))
        key = _SPANS.sub(lambda _: f"§{next(k)}", text)
        for t in (key, key.strip()):
            if t in _translations:
                out = _translations[t]
                for i in reversed(range(len(spans))):  # (§10 before §1)
                    out = out.replace(f"§{i}", spans[i])
                return out
    return text


def _german_quotes(text):
    """„…“ left over from a German original reads as English “…”."""
    return re.sub(r"„([^„“\n]*)“", r"“\1”", text) if text else text


def command_string(src, name):
    """The string argument of a top-level command like `Title "..."`."""
    # (the command itself, not one in a comment: Robo keeps its German
    # originals commented out above the keys into its translations)
    code = strip_comments_and_strings(src)
    for m in re.finditer(rf"^{name}\b", code, re.M):
        q = re.match(r"\s*\"", src[m.end():])
        if q:
            return _german_quotes(tr(lean_string(src, m.end() + q.end() - 1)[0]).replace("\\{", "{"))
    return None


def strip_comments_and_strings(src):
    """Blank out strings and comments (keeping length), to search code safely."""
    out = list(src)
    i = 0
    while i < len(src):
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = len(src) if j < 0 else j
        elif src.startswith("/-", i):
            # block comments nest
            depth, j = 1, i + 2
            while j < len(src) and depth:
                if src.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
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
    return re.findall(r"^(?:public\s+|meta\s+)*import\s+(?:all\s+)?(\S+)", strip_comments_and_strings(src), re.M)


# Fixes for a game written for an older Lean and Mathlib than ours, applied
# to its files as they're read: (pattern, replacement), in order.
PATCHES = {
    "geometry": [
        # Mathlib has its own SSet now (simplicial sets)
        (r"\bSSet\b", "PointSet"),
        # Membership.mem takes the collection first since Lean v4.12
        (r"⟨PointSet\.mem⟩", "⟨fun a b => PointSet.mem b a⟩"),
        (r"⟨belongs\.mem⟩", "⟨fun p l => belongs.mem l p⟩"),
        (r"⟨λ x p ↦ p ∈ x⟩", "⟨fun x => {p | p ∈ x}⟩"),
    ],
    "knightsandknaves-lean4game": [
        # simp no longer touches ¬(a ↔ b), and the next line wants it as is
        (r"(?m)^[ \t]*simp at diff\n(?=(?:.*\n){0,12}?[ \t]*rw \[not_iff\] at diff)", ""),
    ],
    "realanalysisgame": [
        # its own linarith, copied from Mathlib's: Lean has names like these now too
        (r"\(← elabLinarithConfig cfg\)", "(← Mathlib.Tactic.elabLinarithConfig cfg)"),
        (r"<\| Linarith\.linarith\b", "<| Mathlib.Tactic.Linarith.linarith"),
        # `bound` no longer does odd powers of -1, or a function equal to a composite
        (r"(\(-1 : ℝ\) \^ \(2 \* N \+ 1\) = -1 := by )bound", r"\1simp [pow_succ, pow_mul]"),
        (r"(-a \(2 \* \(n \+ 1\) \+ 1\) by )bound\]", r"\1simp [pow_succ, pow_mul]]"),
        (r"(have f2 : a = c ∘ σ := by )bound", r"\1funext n; exact f1 n"),
        # field_simp leaves `3 < (n + 1) * ε` now, where bound runs out of time
        (r"(have f4 : \(1 : ℝ\) / \(n \+ 1\) < ε / 3 := by field_simp; )bound", r"\1linarith [hN2, f4'', hε']"),
        (r"(have f5 : \(1 : ℝ\) / \(m \+ 1\) < ε / 3 := by field_simp; )bound", r"\1linarith [hN2, f5'', hε']"),
        (r"(have f2 : \(1 : ℝ\) / \(n \+ 1\) < ε / 2 := by field_simp; )bound", r"\1linarith [hN2, f2'', hε]"),
        (r"(have h1 : \(1 : ℝ\) - 1 / \(n \+ 1\) ≤ 1 := by\n\s*field_simp\n\s*)bound", r"\1linarith"),
    ],
    "linearalgebragame": [
        # renamed in Mathlib (its deprecated alias is only for products)
        (r"\bsum_eq_sum_diff_singleton_add\b", "sum_eq_sum_sdiff_singleton_add"),
        # field_simp no longer finishes x * (1 - 1) = 0 off; simp does it all
        (r"\bfield_simp \[h_nonzero\]", "simp [h_nonzero]"),
    ],
}


def read_lean(path):
    """A game's Lean file, as a plain (non-module) file: newer games use
    Lean's module system (`module`, `public import`, `public section`), which
    only means something between compiled modules — not when we paste a
    game's files together."""
    src = open(path, encoding="utf-8").read()
    game = os.path.relpath(path, GAMES_DIR).split(os.sep)[0]
    for pattern, repl in PATCHES.get(game, []):
        src = re.sub(pattern, repl, src)
    src = re.sub(r"^module\s*$", "", src, flags=re.M)
    src = re.sub(r"^(?:public\s+|meta\s+)*import\s+\S+.*$", "", src, flags=re.M)
    src = re.sub(r"^(?:@\[expose\]\s*)?public\s+section\b", "section", src, flags=re.M)
    src = re.sub(r"^(@\[[^\]]*\]\s*)?public\s+(?:meta\s+)?", r"\1", src, flags=re.M)
    return src


def module_path(game_dir, module):
    return os.path.join(game_dir, *module.split(".")) + ".lean"


def doc_before(src, pos):
    """The /-- doc -/ comment right before position pos, if any."""
    before = src[:pos].rstrip()
    if not before.endswith("-/"):
        return None
    start = before.rfind("/--")
    # (\" as a string would have it: some games' docs were strings once —
    # nng4's ℕ, just called \"numbers\" — and a doc comment keeps it as written)
    return before[start + 3:-2].strip().replace('\\"', '"') if start >= 0 else None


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
                    docs[kind][m.group(1)] = {"text": tr(doc_before(src, m.start()) or ""),
                                              "display": m.group(2) or m.group(1), "tab": m.group(3)}
    return docs


# ---------- levels ----------

# Scope commands are part of a level's context (see parse_level), not kept
# as Lean of their own.
SCOPE = {"namespace", "end", "open", "variable", "section", "noncomputable", "set_option"}
# A line that starts a new command begins with a command word (others carry
# on the one before: indented lines, `[DecidableEq K]` continuing a binder
# list, and the column-0 tactic proofs some games write).
COMMAND_WORDS = {
    "theorem", "lemma", "def", "instance", "example", "abbrev", "structure", "class", "inductive", "axiom",
    "opaque", "namespace", "end", "section", "open", "variable", "universe", "set_option", "attribute",
    "notation", "infix", "infixl", "infixr", "prefix", "postfix", "macro", "macro_rules", "syntax", "elab",
    "elab_rules", "declare_syntax_cat", "noncomputable", "private", "protected", "partial", "unsafe", "mutual",
    "initialize", "builtin_initialize", "alias", "export", "local", "scoped", "omit", "include",
    "add_decl_doc", "register_simp_attr", "register_label_attr", "irreducible_def", "lemma", "termination_by",
    "decreasing_by", "public", "meta", "module", "import", "simproc", "dsimproc", "recall", "unseal", "seal",
    "nonrec", "suppress_compilation", "compile_inductive", "assert_not_exists", "library_note"}
_NEW_COMMAND = re.compile(r"[A-Za-z_@#«]")


def _starts_command(line):
    if not line or not _NEW_COMMAND.match(line[0]):
        return False
    if line[0] in "@#":
        return True
    word = re.match(r"[\w'.«»]+", line)
    word = word.group(0) if word else ""
    return word in COMMAND_WORDS or word in GAME_COMMANDS or word in DSL_ARGS


def split_commands(src, code=None):
    """A Lean file's top-level commands, as [(first word, text)]. `code` is
    `src` with strings and comments blanked, so boundaries are reliable;
    a command's trailing comments go with whatever comes next."""
    code = strip_comments_and_strings(src) if code is None else code
    lines, src_lines = code.split("\n"), src.split("\n")
    out, cur = [], []

    def flush():
        while cur and not lines[cur[-1]].strip():
            cur.pop()
        if cur:
            first = lines[cur[0]].split()[0]
            if first.startswith("@["):  # attributes: the command is what follows them
                after = "\n".join(lines[k] for k in cur).split("]", 1)[1].split()
                first = after[0] if after else first
            # (A continuation line at column 0 — `[DecidableEq K]` after a
            # `variable`, a proof written flush left — is indented: newer
            # Lean wants what continues a command to sit to its right.)
            # (All of them move together, so what's nested stays nested.)
            shift = "  " if any(lines[k][:1].strip() for k in cur[1:]) else ""
            text = [src_lines[cur[0]]] + [(shift + src_lines[k]) if src_lines[k].strip() else "" for k in cur[1:]]
            out.append((first, "\n".join(text)))

    # The last line was just `@[…]`, or ended `… in` (open X in, omit … in,
    # set_option … in): the command goes on below.
    goes_on = False
    for k, line in enumerate(lines):
        if _starts_command(line) and not goes_on:
            flush()
            cur = [k]
        elif cur:
            cur.append(k)
        if line.strip():
            goes_on = bool(re.fullmatch(r"\s*@\[[^\]]*\]\s*", line)
                           or re.match(r"\s*(?:open|omit|set_option|include|variable|attribute)\b.*\bin\s*$", line))
    flush()
    return out


PRIVATE_MARK = "-- (a private name, perhaps)"


def _own_fintype(cmd):
    """`deriving Fintype` doesn't work on our Mathlib (its proof fails to
    rewrite), so a plain enumeration — `inductive T | A | B` — gets its
    instance written out instead, listing the constructors in order."""
    m = re.match(r"(\s*inductive\s+(\S+)\s*((?:\|\s*[^\s|]+\s*)+))deriving\s+([^\n]*)$", cmd.rstrip(), re.S)
    if not m or "Fintype" not in m.group(4):
        return [cmd]
    head, name, ctors, derived = m.groups()
    rest = [d.strip() for d in derived.split(",") if d.strip() != "Fintype"]
    names = ", ".join(f"{name}.{c}" for c in re.findall(r"\|\s*([^\s|]+)", ctors))
    return [head.rstrip() + ("\n  deriving " + ", ".join(rest) if rest else "") + "\n",
            f"instance : Fintype {name} := Fintype.ofList [{names}] (fun x => by cases x <;> simp)\n"]


def close_scopes(cmds):
    """`end` commands for the namespaces and sections these leave open."""
    stack = []
    for c in cmds:
        m = re.match(r"(?:noncomputable\s+)?(namespace|section|end)\b\s*([^\s\n]*)", c)
        if not m:
            continue
        kind, name = m.groups()
        if kind == "end":
            if stack:
                stack.pop()
        else:
            stack.append(name)
    return [f"end {n}".strip() for n in reversed(stack)]


def _no_hints(text):
    """A lemma in a level file can have the GameServer's Hints in its proof
    too: they go, as from the level's own proof."""
    if re.search(r"^\s+(?:·\s*)?(?:Hint|Branch)\b", strip_comments_and_strings(text), re.M):
        return strip_game_tactics(text)
    return text


def lean_commands(src, code, keep_scope=False):
    """The real Lean in a stretch of a game file: every top-level command
    that isn't one of the GameServer's (and, unless keep_scope, not a scope
    command either — see parse_level)."""
    return "\n".join(_no_hints(text) for word, text in split_commands(src, code)
                     if word not in GAME_COMMANDS and word not in DSL_ARGS and (keep_scope or word not in SCOPE))


def strip_game_tactics(proof):
    """Remove the GameServer's in-proof commands from a reference proof:
    Hint "..." (possibly over several lines) and Branch blocks (alternative
    paths for its hint system, indented under `Branch`)."""
    lines, out, i = proof.split("\n"), [], 0
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        indent = len(line) - len(line.lstrip())
        if s.startswith("· Branch"):
            # a bullet whose first line is an alternative: keep the bullet
            out.append(line[:indent] + "·")
            indent += 2
        if s.startswith("Branch") or s.startswith("· Branch"):
            i += 1
            depth = 0  # inside a /- comment -/, a line flush left still belongs
            while i < len(lines) and (depth > 0 or not lines[i].strip()
                                      or len(lines[i]) - len(lines[i].lstrip()) > indent):
                depth = max(0, depth + lines[i].count("/-") - lines[i].count("-/"))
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


def proof_hints(proof, code):
    """The hints written into a reference proof, in order: [{text, hidden,
    step}], step = how many moves of the proof come before the hint. (Hints
    inside Branch blocks belong to other routes and are left out.)"""
    # (lines of `code` — comments and strings blanked — say what each line
    # is, so a hint in a comment, like Robo's German originals, isn't one)
    lines, clines, out, step, i = proof.split("\n"), code.split("\n"), [], 0, 0
    while i < len(lines):
        line = lines[i]
        s = clines[i].strip().lstrip("·").strip()
        indent = len(line) - len(line.lstrip())
        if s.startswith("Branch"):
            if clines[i].strip().startswith("·"):  # a bullet, then the Branch
                indent += 2
                step += 1
            i += 1
            # (a comment's lines are blank in `code`: they don't end the block)
            while i < len(lines) and (not clines[i].strip() or len(lines[i]) - len(lines[i].lstrip()) > indent):
                i += 1
            continue
        if s.startswith("Hint"):
            text = "\n".join(lines[i:])
            q = text.index('"')
            hint, end = lean_string(text, q)
            # {h} in a hint names something on the board: show it as code
            # (continuation lines are indented to fit the proof: not code —
            # and translation keys are written without that indent)
            first, _, rest = hint.partition("\n")
            hint = tr(first + ("\n" + textwrap.dedent(rest) if rest else ""))
            # (\{ is a literal brace — LaTeX's \begin\{aligned}, a set \\\{0,1\\} —
            # kept escaped until now so it isn't taken for one of these)
            hint = re.sub(r"(?<![\\{])\{([^{}\s]+)\}(?!\})", r"\1", hint)
            hint = _german_quotes(hint.replace("\\{", "{"))
            # Robo leaves some authors' notes as hints ("Explain `range f` …",
            # "Remind …"): not for the player. "Explain `simp`: what it does"
            # is the explanation itself.
            hint = re.sub(r"^Explain `[^`]+`: ", "", hint.strip())
            if not re.match(r"(Explain|Remind) ", hint):
                out.append({"text": hint, "hidden": "hidden := true" in text[:q], "step": step})
            i += text[:end].count("\n") + 1
            continue
        if s and not s.startswith("--"):
            step += 1
        i += 1
    return out


def parse_level(path):
    src = read_lean(path)
    code = strip_comments_and_strings(src)
    level = {
        "file": path,
        "world": (re.search(r'^World\s+"([^"]+)"', src, re.M) or [None, None])[1],
        "number": int(re.search(r"^Level\s+(\d+)", src, re.M).group(1)),
        "title": command_string(src, "Title") or "",
        "introduction": command_string(src, "Introduction") or "",
        "conclusion": command_string(src, "Conclusion") or "",
    }
    # (a list may go on over the lines below, indented further:
    #  OnlyTactic
    #    intro
    #    apply)
    # (or, from a bare `NewTheorem`, flush left until a blank line or the
    # next command, as Robo writes them)
    def dsl_list(m):
        words = m.group(2).split()
        if not words:
            for line in code[m.end():].split("\n")[1:]:
                if not line.strip() or _starts_command(line.strip()):
                    break
                words += line.split()
        return words
    for cmd in DSL_ARGS:
        level[cmd] = [n for m in re.finditer(rf"^([ \t]*){cmd}\b([^\n]*(?:\n\1[ \t]+[^\n]*\S[^\n]*)*)", code, re.M)
                      for n in dsl_list(m)]
    # [@[attr]] Statement [name] binders : goal := by proof
    m = re.search(r"^(?:@\[[^\]]*\]\s*)?Statement\b", code, re.M)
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
    # (preamble := tactics): the game runs them before the player's proof
    level["preamble"] = None
    pm = re.search(r"\(\s*preamble\s*:=", head[:split] if split is not None else "")
    if pm:
        depth, k = 0, pm.start()
        while k < len(head):
            depth += head[k] in "([{⟨"
            depth -= head[k] in ")]}⟩"
            k += 1
            if depth == 0:
                break
        level["preamble"] = " ".join(head[pm.end():k - 1].split())
        head = head[:pm.start()] + head[k:]
        split -= k - pm.start()
    # (@[simp] Statement …: later levels' simp uses it)
    level["attrs"] = (re.match(r"@\[[^\]]*\]", code[m.start():]) or [""])[0] + " " if code[m.start()] == "@" else ""
    level["binders"] = head[:split].strip()
    # (a `let` on its own line ends there: on one line it needs its ";")
    goal = re.sub(r"^([ \t]*)(let .*?)(?<!;)\n(?=\1\S)", r"\1\2;\n", head[split + 1:], flags=re.M)
    level["statement"] = re.sub(r"\s+", " ", goal).strip()
    # A statement's leading `let f := …;` are on the board from the start
    # (the proofs say `simp [f]`), as the game shows them.
    lets, rest = [], level["statement"]
    while (lm := re.match(r"let\s+([^\s:(]+)", rest)):
        depth, k = 0, lm.end()
        while k < len(rest) and not (depth == 0 and rest[k] == ";"):
            depth += rest[k] in "([{⟨"
            depth -= rest[k] in ")]}⟩"
            k += 1
        lets.append(lm.group(1))
        rest = rest[k + 1:].lstrip()
    if lets:
        level["preamble"] = "; ".join([f"intro {' '.join(lets)}"] + ([level["preamble"]] if level["preamble"] else []))
    level["doc"] = _german_quotes(tr(doc_before(src, m.start())))
    # The level's Lean scope: the namespaces it's in and what it opens, so
    # its statement (and later levels' uses of it) mean the same here.
    level["namespaces"] = [n for kind, n in re.findall(r"^(namespace|end)\s+(\S+)", code[:m.start()], re.M)
                           if kind == "namespace"]
    for n in re.findall(r"^end\s+(\S+)", code[:m.start()], re.M):
        if n in level["namespaces"]:
            level["namespaces"].remove(n)
    level["opens"] = [text for word, text in split_commands(src[:m.start()], code[:m.start()])
                      if word in ("open", "variable")]
    # …in the order written: `open Nat` then `namespace Set` isn't
    # `namespace Set` then `open Nat` (which opens Set.Nat)
    context = []
    for word, text in split_commands(src[:m.start()], code[:m.start()]):
        if word in ("open", "variable", "namespace"):
            context.append(text)
        elif word == "end" and len(text.split()) > 1:
            name = text.split()[1]
            k = max((i for i, c in enumerate(context) if c.split()[:2] == ["namespace", name]), default=None)
            if k is not None:
                del context[k:]
    # (and once more inside the namespace, where `open Nat` also finds the
    # namespace's own Nat: reintroductiontoproofs' theorems live there)
    last_ns = max((i for i, c in enumerate(context) if c.split()[0] == "namespace"), default=-1)
    level["context"] = context + [c for c in context[:last_ns] if c.split()[0] == "open"]
    level["lean"] = lean_commands(src[:m.start()], code[:m.start()])
    # …and as commands with their scope (`open Finset`, namespaces): the
    # REPL keeps scope from one command to the next, and a command that
    # doesn't fit is skipped alone.
    cmds = [_no_hints(text) for word, text in split_commands(src[:m.start()], code[:m.start()])
            if word not in GAME_COMMANDS and word not in DSL_ARGS]
    level["lean_commands"] = ["section"] + cmds + close_scopes(cmds) + ["end"] if any(w not in SCOPE for w, _ in
                                                              split_commands(src[:m.start()], code[:m.start()])
                                                              if w not in GAME_COMMANDS and w not in DSL_ARGS) else []
    # The proof: the indented lines after `:= by` (comments and strings
    # blanked, so a hint's text can't end it early). What follows at the top
    # level is real Lean for later levels (`attribute [simp] zero_add`) or
    # GameServer commands.
    start_proof = by + len(":= by")
    # (it ends at the next command — not just any line at column 0: some
    # games write their proofs there)
    stop, pos = len(src), start_proof
    for line in code[start_proof:].split("\n")[1:]:
        pos = code.index("\n", pos) + 1
        # (or at a GameServer command indented to look like part of it,
        # as Robo writes `Conclusion` and `DisabledTactic`)
        word = (re.match(r"\s*([\w']+)", line) or [None, None])[1]
        if word in IN_PROOF:  # (a Hint, even flush left, is still the proof)
            continue
        if _starts_command(line) or (line[:1].isspace() and (word in GAME_COMMANDS or word in DSL_ARGS)):
            stop = pos
            break
    # (not the comments after it, e.g. the doc of a command that follows)
    last = max((k for k in range(start_proof, stop) if not code[k].isspace()), default=start_proof - 1)
    proof_end = code.find("\n", last)
    proof_end = stop if proof_end < 0 or proof_end > stop else proof_end
    level["proof"] = strip_game_tactics(src[start_proof:proof_end])
    level["hints"] = proof_hints(src[start_proof:proof_end], code[start_proof:proof_end])
    level["after"] = lean_commands(src[stop:], code[stop:])
    return level


# ---------- the game ----------

def is_level(path):
    if not os.path.exists(path):
        return False
    src = open(path, encoding="utf-8").read()
    return bool(re.search(r"^Level\s+\d", src, re.M) and re.search(r"^(?:@\[[^\]]*\]\s*)?Statement\b", src, re.M))


def load_game(game_id):
    game_dir = os.path.join(GAMES_DIR, game_id)
    _translations.clear()
    try:
        import json
        with open(os.path.join(game_dir, ".i18n", "en", "Game.json"), encoding="utf-8") as f:
            _translations.update(json.load(f))
    except (OSError, ValueError):
        pass
    main = open(os.path.join(game_dir, "Game.lean"), encoding="utf-8").read()
    # World files: the modules Game.lean imports that say `World "…"`.
    world_modules = [m for m in imports(main) if os.path.exists(module_path(game_dir, m))
                     and re.search(r'^World\s+"', open(module_path(game_dir, m), encoding="utf-8").read(), re.M)]
    deps = re.findall(r"^Dependency\s+(.+)$", strip_comments_and_strings(main), re.M)
    # A → B → C is A → B and B → C.
    edges = [(a, b) for d in deps for chain in [[x.strip() for x in d.split("→")]] for a, b in zip(chain, chain[1:])]

    worlds = {}
    for mod in world_modules:
        wsrc = open(module_path(game_dir, mod), encoding="utf-8").read()
        wid = re.search(r'^World\s+"([^"]+)"', wsrc, re.M).group(1)
        # Its levels: the level files it imports, directly or through each
        # other (some games chain them), that say they're in this world.
        found, todo, seen_mods = [], list(imports(wsrc)), set()
        while todo:
            lm = todo.pop()
            path = module_path(game_dir, lm)
            if lm in seen_mods or not lm.startswith("Game.") or not os.path.exists(path):
                continue
            seen_mods.add(lm)
            if is_level(path):
                lsrc = open(path, encoding="utf-8").read()
                if re.search(rf'^World\s+"{re.escape(wid)}"', lsrc, re.M):
                    found.append(path)
                    todo += imports(lsrc)
        levels = [parse_level(p) for p in found]
        levels.sort(key=lambda l: l["number"])
        if not levels:
            continue
        worlds[wid] = {"id": wid, "title": command_string(wsrc, "Title") or wid,
                       "introduction": command_string(wsrc, "Introduction") or "", "levels": levels,
                       # (its picture: Image "images/QueenOfLogic.png")
                       "image": (re.search(r'^Image\s+"([^"]+)"', wsrc, re.M) or [None, None])[1]}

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
    support, seen, outside = [], set(), set()

    files = {}  # module -> (its Game.* imports, its commands)

    def visit(mod, from_setup=False):
        if not mod.startswith("Game."):
            outside.add(mod)  # Mathlib, or another library the game needs
            return
        path = module_path(game_dir, mod)
        if not os.path.exists(path):
            return
        if mod in world_modules:  # (a setup file may import a whole world)
            if from_setup and mod not in seen:
                seen.add(mod)
                for dep in imports(open(path, encoding="utf-8").read()):
                    visit(dep, from_setup=True)
            return
        if path in level_files or is_level(path):
            # A level's own Lean normally comes in level by level (library).
            # But when the game's setup imports a level (Linear Algebra
            # defines VectorSpace in its first level), the setup needs it
            # first: so it goes in here too (later repeats are skipped).
            if from_setup and mod not in seen:
                seen.add(mod)
                for dep in imports(open(path, encoding="utf-8").read()):
                    visit(dep, from_setup=True)
                lvl = parse_level(path)
                cmds = list(lvl["lean_commands"])
                if lvl["theorem"]:
                    cmds.append(scoped(lvl, f"{lvl.get('attrs', '')}theorem {lvl['theorem']} {lvl['binders']} : {lvl['statement']} := by\n  sorry\n"))
                if lvl.get("after"):
                    cmds.append(scoped(lvl, lvl["after"] + "\n"))
                files[mod] = ([d for d in imports(open(path, encoding="utf-8").read()) if d.startswith("Game.")], cmds)
            return
        if mod in seen:
            return
        seen.add(mod)
        deps = imports(open(path, encoding="utf-8").read())
        for dep in deps:
            visit(dep, from_setup=True)
        raw = open(path, encoding="utf-8").read()
        src = read_lean(path)
        # (Their GameServer commands — docs, NewTactic… — dropped.)
        cmds = [c for word, text in split_commands(src) if word not in GAME_COMMANDS and word not in DSL_ARGS
                for c in _own_fintype(text)]
        # `import all M` (module system) reaches M's private names; outside
        # modules that's `open private … from M`. Which names isn't written
        # down, so offer each name the file uses: Lean takes the private
        # ones, and the rest are skipped like any command that doesn't fit.
        for m_all in re.findall(r"^import\s+all\s+(\S+)", raw, re.M):
            used = sorted(set(re.findall(r"(?<![\w.`])([a-z][A-Za-z0-9]+[A-Z][A-Za-z0-9]*)\b", strip_comments_and_strings(src))))
            cmds = [f"{PRIVATE_MARK}\nopen private {n} from {m_all}" for n in used] + cmds
        # Each file is its own scope: what it leaves open closes at its end.
        cmds = cmds + close_scopes(cmds)
        # (and its `open`s and `variable`s end with it, as at the end of a
        # file: Robo's `open Lean` would otherwise make `trace` ambiguous)
        cmds = ["section"] + cmds + ["end"]
        files[mod] = ([d for d in deps if d.startswith("Game.")], cmds)

    for w in worlds.values():
        for l in w["levels"]:
            for mod in imports(open(l["file"], encoding="utf-8").read()):
                visit(mod)
    # (and what Game.lean itself brings in, e.g. a game's doc files that
    # also define its theorems)
    for mod in imports(main):
        visit(mod)

    # Pasted together, a file sees everything before it — not just what it
    # imports. So files that change how tactics behave (the Natural Number
    # Game's weaker rfl, say) go as late as their dependents allow, and
    # files that don't need them come first.
    def changes_tactics(mod):
        return any(re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:syntax|macro|macro_rules|elab|elab_rules)\b|@\[tactic", c)
                   for c in files[mod][1])
    file_order, done = [], set()
    pending = list(files)
    while pending:
        ready = [m for m in pending if all(d in done or d not in files for d in files[m][0])]
        if not ready:  # an import cycle: shouldn't happen
            ready = pending[:1]
        nxt = min(ready, key=lambda m: (changes_tactics(m), pending.index(m)))
        file_order.append(nxt)
        done.add(nxt)
        pending.remove(nxt)
    support = [(m, c) for m in file_order for c in files[m][1]]

    # Attributes the game registers itself (register_simp_attr …) only exist
    # in files that *import* the one registering them; pasted together, they
    # don't. Their uses are taken out (the definitions still work; only the
    # game's custom automation that collects them is lost).
    attrs = set()
    for _, c in support:
        attrs |= set(re.findall(r"register_(?:simp|label)_attr\s+(\S+)", c))
        attrs |= set(re.findall(r"register\w*Attr\b[^\n]*?`(\S+)", c))
    if attrs:
        alt = "|".join(re.escape(a) for a in sorted(attrs, key=len, reverse=True))
        # A simp set made that way (Robo's `game_simp`: the only lemmas its
        # `simp` may use) is written out by name wherever it's used.
        members = {a: [] for a in attrs}
        scopes, module = [], None  # (namespaces, to name what's tagged @[…])
        for mod, c in support:
            if mod != module:
                scopes, module = [], mod
            word = (c.split() or [""])[0]
            if word in ("namespace", "section", "noncomputable") and c.split()[:2] != ["noncomputable", "def"]:
                if word == "namespace":
                    scopes.append(c.split()[1])
                elif word == "section" or c.split()[1:2] == ["section"]:
                    scopes.append("")
            elif word == "end" and scopes:
                scopes.pop()
            m = re.match(r"\s*attribute\s*\[([^\]]*)\]\s*(.*)", c, re.S)
            tagged = re.match(r"\s*@\[([^\]]*)\]\s*(?:(?:noncomputable|private|protected|nonrec)\s+)*"
                              r"(?:theorem|lemma|axiom|def|abbrev|instance)\s+([^\s(:{\[]+)", c)
            for a in (x.strip() for x in ((m or tagged).group(1).split(",") if (m or tagged) else [])):
                if a not in members:
                    continue
                if m:
                    names = strip_comments_and_strings(m.group(2)).split()
                else:
                    name = tagged.group(2)
                    names = [name[len("_root_."):] if name.startswith("_root_.")
                             else ".".join([x for x in scopes if x] + [name])]
                members[a] += [n for n in names if n not in members[a]]
        def expand(c):
            new = c
            for a, names in members.items():
                if names:
                    new = re.sub(rf"(?<![\w.]){re.escape(a)}(?![\w.])(?=[^\[\]]*\])", ", ".join(names), new)
            # (a macro naming hundreds of lemmas takes a while to compile)
            return c if new == c else "set_option maxHeartbeats 0 in\n" + new
        cleaned = []
        for m, c in support:
            if re.match(rf"\s*attribute\s*\[\s*(?:{alt})\s*\]", c) or re.search(r"register_(?:simp|label)_attr|register\w*Attr", c):
                continue
            c = re.sub(rf"@\[\s*(?:{alt})\s*\]\s*", "", c)
            c = re.sub(rf"(@\[[^\]]*?)(?:,\s*(?:{alt})\b|\b(?:{alt})\s*,\s*)", r"\1", c)
            cleaned.append((m, expand(c)))
        support = cleaned

    # Which of those files each level sees. Pasted together they can clash:
    # the Knights and Knaves game has three files that each define their own
    # A, B, Knight… (and its levels open one or another). There, a level
    # gets just what its own file imports, and on — as lean4game builds it.
    # Elsewhere the whole, as before (and as their known routes were made).
    def reach(mods, seen):
        for mod in mods:
            if mod in seen or not mod.startswith("Game."):
                continue
            seen.add(mod)
            path = module_path(game_dir, mod)
            if os.path.exists(path):
                reach(imports(open(path, encoding="utf-8").read()), seen)
        return seen
    # (and what Game.lean brings in itself, worlds aside)
    common = reach([m for m in imports(main) if m not in world_modules], set())
    # The options the game's lakefile sets that change what a proof means:
    # most turn tactic hygiene off, so `cases h` leaves an `h_1` you can name.
    options = []
    for lf in ("lakefile.lean", "lakefile.toml"):
        if os.path.exists(os.path.join(game_dir, lf)):
            text = strip_comments_and_strings(open(os.path.join(game_dir, lf), encoding="utf-8").read()) \
                if lf.endswith(".lean") else open(os.path.join(game_dir, lf), encoding="utf-8").read()
            if re.search(r"tactic\.hygienic\s*,\s*false|tactic\.hygienic\s*=\s*false", text):
                options.append("tactic.hygienic false")
    for w in worlds.values():
        for l in w["levels"]:
            l["options"] = options
            mine = reach(imports(open(l["file"], encoding="utf-8").read()), set(common))
            l["support"] = (sorted(m for m in files if m in mine)
                            if game_id in SEPARATE_SUPPORT and not all(m in mine for m, _ in support) else None)
    outside.discard("all")
    outside |= {m for w in worlds.values() for l in w["levels"]
                for m in imports(open(l["file"], encoding="utf-8").read()) if not m.startswith("Game.")}
    outside = sorted(m for m in outside if not m.startswith("GameServer") and m != "GameApi")

    # Notations the game defines, by the name they stand for: the pieces of
    # text that give each away in a goal (ModEq → "≡", "(mod").
    prelude = "\n".join(c for _, c in support)
    notations = {}
    for m in re.finditer(r"^notation[^\n]*?=>\s*([A-Za-z_][\w.']*)", prelude, re.M):
        pieces = [p.strip() for p in re.findall(r'"([^"]*)"', m.group(0)) if p.strip()]
        notations.setdefault(m.group(1), []).extend(pieces)

    cover = re.search(r'^CoverImage\s+"([^"]+)"', main, re.M)
    return {
        "id": game_id,
        "title": command_string(main, "Title") or game_id,
        "introduction": command_string(main, "Introduction") or "",
        "info": command_string(main, "Info") or "",
        "caption": command_string(main, "CaptionShort") or "",
        "caption_long": command_string(main, "CaptionLong") or "",
        "prerequisites": command_string(main, "Prerequisites") or "",
        "cover": cover.group(1) if cover else None,
        "worlds": [worlds[w] for w in order],
        "dependencies": edges,
        "prelude": prelude,
        "prelude_commands": [c for _, c in support],
        "support": support,
        "imports": outside or ["Mathlib"],
        "notations": notations,
        "docs": read_docs(game_dir),
    }


# Games whose support files can't all be pasted together (see load_game).
SEPARATE_SUPPORT = {"knightsandknaves-lean4game"}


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
            out.append(scoped(l, f"{l.get('attrs', '')}theorem {l['theorem']} {l['binders']} : {l['statement']} := by\n  sorry\n"))
    return "\n".join(out)


def scoped(level, cmd):
    """A command as if written where the level's statement is: inside its
    namespaces, with what it opens."""
    context = context_commands(level)
    if not context:
        return cmd
    ns = [c.split()[1] for c in context if c.split()[0] == "namespace"]
    return ("section\n" + "".join(f"{c}\n" for c in context) + cmd
            + "".join(f"end {n}\n" for n in reversed(ns)) + "end\n")


# How ∃ is shown in every game: with its variables' types (∃ a : A, …),
# not Lean's ∃ a, …. Goes in after the imports, before the game's own Lean.
QUANTIFIERS = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean", "GameQuantifiers.lean"),
                   encoding="utf-8").read()


def game_imports(game):
    """The game's imports, and Lean's own library (QUANTIFIERS needs it)."""
    return game["imports"] + ([] if "Lean" in game["imports"] else ["Lean"])


def level_header(game, level):
    """The level's setup as one text (what the known routes are keyed on)."""
    prelude = game["prelude"] if level.get("support") is None else "\n".join(prelude_commands(game, level))
    return ("\n".join(f"import {m}" for m in game_imports(game)) + f"\n{QUANTIFIERS}\n{prelude}\n\n{library(game, level)}\n"
            + "\n".join(context_commands(level)))


def level_setup(game, level):
    """The level's setup for the REPL: the game's imports, then its own Lean
    and the earlier levels' theorems, command by command (see mathrepl)."""
    # (Lean's own # commands — #min_imports, #check, #eval — left in a game's
    # files only print things. They're dropped: their output stays with every
    # later command, and #min_imports made each check take 0.27 s, not 3 ms.)
    # (inside a command too: `section | open Finset | #min_imports | end`)
    # (not `#guard_msgs in …`: that one carries a real command)
    hush = lambda c: re.sub(r"(?m)^[ \t]*#[a-z_]+\b(?!.*\bin\b).*\n?", "", c)
    keep = lambda cmds: [h for h in map(hush, cmds) if h.strip()]
    # (one stage per earlier level, so a level's setup is the one before it
    # plus that level's theorem — not the whole library elaborated again)
    return {"imports": game_imports(game),
            # (the lakefile's options hold in every file of the game)
            "stages": [[QUANTIFIERS], keep([f"set_option {o}" for o in level.get("options", [])] + prelude_commands(game, level)),
                       *[keep(c) for c in library_stages(game, level)], context_commands(level)]}


def prelude_commands(game, level):
    """The game's own Lean that this level sees (see load_game)."""
    if level.get("support") is None:
        return game["prelude_commands"]
    return [c for m, c in game["support"] if m in level["support"]]


def context_commands(level):
    """Where the level's statement stands: inside its namespaces, with what
    it opens. (The REPL keeps these from one command to the next; one that
    doesn't fit here is skipped, not fatal.)"""
    if "context" in level:
        return list(level["context"])
    return [f"namespace {n}" for n in level.get("namespaces", [])] + list(level.get("opens", []))


def library_stages(game, level):
    """What the game's earlier levels add, up to this one: a list per level
    (its own Lean, then its theorem)."""
    out = []
    for l in flat_levels(game):
        here = list(l.get("lean_commands", []))
        if l is level:
            out.append(here)
            break
        if l["theorem"]:
            here.append(scoped(l, f"{l.get('attrs', '')}theorem {l['theorem']} {l['binders']} : {l['statement']} := by\n  sorry\n"))
            # (if what it states is data, not a proposition, `theorem` won't
            # do — then this one goes in instead; otherwise it's skipped)
            here.append(scoped(l, f"{l.get('attrs', '')}def {l['theorem']} {l['binders']} : {l['statement']} := by\n  sorry\n"))
        if l.get("after"):
            here.append(scoped(l, l["after"] + "\n"))
        out.append(here)
    return out


def reference_body(level):
    """The level's own reference proof, as the game wrote it, as an example."""
    lines = level["proof"].split("\n")
    if level.get("preamble"):  # (run first, at the proof's indentation)
        code = [x for x in strip_comments_and_strings(level["proof"]).split("\n") if x.strip()]
        lines.insert(0, " " * min((len(x) - len(x.lstrip()) for x in code), default=0) + level["preamble"])
    proof = "\n".join("  " + x for x in lines)
    opts = "".join(f"set_option {o} in " for o in level.get("options", []))
    return f"{opts}example {level['binders']} : {level['statement']} := by\n{proof}\n"


def level_body(level, tactics):
    """The level's theorem, proved by these tactics (after level_setup)."""
    pre = [level["preamble"]] if level.get("preamble") else []
    body = "\n".join(f"  {t}" for t in pre + list(tactics)) or "  skip"
    # (the game's own options, e.g. names from `cases` you can use: on the
    # same line, so the proof's lines are numbered as before)
    opts = "".join(f"set_option {o} in " for o in level.get("options", []))
    # (`example`, not `theorem`: some levels construct data, not a proof)
    return f"{opts}example {level['binders']} : {level['statement']} := by\n{body}\n"
