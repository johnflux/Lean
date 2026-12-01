"""A long-running Lean process with Mathlib loaded, for the worlds that need it.

Loading Mathlib takes several seconds, far too slow to pay on every move. So
we run the Lean REPL (github.com/leanprover-community/repl): Mathlib is
imported once, each level's setup (definitions and earlier theorems) is
elaborated once and remembered, and every move is then a quick command run on
top of that.

It holds a lot of memory, so it shuts itself down after IDLE_SECONDS without
use, and starts again on the next request (that first move is slow).
"""
import atexit
import json
import os
import re
import signal
import subprocess
import threading
import time

ROOT = os.path.dirname(os.path.abspath(__file__))
PROJECT = os.path.join(ROOT, "mathlib")
IDLE_SECONDS = int(os.environ.get("MATHLIB_IDLE_SECONDS", 300))
# Every command leaves an environment in the REPL's memory; start afresh now
# and then so it doesn't grow without bound.
MAX_COMMANDS = 2000


class SetupError(Exception):
    """The level's own definitions don't compile — a bug in the level."""


def _lean_lib_dirs():
    dirs = [os.path.join(PROJECT, ".lake", "packages", p, ".lake", "build", "lib", "lean")
            for p in (os.listdir(os.path.join(PROJECT, ".lake", "packages"))
                      if os.path.isdir(os.path.join(PROJECT, ".lake", "packages")) else [])]
    try:
        prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, timeout=30).stdout.strip()
        dirs.append(os.path.join(prefix, "lib", "lean"))
    except (OSError, subprocess.SubprocessError):
        pass
    return dirs


_LIB_DIRS = None


def module_exists(module):
    """Is there a built module of this name for our Lean (e.g. a game
    written for an older Mathlib may import one since renamed)?"""
    global _LIB_DIRS
    if _LIB_DIRS is None:
        _LIB_DIRS = _lean_lib_dirs()
    rel = os.path.join(*module.split(".")) + ".olean"
    return any(os.path.isfile(os.path.join(d, rel)) for d in _LIB_DIRS)


def _sorry_proof(cmd):
    """`theorem name args : stmt := proof` → the same with `sorry` as proof
    (None if cmd isn't a theorem/lemma)."""
    m = re.match(r"(\s*(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\b)", cmd, re.S)
    if not m:
        return None
    depth = 0
    for i in range(m.end(), len(cmd) - 1):
        c = cmd[i]
        depth += (c in "([{⟨") - (c in ")]}⟩")
        if depth == 0 and cmd.startswith(":=", i):
            return cmd[:i] + ":= sorry"
    return None


class Repl:
    def __init__(self):
        self.lock = threading.Lock()
        self.proc = None
        self.base_env = None
        self.level_envs = {}  # header source -> env id
        self.import_envs = {}  # import list -> env id
        self.skipped = {}  # setup key -> [(command, error)] left out of it
        self.commands = 0
        self.last_used = time.monotonic()
        threading.Thread(target=self._reaper, daemon=True).start()

    # ---------- lifecycle ----------

    def _start(self):
        # Run through lake so Mathlib's built files are on Lean's search path.
        # Its own process group: lake starts the REPL as a child, and stopping
        # must take both down, or the REPL (and its memory) is left behind.
        self.proc = subprocess.Popen(
            ["lake", "exe", "repl"], cwd=PROJECT, text=True, start_new_session=True,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        self.level_envs = {}
        self.import_envs = {}
        self.commands = 0
        self.base_env = self._send({"cmd": "import Mathlib"})["env"]
        self.import_envs[("Mathlib",)] = self.base_env

    def _stop(self):
        if self.proc:
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):  # already gone
                pass
            self.proc.wait()
        self.proc = None
        self.base_env = None
        self.level_envs = {}
        self.import_envs = {}

    def _reaper(self):
        while True:
            time.sleep(15)
            with self.lock:
                if self.proc and time.monotonic() - self.last_used > IDLE_SECONDS:
                    self._stop()

    @property
    def running(self):
        return self.proc is not None and self.proc.poll() is None

    # ---------- talking to the REPL ----------

    def _send(self, req):
        """One command; the REPL answers with a JSON object and a blank line."""
        self.proc.stdin.write(json.dumps(req) + "\n\n")
        self.proc.stdin.flush()
        lines = []
        while True:
            line = self.proc.stdout.readline()
            if not line:
                raise RuntimeError("Lean REPL exited")
            if not line.strip():
                if lines:
                    break
                continue
            lines.append(line)
        self.commands += 1
        return json.loads("".join(lines))

    def _imports_env(self, imports):
        key = tuple(imports)
        if key not in self.import_envs:
            have = [m for m in imports if module_exists(m)] or ["Mathlib"]
            r = self._send({"cmd": "\n".join(f"import {m}" for m in have)})
            if "env" not in r:
                raise SetupError(str(r.get("message") or r.get("messages")))
            self.import_envs[key] = r["env"]
        return self.import_envs[key]

    def _setup_env(self, setup):
        """An imported game's setup, built a command at a time on top of its
        imports. A command that doesn't compile here (written for another
        Lean/Mathlib, say) is left out and noted, and the rest carry on.
        Each stage is remembered, so levels share the game's own part."""
        env = self._imports_env(setup["imports"])
        key = (tuple(setup["imports"]),)
        for stage in setup["stages"]:
            key = key + (tuple(stage),)
            if key not in self.level_envs:
                skipped = []
                done = []  # (command, env before it) of those that went in
                for cmd in stage:
                    r = self._send({"cmd": cmd, "env": env})
                    errs = [m for m in r.get("messages", []) if m.get("severity") == "error"]
                    if errs or "env" not in r:
                        # A theorem whose proof doesn't go through here (another
                        # Lean, another Mathlib): its statement still stands —
                        # the game proved it — so keep it, proof left out.
                        stated = _sorry_proof(cmd)
                        if stated:
                            r2 = self._send({"cmd": stated, "env": env})
                            if "env" in r2 and not any(m.get("severity") == "error" for m in r2.get("messages", [])):
                                done.append((stated, env))
                                env = r2["env"]
                                continue
                        skipped.append((cmd, errs[0]["data"] if errs else str(r)))
                        env = self._unshadow(cmd, done, env, skipped)
                    else:
                        done.append((cmd, env))
                        env = r["env"]
                self.level_envs[key] = env
                self.skipped[key] = skipped
            env = self.level_envs[key]
        return env

    def _unshadow(self, failed, done, env, skipped):
        """A game that redefines a tactic declares its syntax, then how it
        runs. If the second part doesn't compile here, the first would leave
        a tactic that can't run, hiding the real one of the same name: so the
        declaration is taken back out too (replaying what came after it)."""
        names = re.findall(r"(?:kind\s*:=\s*|@\[tactic\s+)([\w.]+)", failed)
        names += re.findall(r"\(tactic\|\s*([a-z_]+)", failed)
        for k, (cmd, before) in enumerate(done):
            m = re.search(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?syntax\s*\(name\s*:=\s*([\w.]+)\)\s*\"([^\"]+)\"", cmd)
            if m and (m.group(1) in names or m.group(1).split(".")[-1] in [n.split(".")[-1] for n in names]
                      or m.group(2).strip() in names):
                env = before
                rest = done[k + 1:]
                del done[k:]
                skipped.append((cmd, "its implementation didn't compile here"))
                for c, _ in rest:
                    r = self._send({"cmd": c, "env": env})
                    if "env" in r and not any(x.get("severity") == "error" for x in r.get("messages", [])):
                        done.append((c, env))
                        env = r["env"]
                return env
        return env

    def run_setup(self, setup, body):
        """Like run, for an imported game's level: `setup` is
        {"imports": [...], "stages": [[command, ...], ...]}."""
        with self.lock:
            self.last_used = time.monotonic()
            for attempt in range(2):
                try:
                    if not self.running or self.commands > MAX_COMMANDS:
                        self._stop()
                        self._start()
                    env = self._setup_env(setup)
                    r = self._send({"cmd": body, "env": env})
                    return r.get("messages", [])
                except (RuntimeError, BrokenPipeError, json.JSONDecodeError):
                    self._stop()
                    if attempt:
                        raise
            return []

    def run(self, header, body):
        """Run `body` after `header` (definitions, earlier theorems). Returns
        the REPL's messages: [{severity, data, pos, ...}]."""
        with self.lock:
            self.last_used = time.monotonic()
            for attempt in range(2):
                try:
                    if not self.running or self.commands > MAX_COMMANDS:
                        self._stop()
                        self._start()
                    if header not in self.level_envs:
                        r = self._send({"cmd": header, "env": self.base_env})
                        errs = [m for m in r.get("messages", []) if m.get("severity") == "error"]
                        if errs:
                            raise SetupError(errs[0]["data"])
                        self.level_envs[header] = r["env"]
                    r = self._send({"cmd": body, "env": self.level_envs[header]})
                    return r.get("messages", [])
                except (RuntimeError, BrokenPipeError, json.JSONDecodeError):
                    self._stop()
                    if attempt:
                        raise
            return []


REPL = Repl()
# Don't leave Lean running when the game server stops.
atexit.register(lambda: REPL.proc and REPL._stop())
