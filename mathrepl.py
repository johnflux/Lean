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
import sys
import threading
import time

ROOT = os.path.dirname(os.path.abspath(__file__))
PROJECT = os.path.join(ROOT, "mathlib")
IDLE_SECONDS = int(os.environ.get("MATHLIB_IDLE_SECONDS", 300))
# Every command leaves an environment in the REPL's memory; start afresh now
# and then so it doesn't grow without bound.
MAX_COMMANDS = 2000
# A move that runs away — some tactics can make Lean grow without bound, and
# maxHeartbeats doesn't cover everything (kernel checking) — is stopped: past
# this long, or this much of the machine's memory, Lean is stopped and the
# move counts as failing; the next command starts Lean afresh. (Memory is the
# process's physical footprint, compressed and swapped pages included: a
# runaway's resident size stays small while it takes the whole machine.)
CMD_SECONDS = int(os.environ.get("MATHLIB_CMD_SECONDS", 120))
CMD_MEMORY_MB = int(os.environ.get("MATHLIB_CMD_MEMORY_MB", 12000))


# Lean runs boxed in (lean/sandbox.sb, by macOS's sandbox-exec): it can read
# the game, its toolchain and the system, write only temporary files, start
# no other program and reach no network — so Lean code that runs things
# (a tactic the server's filter missed, say) can't touch the rest of the
# machine. Without sandbox-exec (not a Mac) it runs as it is, saying so once.
# LEAN_SANDBOX=0 turns it off.
SANDBOX_PROFILE = os.path.join(ROOT, "lean", "sandbox.sb")
_SANDBOX = None


def sandboxed(cmd):
    """cmd, to run inside the sandbox when there is one."""
    global _SANDBOX
    if _SANDBOX is None:
        import shutil
        import tempfile
        exe = shutil.which("sandbox-exec")
        if os.environ.get("LEAN_SANDBOX") == "0":
            _SANDBOX = []
        elif not exe:
            print("Note: no sandbox-exec here, so Lean runs unboxed", file=sys.stderr)
            _SANDBOX = []
        else:
            elan = os.path.realpath(os.environ.get("ELAN_HOME", os.path.expanduser("~/.elan")))
            _SANDBOX = [exe, "-f", SANDBOX_PROFILE, "-D", f"ROOT={os.path.realpath(ROOT)}",
                        "-D", f"ELAN={elan}", "-D", f"TMP={os.path.realpath(tempfile.gettempdir())}"]
    return _SANDBOX + list(cmd)


def _repl_command():
    """The REPL, run directly with the environment lake would give it
    (lake itself runs git, which the sandbox doesn't allow)."""
    out = subprocess.run(["lake", "env", "printenv"], cwd=PROJECT, capture_output=True, text=True, timeout=60).stdout
    env = dict(os.environ)
    for line in out.splitlines():
        k, eq, v = line.partition("=")
        if eq and (k.startswith(("LEAN", "LAKE", "ELAN")) or k == "PATH"):
            env[k] = v
    return [os.path.join(PROJECT, ".lake", "packages", "repl", ".lake", "build", "bin", "repl")], env


class GaveUp(RuntimeError):
    """Lean was stopped on a move: too long, or too much memory."""


def errors(msgs):
    """Lean's error messages among these."""
    return [m for m in msgs if m.get("severity") == "error"]


def footprint_mb(pid):
    """A process's physical memory in MB, swapped and compressed pages too."""
    try:
        if os.path.exists(f"/proc/{pid}/status"):  # Linux
            kb = 0
            for line in open(f"/proc/{pid}/status"):
                if line.startswith(("VmRSS:", "VmSwap:")):
                    kb += int(line.split()[1])
            return kb // 1024
        out = subprocess.run(["footprint", "-p", str(pid)], capture_output=True, text=True, timeout=10).stdout
        m = re.search(r"phys_footprint:\s+([\d.]+)\s*(KB|MB|GB)", out)
        if not m:
            return 0
        return int(float(m.group(1)) * {"KB": 1 / 1024, "MB": 1, "GB": 1024}[m.group(2)])
    except (OSError, ValueError, subprocess.SubprocessError):
        return 0


def children(pid):
    try:
        out = subprocess.run(["pgrep", "-P", str(pid)], capture_output=True, text=True, timeout=10).stdout
        return [int(x) for x in out.split()]
    except (OSError, ValueError, subprocess.SubprocessError):
        return []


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
        self.move_since = None  # (when a move's command started: the watchdog's)
        self.gave_up = None
        threading.Thread(target=self._reaper, daemon=True).start()
        threading.Thread(target=self._watchdog, daemon=True).start()

    # ---------- lifecycle ----------

    def _start(self):
        # With lake's environment, so Mathlib's built files are on Lean's search path.
        # Its own process group: lake starts the REPL as a child, and stopping
        # must take both down, or the REPL (and its memory) is left behind.
        # (its environment from lake, as lake exe repl would; inside the sandbox)
        cmd, env = _repl_command()
        self.proc = subprocess.Popen(
            sandboxed(cmd), cwd=PROJECT, env=env, text=True, start_new_session=True,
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

    def _watchdog(self):
        while True:
            time.sleep(2)
            since, proc = self.move_since, self.proc
            if since is None or proc is None:
                continue
            took = time.monotonic() - since
            mb = sum(footprint_mb(p) for p in [proc.pid, *children(proc.pid)])
            why = (f"over {CMD_SECONDS}s" if took > CMD_SECONDS
                   else f"over {CMD_MEMORY_MB // 1000} GB of memory" if mb > CMD_MEMORY_MB else None)
            if why and self.move_since == since:
                self.gave_up = why
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass

    def _move(self, req):
        """A move's command: the watchdog may stop it (GaveUp)."""
        self.gave_up = None
        self.move_since = time.monotonic()
        try:
            return self._send(req)
        except (RuntimeError, BrokenPipeError, json.JSONDecodeError):
            if self.gave_up:
                # (said where it can be seen: which move it was, for whoever runs this)
                lines = [x.strip() for x in req["cmd"].strip().splitlines() if x.strip() and x.strip() != "game_goals"]
                tail = (lines[-1] if lines else "")[:160]
                print(f"[mathrepl] gave up ({self.gave_up}) on: {tail}", file=sys.stderr, flush=True)
                raise GaveUp(self.gave_up)
            raise
        finally:
            self.move_since = None

    @staticmethod
    def _gave_up(e):
        """A move Lean was stopped on: it fails, with why."""
        return [{"severity": "error", "data": f"Lean gave up on this move ({e})."}]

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
                    errs = errors(r.get("messages", []))
                    if errs or "env" not in r:
                        # A theorem whose proof doesn't go through here (another
                        # Lean, another Mathlib): its statement still stands —
                        # the game proved it — so keep it, proof left out.
                        stated = _sorry_proof(cmd)
                        if stated:
                            r2 = self._send({"cmd": stated, "env": env})
                            if "env" in r2 and not errors(r2.get("messages", [])):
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
                    if "env" in r and not errors(r.get("messages", [])):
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
                    r = self._move({"cmd": body, "env": env})
                    return r.get("messages", [])
                except GaveUp as e:
                    self._stop()
                    return self._gave_up(e)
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
                        errs = errors(r.get("messages", []))
                        if errs:
                            raise SetupError(errs[0]["data"])
                        self.level_envs[header] = r["env"]
                    r = self._move({"cmd": body, "env": self.level_envs[header]})
                    return r.get("messages", [])
                except GaveUp as e:
                    self._stop()
                    return self._gave_up(e)
                except (RuntimeError, BrokenPipeError, json.JSONDecodeError):
                    self._stop()
                    if attempt:
                        raise
            return []


REPL = Repl()
# Don't leave Lean running when the game server stops.
atexit.register(lambda: REPL.proc and REPL._stop())
