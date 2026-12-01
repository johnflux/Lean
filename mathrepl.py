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


class Repl:
    def __init__(self):
        self.lock = threading.Lock()
        self.proc = None
        self.base_env = None
        self.level_envs = {}  # header source -> env id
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
        self.commands = 0
        self.base_env = self._send({"cmd": "import Mathlib"})["env"]

    def _stop(self):
        if self.proc:
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            self.proc.wait()
        self.proc = None
        self.base_env = None
        self.level_envs = {}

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
