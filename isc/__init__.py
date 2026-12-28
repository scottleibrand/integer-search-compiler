"""Verified integer hot paths. See SDK.md. Plugins are trusted local code."""
from collections import Counter
from functools import update_wrapper
import os
from pathlib import Path
import selectors
import subprocess
import tempfile
import threading
import time

from . import build, matcher


def _encode(kind, x):
    if kind == 'int':
        return str(x) if type(x) is int else None
    if type(x) not in (list, tuple):
        return None
    # Snapshot first. No user-defined iteration, conversion or equality in the guard.
    xs = tuple(x)
    if any(type(i) is not int for i in xs):
        return None
    return ','.join(map(str, xs))


class Suite:
    """Build once, then share one serialized worker across multiple hot functions."""

    def __init__(self, *, extra=(), only=None, lean='lean', timeout=10, strict=False):
        self._pid = os.getpid()
        self._lock = threading.Lock()
        self._child = None
        self._tmp = None
        self.timeout = timeout
        self.error = None
        self.report = {}
        self.templates = {}
        start = time.perf_counter()
        try:
            rules = build.plugins(extra)
            if only is not None:
                selected = set(only)
                rules = [p for p in rules if p.name in selected]
                if not rules or len(rules) != len(selected):
                    raise ValueError('expected known plugin names')
            self.templates = build.templates(rules)
            self.source = build.generate(rules)
            self._tmp = tempfile.TemporaryDirectory()
            folder = Path(self._tmp.name)
            self.report = build.compile_worker(folder, rules, self.source, lean)
            self._child = subprocess.Popen([folder/'worker'], stdin=subprocess.PIPE,
                                           stdout=subprocess.PIPE, bufsize=0)
            os.set_blocking(self._child.stdin.fileno(), False)
            if self._roundtrip(b'999999;0\n') != b'pass':
                raise RuntimeError('worker handshake failed')
        except Exception as exc:
            self.close()
            self.error = str(exc)
            if strict:
                raise
        self.build_seconds = time.perf_counter() - start

    def _roundtrip(self, payload):
        deadline = time.monotonic() + self.timeout
        reader, writer = self._child.stdout, self._child.stdin
        out = bytearray()
        with selectors.DefaultSelector() as events:
            events.register(writer, selectors.EVENT_WRITE)
            pending = memoryview(payload)
            while pending:
                if not events.select(deadline - time.monotonic()):
                    raise TimeoutError('worker write timed out')
                pending = pending[os.write(writer.fileno(), pending):]
            events.unregister(writer)
            events.register(reader, selectors.EVENT_READ)
            while not out.endswith(b'\n'):
                if not events.select(deadline - time.monotonic()):
                    raise TimeoutError('worker response timed out')
                block = os.read(reader.fileno(), 16384)
                if not block or len(out) > 8_000_000:
                    raise OSError('worker unavailable or oversized response')
                out.extend(block)
        return bytes(out[:-1])

    def _ask(self, i, fields):
        if os.getpid() != self._pid:
            return None
        with self._lock:
            if not self._child:
                return None
            try:
                line = ';'.join((str(i), *fields)) + '\n'
                answer = self._roundtrip(line.encode('ascii'))
                return None if answer == b'pass' else int(answer)
            except (OSError, ValueError) as exc:
                self.error = str(exc)
                self._stop()
                return None

    def wrap(self, fn):
        return Guarded(self, fn)

    def _stop(self):
        if self._child:
            self._child.kill()
            self._child.wait()
            self._child.stdin.close()
            self._child.stdout.close()
            self._child = None
        if self._tmp:
            self._tmp.cleanup()
            self._tmp = None

    def close(self):
        if os.getpid() == self._pid:
            with self._lock:
                self._stop()

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()


class Guarded:
    def __init__(self, suite, fn):
        self.suite = suite
        self.original = fn
        self.stats = Counter()
        self._match = matcher.live(fn, suite.templates)
        self.plugin = self._match[0][1] if self._match else None
        update_wrapper(self, fn, updated=())

    def try_fast(self, *args, **kwargs):
        """None means no optimization. Never start a potentially huge enumeration here."""
        if not self._match or self.suite.error:
            return None
        (i, _, kinds), unchanged, params = self._match
        if not unchanged() or len(args) + len(kwargs) != len(params):
            return None
        if kwargs:
            try:
                args += tuple(kwargs[k] for k in params[len(args):])
            except KeyError:
                return None
        try:
            fields = [_encode(kind, x) for kind, x in zip(kinds, args, strict=True)]
        except ValueError:  # Decimal representation exceeds the Python digit limit.
            return None
        if None in fields:
            return None
        return self.suite._ask(i, fields)

    def __call__(self, *args, **kwargs):
        result = self.try_fast(*args, **kwargs)
        if result is None:
            self.stats['fallback'] += 1
            return self.original(*args, **kwargs)
        self.stats['optimized'] += 1
        return result

from .catalog import technique
from .agent import assess, scan
