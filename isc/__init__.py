"""Verified integer hot paths. See SDK.md. Plugins are trusted local code."""
from collections import Counter
from functools import update_wrapper
import inspect
import os
import re
import platform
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

    def __init__(self, *, extra=(), only=None, lean='lean', timeout=10, strict=False, cache=True):
        self._pid = os.getpid()
        self._lock = threading.Lock()
        self._child = None
        self._tmp = None
        self.timeout = timeout
        self.error = None
        self.report = {}
        self.templates = {}
        self._families = {}
        start = time.perf_counter()
        try:
            rules = build.plugins(extra)
            if only is not None:
                selected = set(only)
                rules = [p for p in rules if p.name in selected]
                if not rules or len(rules) != len(selected):
                    raise ValueError('expected known plugin names')
            self.templates = build.templates(rules)
            self._families = {p.name:build.family(p) for p in rules}
            self.source = build.generate(rules)
            self._tmp = tempfile.TemporaryDirectory()
            folder = Path(self._tmp.name)
            self.report = build.compile_worker(folder, rules, self.source, lean, cache)
            self._seq = 0
            self._child = subprocess.Popen([folder/'worker'], stdin=subprocess.PIPE,
                                           stdout=subprocess.PIPE, bufsize=0)
            os.set_blocking(self._child.stdin.fileno(), False)
            if self._roundtrip(b'2|999999;;0\n') != b'2|pass|end':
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

    def _ask(self, queries, *, share=False, report=None):
        if os.getpid() != self._pid or not queries:
            return [None]*len(queries)
        with self._lock:
            if not self._child:
                return [None]*len(queries)
            try:
                self._seq += 1
                packet = '|'.join(queries).encode('ascii')
                mode = 3 if share and len(queries) > 1 and self.report['sharing'] else 2
                tag = f"{mode}:{self._seq}:{self.report['sha256']}:{build.digest(packet)}".encode()
                reply = self._roundtrip(tag+b'|'+packet+b'\n')
                echo, *answers, trailer = reply.split(b'|')
                if echo != tag or trailer != b'end' or len(answers) != len(queries) + (mode == 3):
                    raise ValueError('response for wrong request')
                stats = {}
                if mode == 3:
                    groups = answers.pop(0).split(b';')
                    total = 0
                    for key, fields in zip(self.report['family_order'], groups, strict=True):
                        if not re.fullmatch(rb'[0-9]+,[0-9]+,[0-9]+', fields):
                            raise ValueError('malformed sharing summary')
                        builds, users, units = map(int, fields.split(b','))
                        total += users
                        if (2*builds > users or builds > 256 or units > 2_000_000
                                or (not builds and (users or units)) or total > len(queries)):
                            raise ValueError('invalid sharing totals')
                        if builds:
                            stats[key] = dict(builds=builds, users=users, units=units)
                if not all(re.fullmatch(rb'pass|0|-?[1-9][0-9]*', x) for x in answers):
                    raise ValueError('malformed reply')
                results = [None if x == b'pass' else int(x) for x in answers]
                if report is not None:
                    report.update(stats)
                return results
            except (OSError, ValueError) as exc:
                self.error = str(exc)
                self._stop()
                return [None]*len(queries)

    def wrap(self, fn):
        return Guarded(self, fn)

    def try_many(self, calls, *, share=True, report=None):
        """Batch (wrapped function, positional arguments) pairs in input order.

        The worker discovers reusable intermediates among accepted calls. A
        refused call returns None without evaluating any original function.
        """
        if report is not None:
            if type(report) is not dict:
                raise TypeError('report must be a plain dict')
            report.clear()
        queries = []
        seen = set()
        repeated = False
        for fn, args in calls:
            if not isinstance(fn, Guarded) or fn.suite is not self:
                raise ValueError('expected functions wrapped by this suite')
            encoded = fn._query(tuple(args), {})
            queries.append(encoded)
            if share and encoded is not None and not repeated:
                family = self._families.get(fn.plugin)
                if family is not None:
                    repeated = family in seen
                    seen.add(family)
        valid = [q for q in queries if q is not None]
        replies = iter(self._ask(valid, share=repeated, report=report))
        return [next(replies) if q is not None else None for q in queries]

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

    def _query(self, args, kwargs, candidate=""):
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
        return ';'.join((str(i), candidate, *fields))

    def try_fast(self, *args, **kwargs):
        query = self._query(args, kwargs)
        return None if query is None else self.suite._ask([query])[0]

    def try_many(self, rows, *, share=True, report=None):
        """One positional batch with automatic sharing. None per refusal. Never enumerates."""
        return self.suite.try_many(((self, row) for row in rows), share=share, report=report)

    def check(self, proposal, /, *args, **kwargs):
        """Only return a proposed integer when the independent worker accepts it."""
        if type(proposal) is not int or self.plugin not in self.suite.report.get('checks', {}):
            return None
        try:
            query = self._query(args, kwargs, str(proposal))
        except ValueError:
            return None
        if query is None:
            return None
        value = self.suite._ask([query])[0]
        return value if value == proposal else None

    def receipt(self, *, revision=None, assessment=None):
        if not self._match or not self._match[1]() or not self.suite._child:
            raise ValueError("no current verified binding")
        fn = self.original
        path = Path(inspect.getsourcefile(fn))
        site = matcher.live(fn, self.suite.templates)
        if not site or site[0] != self._match[0]:
            raise ValueError('source changed')
        binding, _, params = site
        index, plugin, kinds = binding
        return dict(schema=2, revision=revision, file=path.name, line=fn.__code__.co_firstlineno,
                    function=fn.__qualname__, file_sha256=build.digest(path.read_bytes()),
                    site_sha256=build.digest(inspect.getsource(fn).encode()),
                    bytecode_sha256=build.digest(repr(matcher.signature(fn.__code__)).encode()),
                    python=platform.python_version(), plugin=plugin, parameters=[list(pair) for pair in zip(params,kinds)],
                    bindings=self._match[1].bindings,
                    statement=f'dispatch{index}', proof=self.suite.report,
                    sdk_sha256={p.name:build.digest(p.read_bytes()) for p in
                                sorted(build.ROOT.glob('*.py'))},
                    assessment=assessment, rollback='use original callable',
                    trusted=['template and model correspondence','Python and worker bridge',
                             'toolchain and host','local plugins and cache'])

    def matches_receipt(self, receipt):
        """Compare a saved binding with the current live site. Timings are not identity."""
        if not isinstance(receipt, dict):
            return False
        try:
            current = self.receipt()
        except (OSError, ValueError, TypeError):
            return False
        keys = set(current)-{'proof','assessment','revision'}
        if any(receipt.get(k) != current[k] for k in keys):
            return False
        prior = receipt.get('proof')
        return isinstance(prior,dict) and all(
            prior.get(k) == v for k,v in current['proof'].items() if k != 'cache_hit')

    def __call__(self, *args, **kwargs):
        result = self.try_fast(*args, **kwargs)
        if result is None:
            self.stats['fallback'] += 1
            return self.original(*args, **kwargs)
        self.stats['optimized'] += 1
        return result

from .catalog import technique
from .agent import assess, scan
from .sites import Site
from .runtime import observe
