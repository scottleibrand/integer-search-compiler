"""Compare guarded implementations on a trace, then run fresh batches."""
from bisect import bisect_right
from collections import Counter
from dataclasses import replace
from functools import lru_cache
from types import FunctionType
from itertools import accumulate
from statistics import median_low
from time import perf_counter_ns as now
import subprocess
import sys

from . import build, multisets, pair_source, sites
from .runtime import requests


def _key(site, args):
    if site.kind == 'inventory':
        bag,k = args
        return tuple(sorted(bag.values())),k
    return args


def _copy(site, answer):
    return answer.copy() if site.kind == 'signed_rank' else answer


def _isolated(site):
    """Replay nC with a private, empty polynomial cache, including recursion.

    Copy the globals mapping before changing two bindings. Never evict entries
    from the importing application's cache or temporarily patch its module.
    """
    src = site.fn
    env = src.__globals__.copy()
    cached = env['_AOP_product']
    impl = getattr(cached, '__wrapped__', None)
    if type(impl) is not FunctionType or not hasattr(cached, 'cache_info'):
        raise ValueError('isolated cache replay needs the supported SymPy cache wrapper')
    env['_AOP_product'] = lru_cache(maxsize=cached.cache_info().maxsize, typed=True)(impl)
    env['nC'] = FunctionType(src.__code__,env,src.__name__,src.__defaults__)
    return replace(site, fn=env['nC'])


def _memo(site, rows):
    values, answers = {}, []
    for args in rows:
        key = _key(site, args)
        if key not in values:
            values[key] = site.fn(*args)
        answers.append(_copy(site, values[key]))
    return answers


def _pairs(rule, rows, method, budget):
    tables, out = {}, []
    for args in rows:
        xs,ys,k = rule.normalize(*args)
        if method == 'sum-histogram':
            key = xs,ys
            if key not in tables:
                a,b = Counter(xs), Counter(ys)
                work = len(a)*len(b)
                if work > min(budget, 100_000):
                    return None
                budget -= work
                freq = Counter()
                for x,c in a.items():
                    for y,d in b.items():
                        freq[x+y] += c*d
                keys = sorted(freq)
                tables[key] = keys, list(accumulate(map(freq.get, keys), initial=0))
            keys, prefix = tables[key]
            out.append(prefix[bisect_right(keys,k)])
        else:
            if method == 'bisect':
                order = sorted(ys)
            else:
                if ys not in tables:
                    tables[ys] = sorted(ys)
                order = tables[ys]
            out.append(sum(bisect_right(order,k-x) for x in xs))
    return out


def _numpy_batch(sizes):
    import numpy as np
    unique = set(sizes)
    row = np.ones(1)
    table = {0: row}
    for k in range(1, max(unique, default=0)+1):
        prev = row
        row = np.zeros(len(prev)+k)
        row[:len(prev)] = prev*0.5
        row[k:] += prev*0.5
        if k in unique:
            table[k] = row
    return table


def _methods(site, rows, native):
    yield 'original'
    if len({_key(site, row) for row in rows}) < len(rows):
        yield 'memo'
    if site.kind == 'pairs':
        yield 'bisect'
        yield 'shared-sort'
        yield 'sum-histogram'
    elif site.kind == 'inventory':
        yield 'shared-inventory'
        if 'flint' in sys.modules:
            yield 'checked-flint'
    elif site.kind == 'signed_rank':
        yield 'shared-numpy'
        if native:
            yield 'signed-native'
    else:
        if site.kind != 'box':
            yield 'rank-python'
        if native:
            yield 'rank-native'
            if site.kind == 'box':
                yield 'rank-scalar-native'


def _run(site, batch, method, budget, details):
    if method == 'original':
        return [site.fn(*args) for args in batch]
    rows = requests(site, batch, budget)
    if rows is None:
        return None
    if method == 'memo':
        return _memo(site, rows)
    if site.kind == 'pairs':
        return _pairs(site.pair, rows, method, budget)
    if site.kind == 'inventory':
        proposer = multisets.flint_row if method == 'checked-flint' else None
        stats = {}
        answers = multisets.counts([(tuple(bag.values()), k) for bag,k in rows],
                                   propose=proposer, budget=budget, report=stats)
        plans = stats.get('plans', ())
        details.update(tables=len(plans), distinct=stats.get('distinct'),
                       inferred_bases=sum(p['strategy']=='anchor' for p in plans),
                       checked_proposals=sum(p['method'].startswith('checked-') for p in plans))
        return answers
    if site.kind == 'signed_rank':
        sizes = [n for n, in rows]
        table = (_numpy_batch(sizes) if method == 'shared-numpy'
                 else sites.signed_batch(sizes, max_cells=budget))
        return [table[n].copy() for n in sizes]
    from finite import rank_batch
    if method == 'rank-scalar-native':
        return [site.fn(*q, native=True) for q in rows]
    return rank_batch(rows, native=method == 'rank-native', budget=budget, report=details)


def _same(site, expected, result):
    if type(result) is not list or len(expected) != len(result):
        return False
    if site.kind == 'signed_rank':
        return all(type(x) is type(y) and x.dtype == y.dtype and x.shape == y.shape
                   and x.tobytes() == y.tobytes() for x,y in zip(expected,result))
    return all(type(y) is int and type(x) is int and x == y for x,y in zip(expected,result))


_FAILURES = (ArithmeticError, ValueError, MemoryError, OSError, RuntimeError,
             ImportError, subprocess.SubprocessError)


class Plan:
    """Frozen route choice. Never retains the calibration inputs or their answers."""
    def __init__(self, site, budget, method, report):
        self._site, self._budget, self._method = site, budget, method
        self.report = report
        self.stats = Counter()

    @property
    def method(self):
        return self._method

    def receipt(self):
        """No raw inputs. Bind the route to the site, planner and proof source."""
        site = self._site
        if not site.live():
            raise ValueError('stale source bindings')
        files = ['runtime.py', 'planner.py', 'matcher.py', 'Runtime.lean']
        if site.kind == 'pairs':
            files.append('pair_source.py')
        elif site.kind == 'inventory':
            files += ['multisets.py','Multisets.lean']
        elif site.kind == 'signed_rank':
            files += ['sites.py','signed.cpp','Statistics.lean']
        else:
            files += ['../finite/rank_queries.py','../finite/sums.py',
                      '../finite/word.py','../finite/word.cpp','RankCorrection.lean','RankShare.lean']
        receipt = dict(kind=site.kind, method=self.method, parameters=list(site.params),
                       source_sha256=site.source_hash, budget=self._budget,
                       files={f:build.digest((build.ROOT/f).read_bytes()) for f in files})
        if site.pair and 'certificate_sha256' in self.report:
            text = pair_source.certificate(site.fn)
            digest = build.digest(text.encode())
            if digest != self.report['certificate_sha256']:
                raise ValueError('pair certificate changed since replay')
            receipt['certificate_sha256'] = digest
        return receipt

    def try_batch(self, batch):
        """Return None on decline. Never fall through to original on guard failure."""
        if self.method == 'original' or not _batch_shape(batch, self._budget):
            return None
        try:
            return _run(self._site, batch, self.method, self._budget, {})
        except _FAILURES:
            return None

    def batch(self, batch):
        """A batch is a concrete list/tuple of positional argument tuples."""
        if type(batch) not in (tuple,list) or any(type(q) is not tuple for q in batch):
            raise TypeError('expected a sequence of argument tuples')
        values = self.try_batch(batch)
        if values is None:
            self.stats['original'] += len(batch)
            return [self._site.fn(*args) for args in batch]
        self.stats['optimized'] += len(batch)
        return values

    def prepare(self, batch):
        """Build a callable for this *new* working set. Unknown keys call the source."""
        site = self._site
        rows = requests(site, batch, self._budget) if _batch_shape(batch,self._budget) else None
        answers = self.try_batch(batch) if rows is not None else None
        if answers is None:
            return site.fn
        table = {_key(site, q): v for q,v in zip(rows, answers, strict=True)}

        def lookup(*args, **kw):
            if not kw:
                current = requests(site, [args], self._budget)
                if current is not None:
                    key = _key(site, current[0])
                    if key in table:
                        return _copy(site, table[key])
            return site.fn(*args, **kw)
        return lookup


def _batch_shape(batch, limit):
    return (type(batch) in (tuple,list) and len(batch) <= limit and
            all(type(args) is tuple for args in batch))


def select(site, rows, budget, *, repeats=3, batches=1, native=True, lean='lean',
           cache_use=None, inventory_cache='observed'):
    """Replay explicitly, reject divergent candidates, score measured amortized cost."""
    if (type(repeats) is not int or repeats < 1 or type(batches) is not int or batches < 1
            or type(native) is not bool):
        raise ValueError('expected positive repeats and batches, and boolean native')
    start = now()
    report = dict(kind=site.kind, source_sha256=site.source_hash, batches=batches,
                  captured=len(rows), timings={}, rejected={})
    cold = False
    if site.kind == 'inventory':
        if inventory_cache not in ('observed','fresh','warm'):
            raise ValueError('inventory_cache must be observed, fresh or warm')
        cold = inventory_cache == 'fresh' or (inventory_cache == 'observed'
            and cache_use is not None and cache_use['misses'] > cache_use['hits'])
        report.update(cache_delta=cache_use, calibration_cache='fresh' if cold else 'warm')
        if cold and sum(sum(bag.values()) for bag,k in rows) > budget:
            report.update(selected='original', reason='cold replay budget',
                          calibration_ns=now()-start)
            return Plan(site, budget, 'original', report)
    if site.pair:
        try:
            report['certificate_sha256'] = pair_source.verify(site.fn, lean=lean)
        except _FAILURES as exc:
            report.update(selected='original', proof_error=type(exc).__name__,
                          calibration_ns=now()-start)
            return Plan(site, budget, 'original', report)
        report['proof_ns'] = now()-start

    methods = list(_methods(site, rows, native))
    runs = {method: [] for method in methods}
    details = {method: {} for method in methods}
    expected = None
    # First use includes lazy loading and compilation. Alternate replay order.
    for trial in range(repeats+1):
        for method in (methods if trial%2 == 0 else reversed(methods)):
            if method in report['rejected']:
                continue
            if not site.live():
                raise ValueError('source changed during calibration')
            try:
                trial_site = _isolated(site) if cold and method in ('original','memo') else site
                then = now()
                answers = _run(trial_site, rows, method, budget, details[method])
                elapsed = now()-then
            except _FAILURES as exc:
                if method == 'original':
                    raise
                report['rejected'][method] = type(exc).__name__
                continue
            if expected is None:
                expected = answers
            elif not _same(site, expected, answers):
                if method == 'original':
                    raise ValueError('unstable reference results')
                report['rejected'][method] = 'declined' if answers is None else 'mismatch'
                continue
            runs[method].append(elapsed)
    for method, times in runs.items():
        if method not in report['rejected']:
            typical = median_low(times[1:])
            setup = max(0, times[0]-typical)
            report['timings'][method] = dict(first_ns=times[0], samples_ns=times[1:],
                median_ns=typical, setup_ns=setup, predicted_ns=setup+batches*typical,
                details=details[method])
    times = report['timings']
    # Both native rank routes load the same library. Do not give the second
    # contender a free build just because it ran after the first.
    ranks = [times[k] for k in ('rank-native','rank-scalar-native') if k in times]
    if len(ranks) == 2:
        shared = max(t['setup_ns'] for t in ranks)
        for t in ranks:
            t.update(setup_ns=shared, predicted_ns=shared+batches*t['median_ns'])
    best = min(times, key=lambda k: times[k]['predicted_ns'])
    report.update(selected=best, calibration_ns=now()-start)
    return Plan(site, budget, best, report)
