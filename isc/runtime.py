"""Opt-in observations of real calls. No patching, disk traces or new threads."""
import ast
from collections import Counter
from dataclasses import dataclass
import inspect
import os
import sys
import textwrap
from time import perf_counter_ns
from types import FunctionType, CodeType

from . import build, matcher, pair_source, sites


def _plain(x):
    return type(x) is int and x.bit_length() <= 4096


def _snapshot(args, remaining, *, bags=False, reuse=None, review=False):
    """Copy only supported builtins. Never iterate an application-defined object."""
    out = []
    start = remaining
    for arg in args:
        remaining -= 1
        if remaining < 0:
            return None
        if _plain(arg) or (bags and arg is False):
            out.append(arg)
        elif type(arg) is list or type(arg) is tuple:
            remaining -= len(arg)
            if remaining < 0:
                return None
            if reuse is not None and id(arg) in reuse:
                out.append(reuse[id(arg)])
                continue
            if not all(map(_plain, arg)):
                return None
            out.append(tuple(arg))
            if reuse is not None:
                reuse[id(arg)] = out[-1]
        elif (review and 'numpy' in sys.modules
              and type(arg) is vars(sys.modules['numpy']).get('ndarray')
              and arg.ndim == 1 and arg.dtype.kind in 'iu'):
            remaining -= len(arg)
            if remaining < 0:
                return None
            out.append(tuple(arg.tolist()))
        elif bags and type(arg) is dict:
            remaining -= 2*len(arg)
            if remaining < 0:
                return None
            if any(not (_plain(k) or (type(k) is str and len(k) <= 256))
                   or not _plain(v) for k,v in arg.items()):
                return None
            out.append(arg.copy())
        else:
            return None
    return tuple(out), start-remaining


def _installed():
    # Deliberately do not import additional packages just for observation.
    for package, name in [('scipy.stats._hypotests', '_get_wilcoxon_distr'),
                          ('sympy.functions.combinatorial.numbers', 'nC'),
                          ('finite.sums', 'count_box_le')]:
        mod = sys.modules.get(package)
        if mod is not None:
            fn = vars(mod).get(name)
            if type(fn) is FunctionType:
                yield fn


@dataclass(frozen=True)
class _Site:
    fn: FunctionType
    kind: str
    live: object
    params: tuple
    source_hash: str
    pair: object = None


def _binding(fn, name, module, helpers):
    mod = sys.modules.get(module)
    if mod is None or vars(mod).get(name) is not fn or fn.__globals__ is not vars(mod):
        return None
    code = fn.__code__
    env = fn.__globals__
    deps = {k: env[k] for k in helpers}
    codes = {k: v.__code__ for k, v in deps.items() if type(v) is FunctionType}
    return lambda: (fn.__code__ is code and env.get(name) is fn
                    and all(env.get(k) is v for k,v in deps.items())
                    and all(deps[k].__code__ is v for k,v in codes.items()))


def _site(fn, templates):
    """Identify live functions, never just similarly named call sites."""
    try:
        src = textwrap.dedent(inspect.getsource(fn))
        digest = build.digest(src.encode())
        if fn.__name__ == 'nC' and digest == '7ccf285ded40c9f0699a598b723bfc379cfb6802565c20debcfae0a6dc6baac1':
            bound = _binding(fn, 'nC', 'sympy.functions.combinatorial.numbers',
                             ('_multiset_histogram', '_MultisetHistogram', '_AOP_product'))
            compiled = next(x for x in compile(src,'<nC>','exec',dont_inherit=True).co_consts
                            if type(x) is CodeType)
            if bound and matcher.signature(compiled) == matcher.signature(fn.__code__):
                def current():
                    defaults = fn.__defaults__
                    return (bound() and defaults is not None and len(defaults) == 2
                            and defaults[0] is None and defaults[1] is False)
                return _Site(fn, 'inventory', current, ('n','k','replacement'), digest)
        if fn.__name__ == 'count_box_le':
            bound = _binding(fn, 'count_box_le', 'finite.sums', ('_box_prefix', '_compile'))
            if bound:
                def rank_live():
                    kw = fn.__kwdefaults__ or {}
                    return (bound() and kw.get('native') is False and _plain(kw.get('budget'))
                            and kw['budget'] == 2_000_000 and fn.__defaults__ is None)
                return _Site(fn, 'box', rank_live, ('m','n','k','budget','native'), digest)
        node, = ast.parse(src).body
        if sites.identify(node) == 'signed_rank':
            import numpy as np
            _, guard, params = matcher.live(fn, {matcher.shape(node): 'signed_rank'})
            ones, zeros, dtype = np.ones, np.zeros, np.float64
            def current_numpy():
                return (guard() and fn.__globals__.get('np') is np and np.ones is ones
                        and np.zeros is zeros and np.float64 is dtype)
            return _Site(fn, 'signed_rank', current_numpy, params, digest)
        match = matcher.live(fn, templates)
        if match and match[0][1] in ('ranks', 'rank_limit'):
            return _Site(fn, match[0][1], match[1], match[2], digest)
        pair = pair_source.lower(fn)
        if pair:
            return _Site(fn, 'pairs', pair[1], pair[2], digest, pair[0])
    except (AttributeError, TypeError, KeyError, SyntaxError, ValueError,
            OSError, StopIteration, ImportError, RecursionError):
        pass
    code = fn.__code__
    params = code.co_varnames[:code.co_argcount+code.co_kwonlyargcount]
    return _Site(fn, 'review', lambda: False, params, '')


def _accept(site, args, remaining, reuse=None):
    """Only positional default-policy calls can be replayed. Return snapshots and cost."""
    kind = site.kind
    if len(args) != len(site.params):
        return None
    if kind == 'signed_rank':
        import numpy as np
        n, = args
        if (type(n) is not int and type(n) is not np.int32 and type(n) is not np.int64
                or not 0 <= int(n) <= 1000):
            return None
        cells = int(n)*(int(n)+1)//2 + 1
        return ((int(n),), cells) if cells <= remaining else None
    saved = _snapshot(args, remaining, bags=kind in ('inventory','box'),
                      reuse=reuse, review=kind == 'review')
    if saved is None:
        return None
    values, cost = saved
    if kind == 'inventory':
        bag, k, replace = values
        if (type(bag) is not dict or not bag or not _plain(k) or replace is not False
                or min(bag.values()) <= 0 or not 0 <= k <= sum(bag.values()) <= 2_000_000):
            return None
        return (bag,k), cost
    if kind == 'pairs':
        xs, ys, k = values
        if type(xs) is not tuple or type(ys) is not tuple or not _plain(k):
            return None
    if kind == 'box':
        m,n,k,budget,native = values
        if (native is not False or not _plain(budget) or budget != 2_000_000
                or not all(map(_plain,(m,n,k))) or not 0 <= k < 100_000
                or min(m,n) < 1 or min(m,n)*(k+1) > budget or 2*k > m*n):
            return None
        return (m,n,k), cost
    if kind in ('ranks', 'rank_limit'):
        if (not all(map(_plain, values)) or min(values) < 0
                or sum(values[:2]) > 1_000_000 or values[2] > 100_000):
            return None
    return values, cost


def requests(site, batch, budget):
    """Guard a whole new batch before doing any speculative work."""
    if not site.live() or len(batch) > budget:
        return None
    result = []
    # Each tuple in a stable concrete batch retains its argument references.
    # Never reuse by identity across separately observed or deployed calls.
    reuse = {} if site.kind == 'pairs' else None
    for args in batch:
        if site.kind == 'inventory' and len(args) == 2:
            args += (False,)
        if site.kind == 'box':
            if len(args) != 3:
                return None
            args += (2_000_000, False)
        saved = _accept(site, args, budget, reuse)
        if saved is None:
            return None
        args, cost = saved
        result.append(args)
        budget -= cost
    return result


def _features(kind, rows):
    if kind == 'threshold_grid':
        return dict(cutoffs=sum(r[2].size for r in rows),
                    comparisons=sum(r[0].size*r[2].size for r in rows),
                    metrics=sorted({r[3] for r in rows}))
    # Keep raw values out of reports. A projection is evidence of reuse only.
    if kind == 'inventory':
        rows = [(tuple(sorted(bag.values())), k) for bag,k in rows]
    distinct = len(set(rows))
    repeated = [len({r[i] for r in rows}) for i in range(len(rows[0]))] if rows else []
    info = dict(distinct=distinct, duplicate_calls=len(rows)-distinct,
                distinct_per_argument=repeated)
    if kind == 'pairs':
        info['array_pairs'] = len({r[:2] for r in rows})
    if kind == 'signed_rank' and rows:
        info['shared_steps'] = sum(r[0] for r in set(rows))-max(r[0] for r in rows)
    if kind in ('box','ranks','rank_limit'):
        info['short_dimensions'] = len({min(r[:2]) for r in rows})
    if kind == 'inventory' and rows:
        info['inventory_shapes'] = repeated[0]
        info['different_capacities'] = sum(caps != rows[0][0] for caps,_ in rows)
    return info


class Observation:
    """Observe only this thread. Sources must be trusted, stable, plain functions."""
    def __init__(self, *targets, paths=(), libraries=True, limit=4096, budget=2_000_000):
        if any(type(fn) is not FunctionType for fn in targets):
            raise TypeError('expected Python functions')
        if any(type(n) is not int or n < 1 for n in (limit,budget)):
            raise ValueError('positive call and cell limits required')
        if isinstance(paths, (str, os.PathLike)):
            paths = [paths]
        self.paths = tuple(os.path.abspath(p) for p in paths)
        self.limit, self.budget = limit, budget
        self._left, self._cells = limit, budget
        self._seen = {}
        self._templates = build.templates(build.plugins(()))
        self._sites, self._rows = {}, {}
        self._pending, self._busy = {}, set()
        self._times, self._dropped = Counter(), Counter()
        self._entered = self._finished = False
        self._curve = None
        self._cache_before, self._cache_use = {}, {}
        self._callback = self._profile
        for fn in (*targets, *(_installed() if libraries else ())):
            self._register(fn)

        if libraries and 'sklearn.model_selection' in sys.modules:
            try:
                from . import sklearn_grid
            except (ImportError, AttributeError):
                return
            if sklearn_grid.live():
                fn = sklearn_grid._SCORE
                self._curve = sklearn_grid
                self._seen[id(fn.__code__)] = fn
                self._sites[fn] = _Site(fn, 'threshold_grid', sklearn_grid.live, (),
                                         sklearn_grid._DIGESTS[0])
                self._rows[fn] = []

    def _register(self, fn):
        code = fn.__code__
        if code.co_flags & (inspect.CO_GENERATOR | inspect.CO_COROUTINE | inspect.CO_ASYNC_GENERATOR):
            return
        self._seen[id(code)] = fn
        self._sites[fn] = _site(fn, self._templates)
        self._rows[fn] = []

    def __enter__(self):
        if self._entered or sys.getprofile() is not None:
            raise RuntimeError('use a fresh observation without another profiler')
        for fn, site in self._sites.items():
            if site.kind == 'inventory' and site.live():
                info = getattr(fn.__globals__['_AOP_product'], 'cache_info', None)
                if info is not None:
                    self._cache_before[fn] = info, info()
        self._entered = True
        sys.setprofile(self._callback)
        return self

    def __exit__(self, *exc):
        if sys.getprofile() is self._callback:
            sys.setprofile(None)
        for fn, (info, before) in self._cache_before.items():
            after = info()
            hits, misses = after.hits-before.hits, after.misses-before.misses
            if min(hits,misses) >= 0:
                self._cache_use[fn] = dict(hits=hits, misses=misses)
        self._finished = True
        self._pending.clear()
        self._busy.clear()

    def _profile(self, frame, event, result):
        if event == 'return':
            record = self._pending.pop(id(frame), None)
            if record is not None:
                fn, args, start = record
                self._busy.remove(fn)
                if args is None and result is not None:
                    try:
                        captured = self._curve.capture(frame.f_locals, result, self._cells)
                    except Exception:
                        # An optional profiler must not turn an already successful
                        # application return into an error (e.g. a custom estimator).
                        captured = None
                    if captured is None:
                        self._dropped[fn] += 1
                        return
                    args, cost = captured
                    self._cells -= cost
                if result is None:
                    self._dropped[fn] += 1
                else:
                    self._rows[fn].append(args)
                    self._times[fn] += perf_counter_ns()-start
            return
        if event != 'call':
            return
        code = frame.f_code
        key = id(code)
        if key not in self._seen:
            if not self.paths:
                return
            if len(self._seen) >= 16384:
                return
            self._seen[key] = None
            file = os.path.abspath(code.co_filename)
            if not any(file == p or file.startswith(p+os.sep) for p in self.paths):
                return
            fn = frame.f_globals.get(code.co_name)
            if type(fn) is not FunctionType or fn.__code__ is not code:
                return
            self._register(fn)
        fn = self._seen[key]
        if fn is None or fn in self._busy or fn.__code__ is not code or frame.f_globals is not fn.__globals__:
            return
        site = self._sites[fn]
        if not self._left or (site.kind != 'review' and not site.live()):
            self._dropped[fn] += 1
            return
        if site.kind == 'threshold_grid':
            self._left -= 1
            self._busy.add(fn)
            self._pending[id(frame)] = fn, None, perf_counter_ns()
            return
        env = frame.f_locals
        args = tuple(env[p] for p in site.params)
        saved = _accept(site, args, self._cells)
        if saved is None:
            self._dropped[fn] += 1
            return
        args, cost = saved
        self._cells -= cost
        self._left -= 1
        self._busy.add(fn)
        self._pending[id(frame)] = fn, args, perf_counter_ns()

    def report(self):
        rows = []
        for fn, site in self._sites.items():
            calls = self._rows[fn]
            if calls or self._dropped[fn]:
                rows.append(dict(function=fn.__qualname__, module=fn.__module__,
                                 kind=site.kind, captured=len(calls), declined=self._dropped[fn],
                                 inclusive_ns=self._times[fn], **_features(site.kind, calls)))
        return sorted(rows, key=lambda row: -row['inclusive_ns'])

    def reuse(self):
        """Review-only hints across sites, even without a recognized algorithm.

        Match whole integer sequences by value, then by multiset. No array
        digest or contents in the result, and no reuse rights from matching.
        """
        groups = {}
        for fn, rows in self._rows.items():
            for args in rows:
                for i, x in enumerate(args):
                    if type(x) is tuple and len(x) >= 2:
                        key = tuple(sorted(x))
                        entry = groups.setdefault(key, (Counter(), set()))
                        entry[0][fn, i] += 1
                        entry[1].add(x)
        hints = []
        for k, (uses, orders) in groups.items():
            if uses.total() > 1:
                hints.append(dict(cells=len(k), calls=uses.total(), orders=len(orders),
                    review_only=True, sites=[dict(module=f.__module__, function=f.__qualname__,
                    argument=i, uses=n) for (f,i),n in uses.items()]))
        return sorted(hints, key=lambda x: -(x['calls']-1)*x['cells'])

    def candidates(self):
        def repeated(fn, site):
            if site.kind == 'threshold_grid':
                # Even a single prefit fold can have many cutoffs.
                return sum(row[2].size for row in self._rows[fn]) >= 2
            return len(self._rows[fn]) >= 2
        return [fn for fn, site in self._sites.items()
                if site.kind != 'review' and repeated(fn, site) and site.live()]

    def tune(self, fn, **kwargs):
        from .planner import select
        if not self._finished or fn not in self.candidates():
            raise ValueError('need a completed, recognized trace with repeated calls and live bindings')
        if self._sites[fn].kind == 'threshold_grid':
            return self._curve.tune_grid(self._rows[fn], **kwargs)
        return select(self._sites[fn], self._rows[fn], self.budget,
                      cache_use=self._cache_use.get(fn), **kwargs)

    def clear(self):
        if not self._finished:
            raise RuntimeError('finish observation first')
        for rows in self._rows.values():
            rows.clear()
        self._times.clear()
        self._dropped.clear()
        self._cache_use.clear()
        self._cache_before.clear()


def observe(*targets, **options):
    return Observation(*targets, **options)
