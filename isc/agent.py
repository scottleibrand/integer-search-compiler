"""Use trusted cProfile data and measured timings to prioritize a port."""
import ast
from pathlib import Path
import pstats
import statistics
import time
import tokenize

from . import build, matcher
from .sites import identify
from .discovery import opportunities as review_sites


def scan(paths, *, profile=None, extra=(), opportunities=False):
    rules = build.plugins(extra)
    templates = build.templates(rules)
    costs = {}
    if profile:
        for (path, line, name), (_, calls, own, cumulative, _) in pstats.Stats(str(profile)).stats.items():
            key = (Path(path).resolve(), name)
            costs.setdefault(key, []).append((line, calls, own, cumulative))
    hits = []
    for source in paths:
        path = Path(source)
        for file in sorted(path.rglob('*.py')) if path.is_dir() else [path]:
            with tokenize.open(file) as f:
                tree = ast.parse(f.read(), filename=str(file))
            if opportunities:
                for row in review_sites(tree,file):
                    key = (file.resolve(), row['function'].split('.')[-1])
                    samples = [v for v in costs.get(key,[]) if v[0]==row['function_line']]
                    if len(samples)==1:
                        _, calls, own, cumulative = samples[0]
                        row.update(calls=calls, self_seconds=own, cumulative_seconds=cumulative)
                    hits.append(row)
            for node in tree.body:
                if not isinstance(node, ast.FunctionDef):
                    continue
                match = matcher.match(node, templates)
                samples = costs.get((file.resolve(), node.name), [])
                adapter = identify(node) if not match else None
                if not adapter and not match and not samples:
                    continue
                row = dict(file=str(file), line=node.lineno, function=node.name,
                           candidate=match[1] if match else None)
                if match and (family := build.family(rules[match[0]])):
                    row['shared_intermediate'] = family
                if adapter:
                    row["explicit_adapter"] = adapter
                elif not match:
                    row['reason'] = ('decorator or unsupported signature' if not matcher.shape(node)
                                     else 'no exact or normalized integer template')
                if len(samples) == 1:
                    _, calls, own, cumulative = samples[0]
                    row.update(calls=calls, self_seconds=own, cumulative_seconds=cumulative)
                hits.append(row)
    return sorted(hits, key=lambda r: -r.get('cumulative_seconds', 0))


def assess(wrapped, args, *, control=None, repeats=5, calls=1):
    """Time pure, tractable inputs only. Charge the entire suite build to this port."""
    if not wrapped.plugin or repeats < 1 or calls < 1:
        raise ValueError('need a match and positive repeat and call counts')
    runners = dict(original=wrapped.original, optimized=wrapped)
    if control is not None:
        runners['control'] = control
    baseline = wrapped.original(*args)
    if type(baseline) is not int or wrapped.try_fast(*args) != baseline:
        raise ValueError('no matching fast result')
    before = wrapped.stats['fallback']
    samples = {k:[] for k in runners}
    for j in range(repeats+1):
        for key in (list(runners) if j % 2 else list(reversed(runners))):
            start = time.perf_counter_ns()
            answer = runners[key](*args)
            ns = time.perf_counter_ns()-start
            if type(answer) is not int or answer != baseline:
                raise ValueError(f'{key} disagrees with source')
            if j:
                samples[key].append(ns)
    if wrapped.stats['fallback'] != before:
        raise ValueError('fallback during benchmark')
    med = {k:statistics.median(v) for k,v in samples.items()}
    saved = min(med.get('control', med['original']), med['original']) - med['optimized']
    cost = wrapped.suite.build_seconds
    return dict(plugin=wrapped.plugin, median_ns=med, samples_ns=samples, build_seconds=cost,
                speedup_vs_source=med['original']/med['optimized'],
                break_even_calls=int(cost*1e9//saved)+1 if saved>0 else None,
                expected_net_seconds=calls*saved/1e9-cost, expected_calls=calls)
