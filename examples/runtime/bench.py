"""Trace first, select on training workloads, measure separate held-out calls."""
from bisect import bisect_right
from collections import Counter
from importlib.metadata import version
import json
import os
from pathlib import Path
import platform
from random import Random
from statistics import median
import tempfile
from time import perf_counter_ns as now

import numpy as np
from scipy.stats import wilcoxon
from scipy.stats import _wilcoxon as core
from sklearn.datasets import load_digits
from sympy.functions.combinatorial.numbers import nC, _AOP_product

import finite
import isc
from isc import planner
from examples.sites.batch import scoped, shared_numpy
from .source import within


def compare(methods, expected=None, *, cold=False):
    def check(value):
        if isinstance(value, list):
            assert value == expected and all(type(x) is int for x in value)
        else:
            assert all(a.tobytes() == b.tobytes() for a,b in zip(value,expected,strict=True))
    samples = {method: [] for method in methods}
    if expected is None:
        expected = methods['original']()
    rng = Random(584)
    for rep in range(8):
        for method in rng.sample(list(methods),len(methods)):
            if cold:
                # Only in this standalone benchmark. This is the real SymPy
                # cache, independent of the selector's cloned cold replay.
                _AOP_product.cache_clear()
            start = now()
            got = methods[method]()
            dt = now()-start
            check(got)
            if rep:
                samples[method].append(dt)
    return dict(ns=samples, median_ns={m: median(times) for m,times in samples.items()})


def discover(fn, run, batches):
    # Only application paths and trusted library identities, no function hints.
    start = now()
    with isc.observe(paths=Path(__file__).with_name('source.py')) as trace:
        run()
    observed = now()-start
    assert fn in trace.candidates()
    report = next(row for row in trace.report() if row['function']==fn.__qualname__)
    plan = trace.tune(fn, repeats=5, batches=batches)
    assert not plan.report['rejected'], plan.report
    trace.clear()
    return plan, dict(instrumented_ns=observed, observations=report, selection=plan.report)


def scalar(fn, training, holdout, batches=500):
    plan, data = discover(fn, lambda: [fn(*q) for q in training], batches)
    methods = {'original': lambda: [fn(*q) for q in holdout],
               'selected': lambda: plan.batch(holdout)}
    for method in plan.report['timings']:
        if method != 'original':
            # Diagnostic control with the same guard, independent of the selected path.
            methods[method] = lambda m=method: planner._run(plan._site, holdout, m, plan._budget, {})
    if fn is within:
        def hand():
            # x < y+k iff y > x-k. The driver knows both lists are fixed.
            order = sorted(holdout[0][1])
            return [sum(len(order)-bisect_right(order,x-k) for x in xs)
                    for xs,ys,k in holdout]
        methods['known-sorted'] = hand
    cold = plan.report.get('calibration_cache') == 'fresh'
    data.update(holdout=len(holdout), measures=compare(methods, cold=cold))
    assert not plan.stats['original'] or plan.method == 'original'
    return data


def scipy_trial():
    def data(top):
        vals = np.full((16,top), np.nan)
        for i,row in enumerate(vals):
            row[:top-i] = np.arange(1,top-i+1)
            row[:top-i:3] *= -1
        return vals
    train, test = data(384), data(480)
    def original(inputs=test):
        return wilcoxon(inputs, axis=1, method='exact', nan_policy='omit')
    plan, result = discover(core._get_wilcoxon_distr, lambda: original(train), 250)
    def sizes():
        return set(map(int,np.sum(~np.isnan(test),axis=1)))
    def selected():
        # The surrounding SciPy API is unchanged. Explicit single-thread fixture only.
        with scoped(plan.prepare([(i,) for i in sizes()])):
            return original()
    def numpy_control():
        table = shared_numpy(sizes())
        with scoped(lambda i: table[i].copy()):
            return original()
    table = shared_numpy(sizes())
    def cached():
        with scoped(lambda i: table[i].copy()):
            return original()
    result.update(holdout=[465,480],measures=compare(
        dict(original=original,selected=selected,numpy=numpy_control,primed=cached)))
    return result


def main():
    rng = Random(1928)
    def pairs(span):
        x,y = [[rng.randrange(16) for _ in range(180)] for _ in range(2)]
        return [(x,y,j) for j in range(-span,span)]
    def ranks(start):
        return [(8, start+i, 1400+i) for i in range(32)]
    digits = dict(Counter(map(int,load_digits().target)))
    def edits(s,k):
        return [(digits | {i:digits[i]-s,j:digits[j]+s},k) for i in digits for j in digits if i != j]
    result = dict(python=platform.python_version(), arch=platform.machine(),
                  versions={p:version(p) for p in ['numpy','scipy','sympy','scikit-learn']})
    with tempfile.TemporaryDirectory() as cache:
        os.environ['ISC_CACHE_DIR'] = cache
        result['wilcoxon'] = scipy_trial()
        result['ranks'] = scalar(finite.count_box_le, ranks(1500), ranks(1650))
        result['inventory'] = scalar(nC, edits(1,800), edits(2,803))
        # Prime both distinct batches for the warm workload.
        for args in edits(1,800)+edits(2,803):
            nC(*args)
        result['inventory_warm'] = scalar(nC, edits(1,800), edits(2,803))
        result['pairs'] = scalar(within,pairs(12),pairs(14))
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
