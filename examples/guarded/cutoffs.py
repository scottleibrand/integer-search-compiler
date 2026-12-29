"""Time complete calls. Use PYTHONPATH=. to select the checkout being measured."""
import argparse
import csv
import json
from math import comb
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

import isc
from isc.rules.rank_limit.source import first_excess
from examples.shift.trials import batches, reference
from finite import compile_sum


def timed(methods, expected, repeats=9):
    # Warm-up and rotate the first method. Every answer, even a warm-up, counts.
    times = {name: [] for name in methods}
    names = list(methods)
    first = {}
    for i in range(repeats+1):
        for name in names:
            start = perf_counter_ns()
            value = methods[name]()
            elapsed = perf_counter_ns() - start
            if value != expected:
                raise ValueError((name, value, expected))
            if i:
                times[name].append(elapsed)
            else:
                first[name] = elapsed
        names = names[1:] + names[:1]
    return dict(first_ns=first, ns=times, median_us={k: round(median(v)/1000, 2) for k,v in times.items()})


def plan_for(m, n, native):
    return compile_sum([range(m+n)]*m, order='strict', native=native)


def binary(plan, stop, budget):
    lo, hi = 0, stop
    while lo < hi:
        k = (lo+hi)//2
        if plan.count_le(plan.minimum+k) > budget:
            hi = k
        else:
            lo = k+1
    return lo


def singles(f, baseline):
    with (Path(__file__).parents[1]/'exact_ranks/results/boundaries.csv').open() as csvfile:
        tests = [(int(r['m']), 17000, int(r['last_U'])+1) for r in csv.DictReader(csvfile)
                 if int(r['n']) == 17000]
    for m,n in [(9, 8000), (12, 2000)]:
        tests.append((m, n, reference(m, 200, [n])[0]))
    for m,n,want in tests:
        stop, b = m*n//2+1, comb(m+n, m)//200
        methods = {'worker': lambda: f.try_fast(m, n, stop, b)}
        start = perf_counter_ns()
        value = methods['worker']()
        first = perf_counter_ns()-start
        if value != want:
            raise ValueError((m, n, value, want))
        row = dict(m=m, n=n, expected=want, first_worker_ns=first)
        if not baseline:
            plan = plan_for(m, n, True)
            row['native_method'] = plan.method
            methods.update(
                native_reused=lambda: binary(plan, stop, b),
                native_rebuilt=lambda: binary(plan_for(m, n, True), stop, b),
                python_rebuilt=lambda: binary(plan_for(m, n, False), stop, b))
        row.update(timed(methods, want))
        yield row


def mixed(f, folder, output):
    # Use the existing standalone certified solver and its original driver.
    sys.path.insert(0, str(Path(isc.__file__).resolve().parents[1]/'examples/shift'))
    import bench as trial
    output['standalone_build'] = trial.build('SDK', folder)
    output['batches'] = []
    with subprocess.Popen([str(folder/'SDK')], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as child:
        try:
            for m, d, ns in batches():
                expected = reference(m, d, ns)
                jobs = [(n, comb(m+n, m)//d) for n in ns]
                args = [(m, n, m*n+1, b) for n,b in jobs]

                def standalone():
                    child.stdin.write(trial.ranks(m, jobs))
                    child.stdin.flush()
                    return json.loads(child.stdout.readline().split(' ', 1)[1])

                def plans(native):
                    return [binary(plan_for(m, n, native), m*n+1, b) for n,b in jobs]

                methods = dict(standalone=standalone)
                if not output['baseline']:
                    methods.update(worker=lambda: f.try_many(args),
                                   python=lambda: plans(False), native=lambda: plans(True))
                row = timed(methods, expected)
                output['batches'].append(dict(m=m, divisor=d, size=len(ns), **row))
        finally:
            child.stdin.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline', action='store_true', help='old worker singles and standalone batches')
    opts = parser.parse_args()
    with isc.Suite(strict=True, only=['rank_limit']) as suite:
        f = suite.wrap(first_excess)
        result = dict(lean=suite.report['lean'], source=suite.report['sha256'],
                      build_seconds=suite.build_seconds, cache_hit=suite.report['cache_hit'],
                      baseline=opts.baseline, singles=list(singles(f, opts.baseline)))
        with TemporaryDirectory() as td:
            mixed(f, Path(td), result)
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
