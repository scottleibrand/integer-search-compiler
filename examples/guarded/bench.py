"""Controlled scaling examples. Run python -m examples.guarded.bench from the checkout."""
from bisect import bisect_right
import json
import platform
import random
from statistics import median
from time import perf_counter_ns

from examples.guarded import hot
import isc


def sorted_join(xs, ys, k):
    order = sorted(ys)
    return sum(bisect_right(order, k-x) for x in xs)


def main():
    rank = isc.technique('rank')
    rng = random.Random(421)
    x, y = ([rng.randrange(-50000, 50000) for _ in range(3000)] for _ in range(2))
    cases = [
        (hot.cost, (2_000_000, 31, -15), lambda n,a,b: n*(a*(n-1)+2*b)//2),
        (hot.crossing, (2_000_000, 31, -15, 59_000_000),
         lambda n,a,b,k: min(n,max(0,(k-b+a-1)//a))),
        (hot.feasible, (x,y,100), sorted_join),
        (hot.ranks, (7,18,37), lambda *args: rank(*args,native=True)),
    ]
    with isc.Suite(strict=True) as suite:
        result = dict(host=platform.platform(), python=platform.python_version(),
                      report=suite.report, runs=[], large=[])
        for fn, args, control in cases:
            result['runs'].append(isc.assess(suite.wrap(fn),args,control=control,calls=100))
        # No enumeration at these sizes. Time the whole query including the bridge.
        fast = suite.wrap(hot.ranks)
        for args in [(8,2500,5118), (8,17000,3000), (8,10**9,3000)]:
            answers = {}
            times = {}
            for name, fn in [('lean',fast.try_fast),('python',rank),
                             ('native',lambda *a: rank(*a,native=True))]:
                raw = []
                for i in range(10):
                    t = perf_counter_ns()
                    ans = fn(*args)
                    dt = perf_counter_ns()-t
                    if ans is None or ans != answers.setdefault(name, ans):
                        raise ValueError('missing or inconsistent answer')
                    if i:
                        raw.append(dt)
                times[name] = raw
            if len(set(answers.values())) != 1:
                raise ValueError(answers)
            result['large'].append(dict(args=args,count=answers['lean'],samples_ns=times,
                                        median_ns={k:median(v) for k,v in times.items()}))
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
