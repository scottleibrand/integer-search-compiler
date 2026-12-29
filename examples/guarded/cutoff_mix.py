"""Compare warm rank searches on changing inputs. Run as a module from the SDK root."""
from functools import lru_cache
from math import comb, factorial, floor, sqrt
from statistics import median
from time import perf_counter_ns

from examples.guarded.cutoffs import binary, plan_for
from isc import Suite
from isc.rules.rank_limit.source import first_excess


@lru_cache(maxsize=64)
def quantile(m, divisor):
    """Lower 1/divisor quantile of a sum of m independent standard uniforms."""
    lo, hi = 0., m/2
    target = factorial(m)/divisor
    terms = [(-1)**j * comb(m, j) for j in range(m//2+1)]
    for _ in range(55):
        x = (lo+hi)/2
        if sum(terms[j]*(x-j)**m for j in range(int(x)+1)) > target:
            hi = x
        else:
            lo = x
    return (lo+hi)/2


def predict(row, divisor):
    """Python control with a floating-point guess and exact neighboring counts."""
    m, n, stop, budget = row
    plan = plan_for(m, n, False)
    x = quantile(m, divisor)
    k = floor(m*n/2 + sqrt(n*(m+n+1))*(x-m/2) + .5)
    if (0 <= k < stop and plan.count_le(plan.minimum+k-1) <= budget
            and plan.count_le(plan.minimum+k) > budget):
        return k
    return binary(plan, stop, budget)


def compare(worker, m, start, divisors):
    # Only the result-cache control sees the same inputs twice per round.
    cached = lru_cache(maxsize=64)(predict)
    times = {key: [] for key in ('batch', 'single', 'predict', 'binary', 'cached')}
    for i in range(10):
        jobs = []
        for j in range(31):
            n = start + i*31 + j
            d = divisors[j % len(divisors)]
            jobs.append(((m, n, m*n//2+1, comb(m+n, m)//d), d))
        rows = [row for row, _ in jobs]
        methods = {
            'batch': lambda: worker.try_many(rows),
            'single': lambda: [worker.try_fast(*row) for row in rows],
            'predict': lambda: [predict(*job) for job in jobs],
            'binary': lambda: [binary(plan_for(a, n, False), stop, b) for a,n,stop,b in rows],
            'cached': lambda: [cached(*job) for job in jobs],
        }
        expected = methods['cached']()
        keys = list(methods)
        for key in keys[i%len(keys):] + keys[:i%len(keys)]:
            t = perf_counter_ns()
            got = methods[key]()
            elapsed = perf_counter_ns()-t
            if got != expected:
                raise ValueError((key, jobs, got, expected))
            if i:
                times[key].append(elapsed/31000)
    print(m, start, divisors, {k: round(median(v), 3) for k,v in times.items()})


def main():
    with Suite(strict=True, only=['rank_limit']) as suite:
        print('worker', suite.report['sha256'])
        print('Median microseconds per call over nine batches of 31 fresh sizes after warm-up.')
        f = suite.wrap(first_excess)
        for m,n in [(2, 17000), (5, 17000), (8, 17000), (8, 10**6), (8, 10**9-309)]:
            compare(f, m, n, [200])
            compare(f, m, n, [7, 19, 97, 211, 997])


if __name__ == '__main__':
    main()
