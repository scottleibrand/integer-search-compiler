"""Exact threshold queries for independent fair dice with equally weighted outcomes."""

import json
import platform
from fractions import Fraction
from math import comb
from statistics import median
from time import perf_counter_ns as clock

import icepool

from finite import compile_search, compile_sum


def trial(n, sides, at_least):
    domains = [range(1, sides + 1)] * n
    plan = compile_sum(domains)
    # d-sided dice with sum >= t are in bijection with sums <= n(d+1)-t.
    cap = n * (sides + 1) - at_least
    k = cap - n

    def valid(x):
        return sum(x[i] for i in range(n)) <= cap

    auto = compile_search(domains, where=valid)

    def formula():
        a = sum(
            (-1) ** j * comb(n, j) * comb(k - j * sides + n, n)
            for j in range(k // sides + 1)
        )
        return Fraction(a, sides**n)

    def cold():
        p = compile_sum(domains)
        return Fraction(p.count_le(cap), p.total)

    def compiled():
        return Fraction(plan.count_le(cap), plan.total)

    def fresh_pool():
        d = icepool.Die(range(1, sides + 1))
        return (n @ d).probability(">=", at_least)

    def cached_pool():
        return (n @ icepool.d(sides)).probability(">=", at_least)

    dist = n @ icepool.d(sides)

    def existing_dist():
        return dist.probability(">=", at_least)

    value = formula()
    assert Fraction(auto.count(), auto.candidates) == value
    timings = {}
    methods = [formula, cold, compiled, fresh_pool, cached_pool, existing_dist]
    for i in range(9):
        for fn in methods[:: 1 if i % 2 == 0 else -1]:
            start = clock()
            result = fn()
            timings.setdefault(fn.__name__, []).append(clock() - start)
            assert result == value
    print(
        json.dumps(
            dict(
                n=n,
                sides=sides,
                at_least=at_least,
                probability=str(value),
                plan=auto.explain()["method"],
                ns=timings,
                median_us={k: median(v) / 1000 for k, v in timings.items()},
            )
        )
    )


if __name__ == "__main__":
    print(
        json.dumps(dict(python=platform.python_version(), icepool=icepool.__version__))
    )
    for case in [(8, 6, 32), (40, 6, 160), (100, 6, 400), (10, 20, 125)]:
        trial(*case)
