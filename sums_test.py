"""Cross-check bounded sums, including the automatic single-limit route."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

from finite import BudgetError, compile_search, compile_sum, count_box_le
from finite.sums import _table, _table_python


def check(domains, order="free"):
    plan = compile_sum(domains, order=order)
    if order == "free":
        candidates = product(*domains)
    elif order == "strict":
        candidates = combinations(domains[0], len(domains))
    else:
        candidates = combinations_with_replacement(domains[0], len(domains))
    values = Counter(map(sum, candidates))
    assert (min(values), max(values), sum(values.values())) == (
        plan.minimum,
        plan.maximum,
        plan.total,
    )
    count = 0
    for v in range(plan.minimum - 2, plan.maximum + 3):
        count += values[v]
        assert plan.count_le(v) == count
        assert plan.count_eq(v) == values[v]


def automatic():
    for b in range(-12, 15):

        def where(x):
            return sum([x[0], -2 * x[1], 3 * x[1], 3]) < b  # noqa: B023 - compiled within this iteration

        ds = [range(-4, 6, 2), range(3, -5, -2), [7, 11, 11]]
        plan = compile_search(ds, where=where)
        expect = [x for x in product(*ds) if where(x)]
        assert plan.count() == len(expect)
        assert plan.exists() == bool(expect)
        assert plan.explain()["method"] == "periodic-sum"
        assert list(plan.matches()) == expect
        assert plan.count() == len(expect)
        assert plan.exists() == bool(expect)

    def nonlinear(x):
        return sum([x[0] ** 2, x[1]]) <= 8

    ds = [range(6)] * 2
    plan = compile_search(ds, where=nonlinear)
    assert plan.count() == sum(map(nonlinear, product(*ds)))
    assert plan.explain()["method"] == "bitsets"

    def large(x):
        return sum(x[j] for j in range(20)) <= 69

    ds = [range(1, 7)] * 20
    plan = compile_search(ds, where=large)
    center = sum((-1) ** j * comb(20, j) * comb(50 - 6 * j + 19, 19) for j in range(9))
    assert plan.count() == (6**20 - center) // 2
    assert plan.explain()["method"] == "periodic-sum"


def boxes():
    for m in range(9):
        for n in range(10):
            f = Counter(
                sum(x) - m * (m - 1) // 2 for x in combinations(range(m + n), m)
            )
            running = 0
            for k in range(-1, m * n + 2):
                running += f[k]
                assert count_box_le(m, n, k) == running
    # Cross both dispatch thresholds and exercise numerator subtraction,
    # fallback to periodic storage, and reflection around the midpoint.
    for m, n in [(4, 300), (8, 450), (12, 100), (11, 801), (8, 10**9)]:
        plan = compile_sum([range(m + n)] * m, order="strict")
        for k in (0, 1, 127, 128, 129, n + 2, m * n // 2, m * n - 2):
            expected = plan.count_le(plan.minimum + k)
            assert count_box_le(m, n, k) == count_box_le(n, m, k) == expected
    assert count_box_le(10**12, 10**15, 3, budget=12) == 7
    assert count_box_le(200, 10**8, 200 * 10**8 - 4) == comb(200 + 10**8, 200) - 7
    for args in [(-1, 2, 3, 10), (1, -2, 3, 10), (1, 2, 0, 0)]:
        try:
            count_box_le(*args[:3], budget=args[3])
        except ValueError:
            pass
        else:
            raise AssertionError(args)
    for m, n, k in [(10**12, 10**15, 3), (12, 10**6, 1000), (30, 31, 930)]:
        try:
            count_box_le(m, n, k, budget=11)
        except BudgetError:
            pass
        else:
            raise AssertionError("missing box budget guard")


def main():
    boxes()
    rng = Random(107)
    for _ in range(130):
        ds = []
        for _ in range(rng.randint(1, 5)):
            lo = rng.randrange(-5, 6)
            step = rng.choice([-3, -2, -1, 1, 2, 4])
            ds.append(range(lo, lo + step * rng.randint(1, 5), step))
        check(ds)
    for n in range(1, 11):
        for m in range(1, min(6, n) + 1):
            for order in ("strict", "weak"):
                check([range(7, 7 - 3 * n, -3)] * m, order)
    for bad in ([], [range(0)], [[0, 2]]):
        try:
            compile_sum(bad)
        except ValueError:
            pass
        else:
            raise AssertionError(bad)
    try:
        compile_sum([range(0, 10**7, 101), range(0, 10**7, 103)], budget=500)
    except BudgetError:
        pass
    else:
        raise AssertionError("missing budget guard")
    p = compile_sum([range(10**9 + 8)] * 8, order="strict")
    assert p.total == comb(10**9 + 8, 8) and p.period == 840
    assert p.count_eq(p.minimum) == p.count_eq(p.maximum) == 1
    assert compile_sum([range(40)] * 20, order="strict").method == "prefix-sum"
    try:
        import numpy  # noqa: F401
    except ImportError:
        pass
    else:
        weights = tuple(range(1, 9))
        assert _table(weights, 840, True) == _table_python(weights, 840)
    automatic()
    print("Bounded-sum checks passed")


if __name__ == "__main__":
    main()
