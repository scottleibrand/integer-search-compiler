"""Compare the actual ASV statistics code with exact rank counts on no-tie examples."""

import csv
import hashlib
import importlib.util
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from statistics import median
from time import perf_counter_ns as timer

from ranks import distribution, probability, two_sided

from finite.sums import _table

DIGEST = "d3915b983cafc51ec620695e8137858f207211cfc10af0cb27c5f66a11c5f5fc"
ALPHA = Fraction(1, 500)


def load(path):
    if hashlib.sha256(Path(path).read_bytes()).hexdigest() != DIGEST:
        raise ValueError("need the pinned ASV _stats.py")
    spec = importlib.util.spec_from_file_location("asv_stats", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def samples(m, n, k):
    q, r = divmod(k, m)
    x = [float(1 + i + q + (i >= m - r)) for i in range(m)]
    y = sorted(set(map(float, range(1, m + n + 1))) - set(x))
    return x, y


def prefix(m, n, k):
    # A dependency-free exact control for the lower half.
    row = [1] * (k + 1)
    for i in range(1, m + 1):
        for j in range(k, n + i - 1, -1):
            row[j] -= row[j - n - i]
        for j in range(i, k + 1):
            row[j] += row[j - i]
    return Fraction(2 * row[k], math.comb(m + n, m))


def bench(asv, m, n):
    k = m * n // 5
    x, y = samples(m, n, k)

    def direct():
        u, ties = asv.mann_whitney_u_u(x, y)
        assert ties == 0
        return prefix(m, n, u)

    def compiled():
        u, ties = asv.mann_whitney_u_u(x, y)
        assert ties == 0
        return probability(distribution(m, n), u)

    def one_shot():
        u, ties = asv.mann_whitney_u_u(x, y)
        assert ties == 0
        return two_sided(m, n, u)

    def auto():
        return asv.mann_whitney_u(x, y)[1]

    def exact():
        return asv.mann_whitney_u(x, y, "exact")[1]

    reference = prefix(m, n, k)
    ns = {}
    # Balance which method runs just after the much larger ASV memo.
    fns = [direct, compiled, one_shot, auto, exact]
    for r in range(5 * len(fns)):
        i = r % len(fns)
        order = fns[i:] + fns[:i]
        for f in order[:: 1 if (r // len(fns)) % 2 else -1]:
            asv._mann_whitney_u_memo.clear()
            _table.cache_clear()
            start = timer()
            val = f()
            ns.setdefault(f.__name__, []).append(timer() - start)
            if f == exact or (f == auto and n <= 20):
                assert math.isclose(val, float(reference), abs_tol=1e-12)
            if f in (direct, compiled, one_shot):
                assert val == reference
    print(
        json.dumps(
            {
                "m": m,
                "n": n,
                "k": k,
                "ns": ns,
                "median_us": {k: median(v) / 1000 for k, v in ns.items()},
            }
        ),
        flush=True,
    )


def last_true(end, predicate):
    lo, hi = -1, end + 1
    while hi - lo > 1:
        k = (lo + hi) // 2
        if predicate(k):
            lo = k
        else:
            hi = k
    return lo


def sweep(asv, dest):
    # Evaluate both decisions at the cutoff and immediately past it.
    with open(dest, "w", newline="") as file:
        write = csv.writer(file, lineterminator="\n").writerow
        write(
            [
                "m",
                "n",
                "auto_last_U",
                "exact_last_U",
                "disagree_labelings",
                "total_labelings",
            ]
        )
        for m in range(2, 9):
            for n in range(21, 251):
                plan = distribution(m, n)
                if Fraction(1, plan.total) >= ALPHA:
                    continue  # ASV may use its CI fallback here
                sd = math.sqrt(m * n * (m + n + 1) / 12)

                def normal(k, m=m, n=n, sd=sd):
                    return math.erfc((m * n / 2 - k) / (math.sqrt(2) * sd)) < float(
                        ALPHA
                    )

                end = m * n // 2
                auto = last_true(end, normal)
                exact = last_true(
                    end, lambda k, plan=plan: probability(plan, k) < ALPHA
                )
                for k in {auto, auto + 1, exact, exact + 1}:
                    if k < 0:
                        continue
                    a, b = samples(m, n, k)
                    assert asv.is_different(a, b, {}, {}) == (k <= auto)
                    assert prefix(m, n, k) == probability(plan, k) == two_sided(m, n, k)
                a, b = sorted((auto, exact))
                count = 2 * (
                    plan.count_le(plan.minimum + b) - plan.count_le(plan.minimum + a)
                )
                write([m, n, auto, exact, count, plan.total])


if __name__ == "__main__":
    asv = load(sys.argv[1])
    for n in (20, 21, 100):
        x = [0.98, 1.0, 1.02]
        y = [2 + j / 100 for j in range(n)]
        print(
            json.dumps(
                {
                    "n": n,
                    "asv": asv.mann_whitney_u(x, y)[1],
                    "flag": asv.is_different(x, y, {}, {}),
                    "exact": str(probability(distribution(3, n), 0)),
                }
            )
        )
    for m, n in ((3, 20), (3, 21), (5, 64), (8, 64)):
        bench(asv, m, n)
    sweep(asv, sys.argv[2])
