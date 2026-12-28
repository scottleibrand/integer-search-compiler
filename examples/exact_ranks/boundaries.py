"""Compute two-sided 1% cutoffs and check both sides by coefficient halving."""

import csv
import sys
from collections import defaultdict
from fractions import Fraction
from math import comb

from ranks import critical, distribution, probability


def multiply(a, b, cap):
    c = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items():
            if i + j <= cap:
                c[i + j] += x * y
    return {k: v for k, v in c.items() if v}


def verify(m, n, u):
    # Independent Bostan-Mori extraction from the Gaussian binomial
    # divided by (1-z). No residue table or interpolation.
    if u < 0:
        return 0
    a, b = {0: 1}, {0: 1, 1: -1}
    for j in range(1, m + 1):
        a = multiply(a, {0: 1, n + j: -1}, u)
        b = multiply(b, {0: 1, j: -1}, u)
    while u:
        flip = {k: (-v if k % 2 else v) for k, v in b.items()}
        a = {k // 2: v for k, v in multiply(a, flip, u).items() if k % 2 == u % 2}
        b = {k // 2: v for k, v in multiply(b, flip, u).items() if k % 2 == 0}
        u //= 2
    assert b[0] == 1
    return a.get(0, 0)


def main():
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        [
            "m",
            "n",
            "alpha",
            "last_U",
            "tail_count",
            "next_tail_count",
            "total_labelings",
        ]
    )
    for n in [17000, 10**6, 10**9]:
        for m in range(2, 9):
            p = distribution(m, n)
            alpha = Fraction(1, 100)
            k = critical(p, alpha)
            a = verify(m, n, k)
            b = verify(m, n, k + 1)
            total = comb(m + n, m)
            assert 200 * a <= total < 200 * b
            assert probability(p, k) == Fraction(2 * a, total)
            assert probability(p, k + 1) == Fraction(2 * b, total)
            writer.writerow((m, n, alpha, k, a, b, total))


if __name__ == "__main__":
    main()
