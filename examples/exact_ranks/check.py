"""No SciPy needed. Check both algorithms against exact subset enumeration."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from boundaries import verify
from ranks import distribution, probability, two_sided


def run():
    for m in range(1, 9):
        for n in range(1, 10):
            f = Counter(
                sum(a) - m * (m - 1) // 2 for a in combinations(range(m + n), m)
            )
            p = distribution(m, n)
            assert p.total == comb(m + n, m)
            s = 0
            for u in range(m * n + 1):
                s += f[u]
                less = Fraction(s, p.total)
                greater = Fraction(p.total - s + f[u], p.total)
                assert verify(m, n, u) == s
                assert probability(p, u, "less") == less
                assert probability(p, u, "greater") == greater
                assert probability(p, u) == min(1, 2 * min(less, greater))
                assert two_sided(m, n, u) == probability(p, u)
    print("Exact tails agree for all U on 72 small shapes")


if __name__ == "__main__":
    run()
