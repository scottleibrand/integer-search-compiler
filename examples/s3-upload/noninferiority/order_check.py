"""Exploratory randomization check under a sharp 97% throughput multiplier.

Condition on the workload sequence. Swap which slot got the patch within pairs
while keeping the planned number of patch-first assignments in each case.
Use integer microseconds and rational comparisons, including exact ties.
"""
import csv
import sys
from bisect import bisect_left
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from pathlib import Path

from analyze import CASES, validate


def subsets(values, k):
    for subset in combinations(values, k):
        yield prod(subset, start=Fraction(1))


def upper_tail(factors, observed):
    """Count balanced subsets whose product reaches the observed product."""
    half = len(factors) // 2
    if not len(observed) == half or len(factors) != 2 * half:
        raise ValueError("unbalanced assignment")
    threshold = prod(factors[i] for i in observed)
    count = 0
    for k in range(half + 1):
        right = sorted(subsets(factors[half:], half - k))
        for left in subsets(factors[:half], k):
            count += len(right) - bisect_left(right, threshold / left)
    return count, comb(2 * half, half)


def check(rows):
    validate(rows)
    print("input_mib,at_least_observed,assignments,one_sided_p")
    for _, _, size, *_ in CASES:
        case = [r for r in rows if int(r["input_mib"]) == size]
        factors, observed = [], []
        for a, b in zip(case[::2], case[1::2], strict=True):
            # Equal bytes. Divide the throughput of the treated slot by .97
            # to recover its hypothetical baseline under the sharp null.
            f = Fraction(int(b["micros"]), int(a["micros"]))
            if a["variant"] == "final":
                observed.append(len(factors))
                f *= Fraction(100, 97)
            else:
                f *= Fraction(97, 100)
            factors.append(f)
        count, total = upper_tail(factors, observed)
        print(f"{size},{count},{total},{count/total:.9g}")


if __name__ == "__main__":
    with Path(sys.argv[1]).open(newline="") as src:
        check(list(csv.DictReader(src)))
