"""Alternate spelling of the rank decision to test recognition."""
from itertools import combinations


def exceed(m, n, stop, allowed):
    for cutoff in range(0, stop, 1):
        if allowed < sum([1 for labels in combinations(range(n + m), m)
                          if cutoff >= sum(labels) - m * (m-1) // 2]):
            return cutoff
    return stop
