from itertools import combinations


def first_excess(m: int, n: int, stop: int, budget: int):
    for k in range(stop):
        if sum(1 for s in combinations(range(m + n), m)
               if sum(s) - m * (m - 1) // 2 <= k) > budget:
            return k
    return stop
