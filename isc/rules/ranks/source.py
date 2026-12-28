from itertools import combinations


def rank_tail(m: int, n: int, k: int):
    return sum(1 for s in combinations(range(m + n), m)
               if sum(s) - m * (m - 1) // 2 <= k)


def rank_loop(m: int, n: int, k: int):
    count = 0
    for s in combinations(range(m + n), m):
        if sum(s) - m * (m - 1) // 2 <= k:
            count += 1
    return count
