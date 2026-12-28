"""Reference functions an agent might find in an existing project."""
from itertools import combinations


def cost(periods, unit, fee):
    revenue = 0
    for day in range(periods):
        revenue += unit * day + fee
    return revenue


def crossing(limit, slope, offset, target):
    for month in range(limit):
        if slope * month + offset >= target:
            return month
    return limit


def feasible(left, right, budget):
    return sum(1 for x in left for y in right if x + y <= budget)


def ranks(m, n, score):
    return sum(1 for selected in combinations(range(m + n), m)
               if sum(selected) - m * (m - 1) // 2 <= score)
