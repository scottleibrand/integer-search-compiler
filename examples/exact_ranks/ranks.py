"""Exact tie-free Mann-Whitney counts. Standard library plus finite."""

from fractions import Fraction
from math import comb
from operator import index

from finite import compile_sum, count_box_le


def distribution(m, n):
    m, n = sorted((index(m), index(n)))
    if m < 1:
        raise ValueError("need two nonempty samples")
    return compile_sum([range(m + n)] * m, order="strict")


def probability(plan, u, alternative="two-sided"):
    """Inclusive tail. u is the number of pairs with x > y, with no ties."""
    u = index(u)
    span = plan.maximum - plan.minimum
    if not 0 <= u <= span:
        raise ValueError("U outside support")
    if alternative == "two-sided":
        value = 2 * plan.count_le(plan.minimum + min(u, span - u))
    elif alternative == "less":
        value = plan.count_le(plan.minimum + u)
    elif alternative == "greater":
        value = plan.count_le(plan.minimum + span - u)
    else:
        raise ValueError("unknown alternative")
    return Fraction(min(value, plan.total), plan.total)


def two_sided(m, n, u):
    """One exact tie-free two-sided probability from a known U statistic."""
    m, n, u = index(m), index(n), index(u)
    if m < 1 or n < 1 or not 0 <= u <= m * n:
        raise ValueError("need positive sample sizes and U in support")
    tail = count_box_le(m, n, min(u, m * n - u))
    total = comb(m + n, m)
    return Fraction(min(2 * tail, total), total)


def critical(plan, alpha):
    """Largest lower-tail U significant in a two-sided test, or -1."""
    if not 0 < alpha < 1:
        raise ValueError("alpha outside (0,1)")
    l, r = -1, (plan.maximum - plan.minimum) // 2 + 1
    while r - l > 1:
        k = (l + r) // 2
        if probability(plan, k) <= alpha:
            l = k
        else:
            r = k
    return l


def test(x, y, alternative="two-sided"):
    """One pair of finite, tie-free float64 samples. Requires NumPy."""
    import numpy as np

    x, y = np.asarray(x), np.asarray(y)
    if any(z.ndim != 1 or z.dtype != np.float64 for z in (x, y)):
        raise ValueError("expected 1-D float64 samples")
    a = np.concatenate((x, y))
    if not np.isfinite(a).all():
        raise ValueError("non-finite observation")
    order = a.argsort()
    sorted_a = a[order]
    if np.any(sorted_a[1:] == sorted_a[:-1]):
        raise ValueError("ties require another null distribution")
    m = len(x)
    u = sum(map(int, np.flatnonzero(order < m))) - m * (m - 1) // 2
    return u, probability(distribution(m, len(y)), u, alternative)
