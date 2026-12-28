"""Compile cumulative counts for sums over arithmetic progressions.

A small denominator gives a polynomial in the quotient for each residue.
Large bounds occur only in shifts of that polynomial.
"""

import sys
from dataclasses import dataclass
from functools import lru_cache
from itertools import accumulate
from math import comb, factorial, gcd, lcm, prod
from operator import index

from .frontend import BudgetError


def _table_python(weights, period):
    size = period * (len(weights) + 1)
    row = [1] * period + [0] * (size - period)
    for w in weights:
        for r in range(w):
            row[r::w] = accumulate(row[r::w])
        row[period:] = [a - b for a, b in zip(row[period:], row)]
    return tuple(row)


@lru_cache(maxsize=16)
def _table(weights, period, vector):
    # Coefficients of (1+...+z^(P-1)) prod_w (1+z^w+...+z^(P-w)).
    # One term of the leading all-ones factor is forced by the other
    # choices. Thus no coefficient exceeds prod(P/w). If NumPy is already
    # loaded we may compute modulo 2^64 when the final result fits.
    if vector:
        import numpy as np

        a = np.zeros(period * (len(weights) + 1), dtype=np.uint64)
        a[:period] = 1
        for w in weights:
            np.cumsum(a.reshape(-1, w), axis=0, out=a.reshape(-1, w))
            a[period:] -= a[:-period]
        return tuple(a.tolist())
    return _table_python(weights, period)


@dataclass(frozen=True)
class SumPlan:
    minimum: int
    maximum: int
    total: int
    stride: int
    period: int
    shifts: tuple
    degree: int
    table: object
    arithmetic: object = None

    @property
    def method(self):
        if self.arithmetic:
            return "native-prefix"
        return "periodic-sum" if self.period else "prefix-sum"

    def count_le(self, cap):
        """Number of assignments with sum at most cap, including equality."""
        cap = index(cap)
        if cap < self.minimum:
            return 0
        if cap >= self.maximum:
            return self.total
        # Reflection in the midpoint preserves multiplicity, including for
        # ordered assignments (reflect, then reverse their coordinates).
        other = self.minimum + self.maximum - cap - 1
        if other < cap:
            return self.total - self.count_le(other)
        k = (cap - self.minimum) // self.stride
        if not self.period:
            return self.table[k]
        count = 0
        for offset, sign in self.shifts:
            if offset > k:
                break
            q, r = divmod(k - offset, self.period)
            d = self.degree
            if self.period == 1:
                count += sign * comb(q + d, d)
                continue
            count += sign * sum(
                self.table[r + j * self.period] * comb(q - j + d, d)
                for j in range(min(q, d) + 1)
            )
        return count

    def count_eq(self, value):
        value = index(value)
        return self.count_le(value) - self.count_le(value - 1)


def _bounded_period(weights, cells):
    degree = len(weights)
    period = 1
    for w in weights:
        period = lcm(period, w)
        if period * (degree + 1) > cells:
            break
    return period


def _compile(lo, hi, total, stride, weights, widths, budget, native=False, point=None):
    if native:
        from .word import _prefix
        try:
            table, arithmetic = _prefix((hi-lo)//stride, total, point,
                                       tuple(zip(weights,widths,strict=True)),
                                       budget, wide=native=="wide")
            return SumPlan(lo, hi, total, stride, 0, (), len(weights), table, arithmetic)
        except (BudgetError, OverflowError):
            # Existing short periodic formula or arbitrary-precision prefix.
            pass
    last = (hi - lo) // (2 * stride)
    weights = tuple(sorted(weights))
    widths = tuple(widths)
    degree = len(weights)
    cells = min(budget, 100_000)
    period = _bounded_period(weights, cells)
    period_cells = period * (degree + 1)
    if last + 1 < period_cells and last + 1 <= cells and degree * (last + 1) <= budget:
        # A small support is cheaper to tabulate. Each factor multiplies
        # by (1-z^width)/(1-z^weight), truncated at the midpoint.
        row = [1] * (last + 1)
        for w, width in zip(weights, widths):
            for j in range(w, last + 1):
                row[j] += row[j - w]
            for j in range(last, width - 1, -1):
                row[j] -= row[j - width]
        return SumPlan(lo, hi, total, stride, 0, (), degree, tuple(row))
    if period_cells > cells or (period != 1 and degree * period_cells > budget):
        raise BudgetError("period table too large")
    # Multiply the numerator factors. Large shifts first, dropping terms
    # beyond the largest degree the reflected evaluator can ever request.
    if widths and min(widths) == max(widths):
        # Repeated factors (fair dice, equal capacities) form one binomial.
        shifts = {0: 1}
        for j in range(1, min(degree, last // widths[0]) + 1):
            shifts[j * widths[0]] = -shifts[(j - 1) * widths[0]] * (degree + 1 - j) // j
    else:
        shifts = {0: 1}
        left = budget
        for step in sorted(widths, reverse=True):
            if step > last:
                continue
            left -= len(shifts)
            if left < 0:
                raise BudgetError("sparse numerator too large")
            for v, c in tuple(shifts.items()):
                if v + step <= last:
                    value = shifts.get(v + step, 0) - c
                    if value:
                        shifts[v + step] = value
                    else:
                        shifts.pop(v + step, None)
    vector = (
        period != 1
        and period_cells >= 128
        and sys.modules.get("numpy") is not None
        and prod(period // w for w in weights) < 2**64
    )
    table = (1,) if period == 1 else _table(weights, period, vector)
    return SumPlan(
        lo,
        hi,
        total,
        stride,
        period,
        tuple(sorted(shifts.items())),
        len(weights),
        table,
    )


def compile_sum(domains, *, order="free", budget=2_000_000, native=False):
    """Compile a reusable exact count for range domains, without expanding them.

    'free' sums independent choices. 'strict' and 'weak' require identical
    ranges and sum increasing or nondecreasing tuples, respectively.
    native=True requests a checked CPU prefix plan. Use "wide" for
    the 128-bit control. Unsupported ranges retain the original planner.
    """
    if type(budget) is not int or budget < 1:
        raise ValueError("invalid cell budget")
    if type(native) is not bool and native != "wide":
        raise ValueError("expected native=False, True or 'wide'")
    if order not in ("free", "strict", "weak"):
        raise ValueError("order must be free, strict or weak")
    ds = tuple(domains)
    if not ds or not all(type(d) is range and d for d in ds):
        raise ValueError("expected nonempty range domains")
    if len(ds) > budget:
        raise BudgetError("too many domains")
    starts = [min(d[0], d[-1]) for d in ds]
    lo = sum(starts)
    hi = sum(max(d[0], d[-1]) for d in ds)
    if order == "free":
        active = [d for d in ds if len(d) > 1]
        stride = gcd(*(abs(d.step) for d in active)) or 1
        weights = [abs(d.step) // stride for d in active]
        widths = [w * len(d) for w, d in zip(weights, active)]
        total = prod(map(len, ds))
        return _compile(lo, hi, total, stride, weights, widths, budget,
                        native, total // max(map(len, ds)) if native else None)
    if any(d != ds[0] for d in ds):
        raise ValueError("ordered sums need identical ranges")
    m, n = len(ds), len(ds[0])
    stride = abs(ds[0].step)
    if order == "strict":
        if m > n:
            raise ValueError("too few values for a strict ordering")
        delta = stride * m * (m - 1) // 2
        lo += delta
        hi -= delta
        n -= m
    else:
        n -= 1
    # Subtract the compulsory staircase. The remaining sorted offsets
    # are partitions in an m by n box, with the Gaussian binomial series.
    m, n = sorted((m, n))
    total = comb(m+n,m)
    return _compile(lo, hi, total, stride, range(1,m+1), range(n+1,n+m+1),
                    budget, native, total // (n+1) if m else 1)


def _box_prefix(m, n, k):
    # Entry j after row i counts words with i Xs and n Ys with at most
    # j pairs Y before X. No row i > k can change this prefix.
    row = [1] * (k + 1)
    for i in range(1, min(m, k) + 1):
        shift = n + i
        # Most short tails never need a shifted subtraction.
        if shift > k:
            for j in range(i, k + 1):
                row[j] += row[j - i]
        else:
            prev = row
            row = prev.copy()
            for j in range(i, shift):
                row[j] += row[j - i]
            for j in range(shift, k + 1):
                row[j] += row[j - i] - prev[j - shift]
    return row[k]


def count_box_le(m, n, k, *, budget=2_000_000, native=False):
    """Count partitions of size <= k inside an m by n rectangle.

    Equivalently, count increasing selections of m ranks from range(m+n)
    with sum <= k + m*(m-1)//2. This one-shot query can stop at k even
    when compiling the whole support with compile_sum would exceed budget.
    native=True enables direct small formulas and the checked CPU prefix path.
    """
    m, n, k = index(m), index(n), index(k)
    if type(native) is not bool and native != "wide":
        raise ValueError("expected native=False, True or 'wide'")
    if m < 0 or n < 0:
        raise ValueError("negative box dimension")
    if type(budget) is not int or budget < 1:
        raise ValueError("invalid cell budget")
    if k < 0:
        return 0
    if m > n:
        m, n = n, m
    if not m or not k:
        return 1
    span = m * n
    other = span - k - 1
    if other < k:
        if m > budget:
            raise BudgetError("total exceeds dimension budget")
        complement = count_box_le(m, n, other, budget=budget, native=native)
        return comb(m + n, m) - complement

    if native is True:
        # Direct count of lattice points a<=b, a+b<=k<=n.
        if m == 1:
            return k+1
        if m == 2:
            return (k//2+1)*((k+1)//2+1)
        if k <= 16 and min(m,k)*(k+1) <= budget:
            return _box_prefix(m,n,k)
        # Keep the existing short periodic path for long, low-period tails.
        if m <= 10:
            period_cells = (m+1)*lcm(*range(1,m+1))
            if m <= 8 and k > 10*period_cells:
                native = False
            elif (n > k >= max(129, period_cells) and m*period_cells <= budget
                  and comb(m+n,m) >= 2**128):
                # Clipping can newly admit a linear prefix even when the
                # previous planner chose a smaller, reusable period table.
                native = False

    # RankTail.clipBoth: dimensions beyond the cutoff can have no effect
    # on this prefix. Keep the original dimensions for reflection above
    # and for any fallback. Select word width using the clipped mass.
    rows, cols = min(m,k), min(n,k)
    if (native and rows <= 128 and rows*(k+1) <= budget and k < 100_000
            and 2*k <= rows*cols):
        from .word import _prefix
        total = comb(rows+cols,rows)
        point = total//(cols+1)
        if point >= 2**64 and native is True:
            # Only this prefix will be observed. Remove rows! permutations of
            # the strictly increasing positions, then ignore the upper cap.
            point = min(point,comb(k+rows*(rows-1)//2+rows-1,rows-1)//factorial(rows))
        try:
            return _prefix(rows*cols,total,point,tuple((i,cols+i) for i in range(1,rows+1)),
                          budget,wide=native=="wide",query=k)[0]
        except (BudgetError,OverflowError):
            pass

    # A single short query needs no plan, numerator shifts or binomial
    # total. For longer queries compare prefix length to period storage.
    cells = min(budget, 100_000)
    fits = k < cells and min(m, k) * (k + 1) <= budget
    if fits and k <= 128:
        return _box_prefix(m, n, k)
    if m > cells:
        if fits:
            return _box_prefix(m, n, k)
        raise BudgetError("no affordable box prefix or period")
    weights = range(1, m + 1)
    size = (m + 1) * _bounded_period(weights, cells)
    if fits and (k + 1 <= size or m * size > budget):
        return _box_prefix(m, n, k)
    if size > cells or m * size > budget:
        raise BudgetError("no affordable box prefix or period")
    plan = _compile(
        0, span, comb(m + n, m), 1, weights, range(n + 1, n + m + 1), budget
    )
    return plan.count_le(k)


def count_progressions(rule, sizes, budget):
    """Detect a single additive limit with independent affine value tables."""
    if any(len(term.axes) > 1 for term in rule.terms):
        return None
    offset = 0
    steps = [0] * len(sizes)
    for term in rule.terms:
        v = term.values
        offset += v[0]
        if len(v) > 1:
            delta = v[1] - v[0]
            if any(x != v[0] + delta * j for j, x in enumerate(v)):
                return None
            steps[term.axes[0]] += delta
    ds = [range(0, n * s, s) for n, s in zip(sizes, steps) if s]
    factor = prod(n for n, s in zip(sizes, steps) if not s)
    if not ds:
        return factor * int(offset <= rule.cap), 1
    try:
        plan = compile_sum(ds, budget=budget)
    except BudgetError:
        return None
    return factor * plan.count_le(rule.cap - offset), plan.period
