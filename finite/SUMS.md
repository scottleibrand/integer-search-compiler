# Exact counts for sums over ranges

Use [Integer Search Compiler](https://github.com/scottleibrand/integer-search-compiler) to count assignments below a threshold or with a specified total. A range can have billions of values. These counts keep full Python integer precision.

~~~python
from finite import compile_sum

# Select eight distinct positions out of a billion and eight.
p = compile_sum([range(1_000_000_008)] * 8, order="strict")
print(p.total, p.minimum, p.maximum)
print(p.count_le(p.minimum + 1_947_336_735))
print(p.method, p.period, len(p.table))  # periodic-sum 840 7560

# Independent, possibly different, progressions.
s = compile_sum([range(1, 7), range(2, 21, 2), range(9, -1, -1)])
print(s.count_eq(17), s.count_le(17))
~~~

Each domain must be a nonempty Python range with length representable by len(). Free choices are independent. For identical ranges, order="strict" selects strictly increasing tuples and order="weak" selects nondecreasing tuples. In both cases each sorted tuple has weight one. The strict case requires at least as many values as coordinates. Descending ranges have the same sum counts as their reversals.

For existing finite programs, count() and exists() automatically try the new method when there is one additive limit, no other gates and no previously materialized masks. It checks that each individual term is constant or a one-axis arithmetic progression, combining repeated axes and retaining multiplicities. Other cases fall back to the existing methods. Use compile_sum directly for very large domains because compile_search first materializes its local tables.

~~~python
from finite import compile_search

def affordable(x):
    return sum(x[i] for i in range(40)) <= 120

search = compile_search([range(1, 7)] * 40, where=affordable)
print(search.count(), search.explain()["method"])
~~~

## How the plan works

After removing offsets and a common stride, let z mark the total. An independent range of length n and step w contributes the factor (1 − z^(nw))/(1 − z^w). For a strictly increasing choice of m ranks from m+n consecutive integers, subtract the minimum staircase. For a nondecreasing choice from 0 through n no staircase is needed. In either case the remaining totals count partitions inside an m by n rectangle. Their [Gaussian binomial](https://mathworld.wolfram.com/q-BinomialCoefficient.html) has factors (1 − z^(n+i))/(1 − z^i) for i from 1 through m. One can also obtain the identity by splitting subsets on whether they contain the largest rank. The planner transposes the rectangle when this shortens the product.

Divide by another (1 − z) for cumulative counts. Reflection suffices for queries above the midpoint. For a short support the compiler builds just the lower half by prefix sums and shifted subtractions. Otherwise it collects equal shifts and signs in the numerator and discards shifts above the midpoint. Repeated identical factors use binomial coefficients directly.

For denominator steps w₁ through w_d let P be their least common multiple. Replace each 1/(1 − z^w) by (1 + z^w + … + z^(P−w))/(1 − z^P), including the cumulative factor at step 1. The resulting numerator table T has fewer than (d+1)P degrees. The remaining denominator is (1 − z^P)^(d+1). For k = qP + r the contribution before the large shifts is

~~~text
sum(T[r + jP] * binom(q − j + d, d), j = 0 … min(q,d)).
~~~

This is the standard generating-function approach to restricted partitions. The implementation specializes it to the request, bounds the work, and shares the table across plans with the same denominator. If NumPy is already loaded, a table that fits unsigned 64-bit entries can use modular cumulative sums. Each coefficient is bounded by the product of P/w for the original d factors, because the last choice in the cumulative factor is uniquely determined. Otherwise all operations use Python integers. Final products, sums and differences always use Python integers.

The default two-million-unit budget limits planning work and the intermediate tables have a 100,000-cell ceiling. Coprime steps or many distinct widths can exhaust the budget. The explicit API raises BudgetError in that case. These plans count outcomes only. They do not generate sorted witnesses or replace optimization, GPU or arbitrary constraint solvers.

[Implementation](sums.py) · [Tests](../sums_test.py) · [Exact rank tests](../examples/exact_ranks/) · [Dice thresholds](../examples/dice/)
