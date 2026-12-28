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

For a verified periodic implementation of exact rank counts and critical
values see the [Lean rank API](../examples/shift/README.md). That separate
implementation proves its interpolation and finite-support corrections.
The Python periodic implementation below is still tested independently.

## A single ordered-sum query

`count_box_le(m, n, k)` counts partitions of size at most k inside an m by n rectangle. This is also the number of m-element subsets of `range(m+n)` with sum at most k + m(m−1)/2. Write X at each selected position, Y elsewhere. The number of Ys before each X is its zero-based position minus the number of earlier Xs. Summing gives the excess above the minimum. For a nondecreasing tuple of m values from 0 through n, use its sum directly as k.

~~~python
from finite import count_box_le
assert count_box_le(3, 21, 0) == 1
assert count_box_le(10**12, 10**15, 3, budget=12) == 7
~~~

When only the lower tail is needed a full plan can be wasteful or exceed the budget. Let F(i,j) count words with i Xs, n Ys and at most j pairs Y before X. Start with a row of ones and treat entries left of zero as zero. The next row is determined by

~~~text
F(i,j) = F(i−1,j) + F(i,j−i) − F(i−1,j−n−i).
~~~

Compute left to right. Before j reaches n+i the shifted subtraction vanishes. When i exceeds k, every entry through k stays unchanged. Transpose the rectangle to put the shorter dimension first. A prefix uses at most two rows of k+1 integers and O((k+1) min(m,n,k)) arithmetic operations. The second example only needs three rows of updates on four entries. It never computes the enormous total number of words.

For an upper-tail query the compiler subtracts the prefix at mn−k−1 from the total. For the resulting lower tail the planner tries a budgeted prefix through k=128, then compares prefix length against period storage. It retains the reusable compiler's periodic method for large cutoffs with a small period. The dispatch threshold is a heuristic. The cell limits do not bound the bit cost of large integers. Upper tails and probabilities may still require a large binomial coefficient. Use `compile_sum` for repeated queries over the same support.

[RankTail.lean](RankTail.lean) proves the recurrence, transposition and truncation against enumeration of all label-word scores for arbitrary natural dimensions and cutoffs (`RankTail.certified`). It also proves the reflected calculation from the total number of words (`RankTail.upper`). Lean 4.35 with Std reports only propext, Classical.choice and Quot.sound. Run `lean -DwarningAsError=true finite/RankTail.lean` from the repository root. The proof covers the mathematical algorithm. Python indexing, dispatch, the periodic method, library binomial computation and statistical assumptions are outside its scope.

## Shared rank queries

`rank_batch` evaluates triples (m, n, k) for inclusive counts and quadruples
(m, n, stop, allowed) for the first score below stop whose count strictly
exceeds allowed. No hit returns stop. Inputs are integer indices. Use positive
sample sizes and untied ranks for the Mann–Whitney interpretation.

~~~python
from math import comb
from finite import rank_batch

queries = [(8, 17000, 33094), (8, 17001, 34005, comb(17009, 8)//200)]
report = {}
assert rank_batch(queries, native=True, report=report) == [866681278810258498930047347, 33097]
assert report == dict(builds=1, users=2, corrections=2, independent=0)
~~~

The default uses independent integer calculations. With `native=True`
the [planner](rank_queries.py) normalizes axis order and groups compatible
requests. Let m ≤ n and let k be the largest score the request might read.
It considers 3 ≤ m ≤ 128, max(17,m) ≤ k < 100,000, 2k ≤ mn and
m(k+1) within the budget. Through 2n+2 a single row with the cap removed
works across different n. Larger scores require matching dimensions.
`corrections` counts requests whose range extends past n in a group
with the cap removed. Any individual probe through n needs no correction.

The row must fit the compiler's unsigned 128-bit mass bound. Singletons,
larger masses and out-of-range inputs use the existing scalar planner,
including its budget errors. The [proof and benchmark](../examples/sharing/README.md)
separate the mathematical guarantees from the tested C++ implementation.
