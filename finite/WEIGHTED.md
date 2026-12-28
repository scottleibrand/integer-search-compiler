# Weighted vector counts for adjacent targets

Count nonnegative integer vectors with a specified weighted sum. Every position is a separate coordinate, including equal weights. Negative targets have zero solutions. Positive integer weights are required. An empty sequence has one solution at zero.

~~~python
from finite import weighted_counts
plan = {}
counts = weighted_counts([7, 11, 13, 17, 19], [1000000, 999999, 1000000],
                         native=True, report=plan)
assert counts == [128887367307501225, 128886851776075469, 128887367307501225]
assert plan['windows'] == 1 and plan['width'] == 67
assert weighted_counts([2, 2], [3, 4, 6]) == [0, 3, 4]
~~~

The [planner](weighted.py) removes unusable weights, divides through by the common divisor and restores request order and duplicates. It compares small dense tables, the [periodic sum method](SUMS.md) and binary windows. The least common multiple can be too large to store even when the sum of weights is small. Native execution is opt-in. For groups averaging at least four distinct requests per affordable native window, the planner favors reuse over period lookup. This is a heuristic. Benchmark against retaining a dense table when serving a steady stream of requests.

## The recurrence

Let F(t) count vectors of weight t, with F(t) zero on negative indices. Splitting each coordinate into twice a nonnegative integer plus a bit gives

~~~text
F(t) = sum over subsets S of G(t − sum of weights indexed by S)
G(j) = F(j/2) for even j, and 0 for odd j.
~~~

The implementation never lists the subsets. Interleave zeros in a row of counts. For every weight w, add a copy of the array shifted by w, proceeding from high to low. This multiplies the generating series by the product of the factors (1 + x^w).

Let D be the sum of the weights. A row ending at t contains D consecutive values starting at t−D+1. The row ending at 2t+b for a bit b needs only that row. Each requested index can shift down at most D positions, and the extra boundary index is odd. Start at t=0 and read the bits of the target from most significant to least. A completed row answers all targets from t−D+1 through t. The planner starts at the largest uncovered target and repeats until all requested values are available.

Work is at most 2D times the number of weights times the sum of bit lengths of the selected endpoints, in array operations. The default budget is two million such operations for the window path. Python integers may cost more as counts grow. A failed budget check raises `BudgetError`. Use this API for positive weights without additional bounds or predicates.

[Lean](Weighted.lean) connects enumeration by first coordinate to the parity identity, proves locality and the initial and successor windows, and bounds entries by 2^(number of weights × bits processed). The CPU backend selects unsigned 64 or 128 bits only when the exponent is strictly smaller than that width and the endpoint fits 64 bits. It uses Python integers outside those bounds. The planner, FFI, storage and machine code rely on tests. The proof is a counting model and does not verify Sage internals.

[Tests](../weighted_test.py) · [SageMath demonstration](../examples/sage/README.md) · [C++](word.cpp)

The decomposition is related to even/odd coefficient extraction for rational generating functions, including [Bostan and Mori](https://arxiv.org/abs/2008.08822). The neighboring values are obtained by propagating a block in the opposite bit order. We make no priority claim.
