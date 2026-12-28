# Exact range counts

Use this opt-in CPU lowering when the answer is a count or a histogram of
feasible inputs. The method uses Python and C++20 on Linux or macOS. It uses
the existing native library cache. Compilation can dominate short calls.

~~~python
from finite import compile_search

def fits(x):
    return (sum(x[i] for i in range(112)) <= 3 and
            sum(x[i] for i in range(0,112,2)) <= 1)

p = compile_search([(0,1)]*112, where=fits)
print(p.range_counts())  # one nonzero bucket, keyed by (0,0)
~~~

Save as a source file, since the existing Python frontend inspects the
function. Each duplicate in a domain contributes separately. For histograms
supply levels and/or weights as nonnegative integers indexed by **domain
position**, one sequence per coordinate. Missing tables mean zero. Every
nonempty bin has key (max level, sum of weights). An empty dict means no
solutions. Scores are ignored.

~~~python
def limited(x):
    return sum(x[i] for i in range(6)) <= 5

d = [range(5)]*6
p = compile_search(d, where=limited)
print(p.range_counts(levels=d, weights=[[0,1,1,1,1]]*6))
~~~

## Plans

* Combine coordinates coupled by a local predicate or a term. Evaluate
  predicates once in that group. For each constraint subtract the minimum
  price in each group from both its column and its cap. Negative residuals
  reject an entire product. Upper bounds remove slack constraints.
* For histograms and general systems, group low-variation coordinates into
  a suffix of up to 8,192 assignments by default. Each distinct subtotal
  starts a new interval of residuals with one constant compatibility mask.
  Intersect these masks across constraints. Aligned suffix buckets count
  each combination of metrics with popcount, with zero padding.
* For unweighted counts, recognize one or two distinct additive coordinates
  among up to four active bounds, including mirrored constraints. Try box
  pruning for 150,000 nodes. On exhaustion discard the partial count, split
  groups by size, and use a sorted sweep. The first coordinate selects an
  advancing window. A Fenwick tree answers interval counts in the second.
  A single coordinate uses the moving window alone.
* For products at least 2^64, one or two small upper tails with normalized
  caps below 2^63 can still fit. Drop any partial assignment exceeding a cap.
  Limit both half lists to floor(budget/6) points each, then sweep only
  surviving points. Even with no further rejection the count fits uint64.
  Individual rejected prices may be arbitrary-size integers. Sorting heuristics
  use approximate weights only to order the exact calculation.

This does not make arbitrary high-dimensional counting tractable. A budget
is a structural guard, not a wall time or byte quota. The native paths limit
the histogram and budgets to 2^30 cells, up to 256 axes, and use checked
ranges for 64-bit arithmetic. The packed suffix width is configurable up to
65,536. With too many distinct sums the mask table may be large. Decreasing
width trades memory for prefix work. Insufficient space, a sparse traversal
overrun or an unsupported integer range raises an exception, never a partial
answer. Existing count, matches and optimization APIs retain their behavior.

Run python3 range_test.py and lean -j2 -DwarningAsError=true finite/Ranges.lean.
The Lean model checks algebraic pruning rules, residual intervals, the exact
count as a sum of row queries on a multiset, and sign-test cutoff and loss
lemmas. It assumes correct inputs and a correctly maintained active window.
It does not verify order selection, the bit buffers, tree updates, integer
conversion, the frontend or generated machine operations. The sparse and
dense cross-checks are empirical. Sorted range counting, meet-in-the-middle
search and Fenwick trees are established techniques.
