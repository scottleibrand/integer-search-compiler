# Ordered and sparse selection

Choose exactly k distinct items and their order together. A common failure in sequential ranking is that spacing out repeated publishers can undo a promotion. This module lets the caller express both rules in the same search and measure which preferences were missed.

From a checkout, use Python 3.10+ and a C++17 compiler with 128-bit integers. The first native solve compiles a temporary library with `$CXX` (default `c++`). Further solves share it within the process.

```python
from selection import Item, compile_selection

items = [Item(str(i), 90 - 5*i, group=g, preferred=i == 2)
         for i, g in enumerate("AAABCBCC")]
plan = compile_selection(items, 5, quotas={3: 1}, hard_spacing=True, hard_quotas=True)
a = plan.maximum(nodes=20_000)
assert a.complete and a.witness == ("0", "3", "2", "4", "1")
assert a.value == (0, 0, 0, 1215)
assert plan.evaluate(a.witness) == (a.value, ())
```

## Contract

* At most 128 rows and 32 positions. IDs are unique strings. `pinned` freezes an exact prefix. `None` groups never repeat. The score is a signed integer. Slot weights default to k through 1 and must be nonnegative, nonincreasing Int32 values.
* Maximize the tuple **(protected items selected, negative adjacent repeats, negative cumulative shortfall, utility)** in that order. A protected item has priority for membership. To require an exact position use a pin. Ties favor the lexicographically earliest sequence of input indices.
* A quota maps a one-based prefix length to a minimum count of preferred items in that prefix. Shortfall sums the missing counts at specified deadlines. Hard spacing and hard quotas independently forbid those violations. Counts include pins.
* Utility is the sum of weight times score less one penalty per selected pair. Set `edges={("x","y"): None, ("y","z"): 12}` to forbid one pair and penalize the other. Pairs are undirected. Constrained positions can join independent graph components, so the ordered solver searches them jointly.
* `maximum` returns the best feasible witness found and an optimistic bound. `complete=True` certifies optimality or infeasibility if the witness is absent. On an incomplete run with no witness, feasibility is unknown. For a live fallback use `plan.propose(existing_ids)` with a feasible list before solving. It sets a floor on the objective for that model, even on interruption. Changes can make it infeasible. Always validate application-specific requirements too.
* Search uses branch and bound, canonical ordering of interchangeable rows, and a greedy seed. The root relaxation ignores conflicts, pairs the best remaining scores with the largest remaining weights and optimistically counts available preferred and protected rows. On interruption this bound can be loose. The node limit covers recursive visits. Cancellation polls before the first visit and then every 64 visits. Preprocessing and seeding are outside this budget. Runtime can be exponential.
* Python independently checks the witness, objective and violations. The native solver rejects potentially unsafe Int64 arithmetic using a conservative 128-bit bound. This module is tested against enumeration and has no Lean correctness proof.

## Repeated decisions and precision

`add`, `remove`, `update_scores`, `freeze`, `set_quotas` and `set_edges` mutate a single-owner plan. IDs survive edits. Unfreeze before removing a pin. An unchanged optimum can be reused without visiting a node when only unused rows lose score. Other changes reuse a candidate witness and search again. Use `incremental=False` for a cold search. `exclude` skips one exact ordered witness.

`fixed_point(items, slots, scales=(1000, 1000000), **policy)` accepts fractional scores. Pair costs are integer units before scaling. Each attempt bounds absolute utility error by the largest per-row rounding residual times the sum of weights. It computes the returned witness's original utility exactly as a Fraction, then bounds competitors with a second search excluding that witness. Overlapping intervals trigger finer scales. Check `certified` before using rounded results as exact. A float denotes its stored binary value. This says nothing about model calibration.

`selection.sparse.SparseSelection(k).maximum(scores, edges)` handles the unordered version with unit weights and pair costs. It enumerates subsets within components, caches each component's best value per size, then combines those tables by total cardinality. The subset budget is checked before enumeration. This path has no prefix rules.

`selection.paths.rank_intervals(lines, k, start, stop, threshold=None)` takes integer (slope, intercept) pairs, sorts by decreasing affine score and emits constant top-k intervals over [start, stop). Segment endpoints are inclusive. Input order breaks ties. The optional cutoff is inclusive. `tune(days, k, start, stop, metric)` merges interval deltas across days and finds the earliest maximizer of an additive metric on the ordered indices. Split chronologically before tuning. The [benchmark](../examples/selection) shows a held-out replay. This path requires affine scores and a metric constant within each ordering interval.

## Swift and native builds

Add this repository as a Swift package and link the **IntegerSelection** product. SwiftPM compiles the C++ kernel ahead of time. No interpreter or runtime compiler is needed in an app. Use a background task with a node limit. The kernel uses about 132 KiB of stack for search state plus recursion.

```swift
import IntegerSelection
let rows = [IntegerSelection.Row(score: 9, group: 0),
            IntegerSelection.Row(score: 8, group: 0),
            IntegerSelection.Row(score: 7, group: 1, preferred: true)]
let result = try IntegerSelection.solve(rows, weights: [2, 1], quotas: [0, 1],
                                        warm: [0, 2], nodes: 20_000)
assert(result.indices == [0, 2])
```

Swift accepts dense zero-based indices for pins, proposals and pair edges. It checks Swift task cancellation. Repeats and shortfall are positive counts in the Swift and C results. See the [ABI](native/include/isc_selection.h). To bake a policy into standalone native sources, use a dedicated output directory. This overwrites three named files in that directory.

```sh
python3 -c 'from selection.emit import emit_policy; emit_policy("out/policy", 5, quotas={3:1})'
c++ -std=c++17 -O3 -c out/policy/selection.cpp -o out/policy/selection.o
python3 -B selection_test.py
swift test
```

The export includes a header, C++ implementation and license. Call `isc_policy_v1` with runtime rows, edges, pins, proposal and work limit. No reading history or model is part of the exported policy.
