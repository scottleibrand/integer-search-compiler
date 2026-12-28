# Incremental sparse elimination

[Replay](../bench_incremental.py) · [Raw benchmark](incremental-mac.txt) · [Differential tests](../incremental_test.py) · [How elimination works](LAYOUTS.md)

Keep a sparse session open when a series of questions shares the same variables and local rules. For example, a cost change near the end of a chain can leave the solution of most of the chain intact. With all the row questions for the radar example available together, a single specialized pass was faster than any series of solves. The best choice depends both on how much changes and on when you learn the questions.

## Try it

Save this code in a Python file at the repository root so the compiler can inspect the score function.

~~~python
from itertools import product
from finite import compile_search

edges = range(95)
cost = {(i, a, b): abs(a-b) for i, a, b in product(edges, range(3), range(3))}

def score(x):
    return sum(cost[i, x[i], x[i+1]] for i in edges)

plan = compile_search([range(3)] * 96, score=score, score_table=cost)
with plan.native(method='sparse') as search:
    initial = search.minimum()
    search.update_scores({(94, 1, 1): -1})
    edited = search.minimum()
    print(initial.value, initial.count, edited.value, edited.count)
    print(search.stats)
    assert edited == search.minimum(incremental=False)
~~~

The first optimum has cost 0 with three constant sequences. The edit gives the all-ones sequence a cost of −1 and makes it the only winner. The schedule eliminates from the left. Only the last two of 96 tables need recomputing.

Sparse sessions use this feature by default. The automatic planner still chooses the method at session creation using its existing [size heuristic](LAYOUTS.md#how-a-layout-is-chosen). Request sparse CPU execution explicitly to measure reuse on a graph that would normally go to the dense solver. The dense CPU and Metal implementations still use their original algorithms.

* `update_scores` changes every occurrence of each supplied key in the session. `bind_scores` replaces the numeric dictionary values. Both require a declared score table. `bind` accepts a newly extracted plan of matching shape, including changed predicates.
* `minimum`, `maximum`, and the shared feasibility computation for `count`, `exists` and `first` use different reductions. Switching reductions or changing the grouping setting starts cold. A failed native solve also forces a full rebuild. Pass `incremental=False` to run a full solve and clear reuse for the next query.
* Solved tables and the previous numeric input live in one open session. The [cross-process cache](LAYOUTS.md#process-shared-cache) retains compiled code only. Reuse costs one extra snapshot of the input table and a comparison of relevant local terms on each solve. Updating dictionary entries also involves Python data copying and bounds checks.

## What has to change?

Each local term feeds one elimination step or the final scalar join. The compiler emits these dependencies and term boundaries. The runtime compares the current numeric terms with the last successful input. A changed term invalidates its direct consumer. With grouping enabled, it can also change which values of an axis are interchangeable. The runtime checks the ordered representatives and their multiplicities on affected axes, and rebuilds every step using a changed class layout as an eliminated or conditioning coordinate.

A recomputed table propagates to its consumer only if its shape or an entry changes. The comparison covers cost, exact number of optimal completions and earliest original rank. A losing choice can become more expensive without changing any outgoing entry. In contrast, removing a tie can leave the optimum unchanged while changing the answer. Equality is checked directly. The final join always uses the current scalar terms and component outputs.

In `search.stats`, `warm` means prior tables were eligible. `joined_cells` and `peak_cells` describe the full grouped schedule, which must still fit the budget. `recomputed_cells` counts the work actually executed. `reused_tables` and `recomputed_tables` count elimination steps. `changed_tables` counts the outputs treated as changed, including all outputs on a cold solve. `partitions_checked` counts axes processed by the partition routine.

## Replaying research inputs

The [pinned public data](https://github.com/scottleibrand/squarefree-remainders/tree/5f2c287da05faae72e0ac2b982b825dd97e15c3c/applications) supplies the rules, witnesses, charges and windows. These are controlled replays on those inputs. The particular sequences of edits are benchmark scenarios.

| CPU stream | Answers | Full sparse, ms | Incremental, ms | Speedup vs full sparse | Join cells skipped after first | Dense, ms |
|---|---:|---:|---:|---:|---:|---:|
| Squarefree retry, four labels | 20 | 4.05 | 3.25 | 1.24× | 20.3% | **1.32** |
| Squarefree retry, five labels | 20 | 7.87 | 6.80 | 1.16× | 21.9% | **2.33** |
| Aachen, code windows | 69 | 1.423 | 1.422 | 1.00× | 0.28% | 2.92 |
| Aachen, table windows | 29 | 0.585 | 0.589 | 0.99× | 0.23% | 1.35 |
| Radar, change pair charges | 21 | 21.91 | 19.17 | 1.14× | 10.0% | **6.86** |
| Radar, fix one row, diagonal 0 | 64 | 103.20 | **24.48** | 4.22× | 77.6% | 29.04 |
| Radar, fix one row, diagonal 1 | 78 | 82.39 | 41.02 | 2.01× | 49.1% | **22.60** |

Medians of 12 complete streams on one Apple M1 Pro with six CPU workers, after a warmup, rotating execution order. Each timed stream includes a solve with no reusable messages, Python calls, all score patches and every returned answer. Compilation, input preparation, reference calculation and comparisons are outside the timer. The initial binding and a reset solve also run before timing to isolate repeated work in an open session. Very small differences can lie within normal variation. Each mode matched the optimum, multiplicity and first witness on all 301 queries.

* **Squarefree retry.** Activate 19 phases of the 280 shared-encoder witnesses in order of first appearance. Minimize the number of phases where at least one encoded pair of failures has no common successful third action. Direct intersections over all 16,384 or 78,125 encoders give final minima of 1 and 0 with 2,400 and 2,760 ties. The counts apply to this witness set alone.
* **Aachen.** For each archived window in file order, maximize compulsory work over shifts satisfying the transfer and line caps. Check directly against all 3,645 locally feasible shifts out of 390,625. Most local scores change together. Sparse execution already makes each solve small, and reuse adds little. This is a local screening calculation. Fleet feasibility and the [changing trip-price experiment](../kernels/STREAMS.md) are separate questions.
* **Radar.** For the sensitivity run, remove and restore nonzero charges for each of the ten row pairs on diagonal 1. Check against the original handwritten full-grid scorer. For the single-row runs, ask for the best completion of each allowed row word at each position. A penalty larger than the whole cost range enforces the specified choice. A separate exhaustive Python pass computes all answers. All 63 and 77 row choices have a zero-cost completion in their respective triangle inequalities. This only concerns the verifier's row configurations.

**When the entire batch is known**, the [specialized CPU control](control.cpp) scores each assignment once and updates five row bins and the global result. Including the return of every answer to Python, it took **1.02 ms** and **2.67 ms** for the two sets of row questions. That shortcut requires a fixed objective and a known family of constraints. It cannot answer arbitrary incoming edits to pair charges.

## Reproduce

Use a full clone of the data repository containing the pinned revision. The replay extracts the files with Git and runs trusted reference scripts. No GPU, NumPy or Lean installation is required.

~~~sh
git clone https://github.com/scottleibrand/squarefree-remainders.git ../squarefree-remainders
python3 -B incremental_test.py
python3 -B bench_incremental.py --repo ../squarefree-remainders --workers 6 --rounds 12
~~~

Use `--only pin0 pin1` for just the fixed-row cases. The [tests](../incremental_test.py) include 240 successive edits and rebindings, changes to grouping and feasibility, tied counts and first ranks, a failed budget check, scalar terms and parallel comparisons. [Lean checks](../VERIFICATION.md) cover the update rule and schedule dependencies. If you know the whole series ahead of time, try [compiling the batch](BATCH.md).
