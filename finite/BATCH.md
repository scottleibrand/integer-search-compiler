# Compiling related searches together

[Compiler](batch.py) · [Generated CPU traversal](batch.cpp) · [Lean rule and plan checker](Batch.lean) · [Raw timings](batch-mac.txt)

Suppose you want the cheapest assignment and then the cheapest assignment for every possible choice of one coordinate. Each full assignment answers several questions at once. Compile the collection together so the compiler can discover what they share.

## Try it

Save this example as a Python file at the repository root. The compiler inspects the functions' source.

~~~python
from finite import compile_search, compile_batch

domains = [range(6)] * 5

def score(x):
    return sum(abs(x[i]-x[i+1]) for i in range(4))

def fixed(axis, digit):
    def allowed(x):
        return x[axis] == digit
    return compile_search(domains, score=score, where=allowed)

plans = [compile_search(domains, score=score)]
plans.extend(fixed(i, d) for i in range(5) for d in range(6))
batch = compile_batch(plans)
print(batch.stats)
answers = batch.minimum()
assert answers[0].count == 6
assert answers[1].witness == (0, 0, 0, 0, 0)
assert answers[-1].witness == (5, 5, 5, 5, 5)
assert all(a.value == 0 and a.count == 1 for a in answers[1:])
~~~

This example has a cheap sparse solution. Automatic planning may keep those solves separate. To exercise the shared path explicitly, use `compile_batch(plans, method='shared')`. To run on updates to a declared dictionary score table, construct snapshots with `plan.with_scores(changes)`. Each snapshot is independent. For a cumulative series append the result of calling `with_scores` on the preceding snapshot. For edits arriving one at a time use [incremental elimination](INCREMENTAL.md).

* `minimum()` and `maximum()` return tuples of `Answer(value, count, witness)` in request order. Ties use the earliest assignment in original product order. An infeasible query returns `Answer(None, 0, None)`.
* `count()` and `first()` use feasibility alone. Each operation launches a new pass. Duplicate domain entries are distinct positions.
* `batch.stats` shows the decision for each group. `method='separate'` requests independent solves. The shared loop runs on CPU. Compilation and caching follow the [native layout rules](LAYOUTS.md). No accelerator is needed.
* For an all-shared collection, `batch.certificate()` returns standalone Lean source. Use [verify](../VERIFICATION.md) to check a batch including groups handled separately.

## What the compiler recognizes

1. Group snapshots by the sizes of their domains. The compiler uses digit positions throughout and decodes answers against each snapshot's own domains.
2. Intern local tables with identical axes and values. Pick the most frequent score as a base and keep the predicates shared by every query. Multiset subtraction tracks added and removed terms even when the original formula repeats a term.
3. For each question, collect the axes read by its remaining predicates and cost adjustments. Call these its scope. Compile one array of answers per distinct scope. For example, ten changes to costs on coordinates 1 and 4 share one two-dimensional array.
4. Each worker evaluates the base objective and common predicates once per candidate, with early exits for failed predicates. For every requested scope it keeps the best score, count and earliest rank at the candidate's projected position. The workers combine their arrays after the parallel traversal. The traversal deliberately retains original digits, since later queries can distinguish choices tied on the base score.
5. Each remaining predicate accepts or rejects a whole bin. Each cost adjustment adds the same integer to all members of the bin. Consequently its best entries, number of ties and earliest rank suffice. The final adjustments use Python integers.

The planner compares grid work and projected work, including an allowance for the Python cost of combining bins. A broad change can require a different bin for almost every full assignment. A small sparse join can also be much cheaper than even one full traversal. The heuristic keeps such workloads separate. Requiring the shared method bypasses the heuristic but retains shape, memory and budget checks. Packed additive limits always use their existing solver.

## Measured results

Median milliseconds per complete stream on an Apple M1 Pro, six workers, 15 rotated rounds after warmup. The radar data comes from the [public triangle verifier](https://github.com/scottleibrand/squarefree-remainders/tree/5f2c287da05faae72e0ac2b982b825dd97e15c3c/applications/radar/triangle). The changes are reproducible sensitivity questions about that verifier.

| Questions | Number | Repeated dense | Incremental sparse | Compiled batch | Handwritten batch |
|---|---:|---:|---:|---:|---:|
| Fix one row, diagonal 0 | 64 | 33.65 | 28.70 | **1.63** | 1.36 |
| Fix one row, diagonal 1 | 78 | 36.54 | 56.27 | **4.66** | 2.98 |
| Remove and restore charges for each pair | 21 | 7.50 | 20.27 | **6.40** | — |

These are execution times on prepared queries. Repeated solvers apply each dictionary patch during the timed stream. The compiled batch receives the entire set ahead of time. Preparing snapshots separately took 2.65, 4.54 and 2.32 ms respectively. The first compilation and planning took another 1.13, 1.18 and 1.24 seconds. A one-off request can easily favor an existing open session. The handwritten batch is specific to the single-row questions. Even with a common grid, adding more scopes increases the work per candidate.

Automatic planning chose separate execution for both squarefree retry streams and both Aachen window streams. All 301 answers across the seven streams matched the reference optima, tie counts and first witnesses. Forcing broad projections on the two retry streams was slow in an earlier trial. The current planner accounts for those costs. Timing results depend on input and hardware.

~~~sh
python3 -B batch_search_test.py
python3 -B bench_incremental.py --repo ../squarefree-remainders --workers 6 --rounds 15 --batch --certificates out/proofs
~~~

The replay uses the [same pinned data and oracles](INCREMENTAL.md#replaying-research-inputs) as incremental execution. The certificate directory receives one standalone Lean file per all-shared stream. The [verification runner](../check_lean.py) can also recreate and check those files directly.
