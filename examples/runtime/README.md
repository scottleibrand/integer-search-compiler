# Discover shared computations in a running Python workload

[Observer](../../isc/runtime.py) · [Selector](../../isc/planner.py) · [Lean model](../../isc/Runtime.lean) · [Source translation](../../isc/pair_source.py) · [Tests](../../runtime_test.py) · [Benchmark](bench.py) · [Measurements](results.json)

Run a representative task inside `isc.observe`. It finds repeated work even when every request differs. After the run, compare eligible implementations on captured inputs. Apply the selected strategy explicitly to a fresh batch. No application function is patched by the SDK.

For [scikit-learn threshold tuning](../grid/README.md), the observer can
also recognize work shared **within one fold**. In that case use
`plan.wrap(tuner)` before fitting. The grid adapter records labels, scores,
cutoffs and returned metric arrays in memory, replays scoring alone, and
uses the [grid calibration procedure](../grid/README.md#discover-the-work-then-opt-in).
The batch and prepared lookup interfaces below apply to ordinary function plans.

## Try a new source expression

From the checkout with Python 3.10+ and Lean 4.35.0 on PATH, run the following code. [within](source.py) counts pairs satisfying `x < y + limit`. The loop has no SDK annotations.

~~~python
import isc
from examples.runtime.source import within

xs, ys = list(range(12))*10, list(range(9))*16
with isc.observe(paths="examples/runtime", libraries=False) as trace:
    before = [within(xs, ys, k) for k in range(-10, 10)]

print(trace.report())      # 20 different calls, one array pair
print(trace.reuse())       # advisory evidence across argument positions
assert within in trace.candidates()
plan = trace.tune(within, repeats=3, batches=200)
print(plan.report)
trace.clear()

# Use a new working set. Order, multiplicity and all returned values matter.
jobs = [(ys, xs, 2), (xs, ys, 3), (ys, xs, 2)]
assert plan.batch(jobs) == [within(*args) for args in jobs]
lookup = plan.prepare(jobs)
assert lookup(xs, ys, 3) == within(xs, ys, 3)
assert lookup(xs, ys, 99) == within(xs, ys, 99)  # original on a miss
~~~

For a known function pass it directly, e.g. `isc.observe(within)`. For library use, import the library first. With the default `libraries=True`, `with isc.observe() as trace:` watches supported loaded library functions even when called from inside another library. `paths` adds module-level Python functions defined in files or directories. Generator functions, closures without a recognizable live binding, methods discovered only through an instance and arbitrary native calls are outside this discovery pass. A review-only lead can never be tuned.

## How to use an observation

1. Use a trusted single-threaded fixture. The context installs a current-thread Python profiling callback, refuses an existing profiler, and removes its own callback on exit. It records bounded argument snapshots in process memory. Default limits are 4,096 captured calls and 2,000,000 logical cells across the observation. Signed rows charge output cells. These are work limits, not byte or time limits. Unsupported calls and calls beyond the caps are counted as declined. Same-function recursion is skipped while recording an outer call. A None return or exception drops the sample. Inspect coverage before relying on timings.
2. Read `report()` for inclusive time, distinct argument counts, repeated calls and family-specific opportunities. Profiling overhead can be substantial. `reuse()` groups integer vectors by sorted contents across sites and argument positions. Different orders can indicate a common sort. Review-only observations include one-dimensional NumPy integer arrays. These matches confer no permission to reuse an answer. Reports contain function names and aggregate counts. Snapshots may include sensitive inputs. Use `clear()` after tuning.
3. Inspect `candidates()` and the underlying functions before opting into `tune(fn)`. This re-executes supported, live sources on the tractable captured subset. Use only stable, deterministic, side-effect-free inputs without concurrent mutations. Replaying slow calls costs real time. `native=False` excludes C++ routes. Native builds need a C++20 compiler and a writable private cache (optionally set ISC_CACHE_DIR). No external service is used.
4. Set `batches` to expected similar batches in a fresh deployment. Time the original, within-batch memoization when keys recur, and available specialized routes. Interleave trials, check all results against the original, discard any declining or divergent route, and minimize **setup + batches × median**. Setup estimates the excess first-use time over the warm median. Both native rank options pay the same observed startup. Ties favor the earlier candidate, starting with the original. Timings include input guards for competing routes. They exclude outer instrumentation, one-time proof replay and evaluation of losing routes, reported separately as calibration cost. This is an estimate sensitive to system load and existing caches.
5. Use `plan.batch(list_of_tuples)` on a complete stable collection of positional arguments. The batch rechecks live bindings, types and budgets, builds its own tables, and falls back to the original in request order on decline. `try_batch` returns None on decline or original selection. The memo route necessarily calls the source for previously unseen keys. Use `prepare` only when the new working set is known ahead of time. It returns a callable with exact guarded lookups, copying mutable arrays, and falls back on a miss, changed bindings or keyword calls. Avoid unbounded original workloads. A plan contains no captured training results.
6. Benchmark the surrounding application and a tuned control on different inputs. Reobserve if the distribution, cache policy or dependencies change. Save `plan.receipt()` and the timing report separately for review. A receipt fingerprints selected source and planner files, including the generated pair proof when available. It is not an attestation of the full environment. Rerun the tests and proof after changes.

## Which routes compete?

| Observed source | Choices besides the original and memoization |
|---|---|
| [scikit-learn decision threshold grid](../grid/README.md) | Per-class sorting, direct comparison matrix, exact bucket search and checked bucket prediction. Uses estimator wrapping. |
| [Plain integer pair counts](source.py) | Bisect after independent or shared sorts, or group repeated inputs into a weighted histogram of pair sums. Refuse more than 100,000 distinct products per histogram and charge the batch budget. |
| SymPy 1.14.0 `nC(dict, k)` with positive multiplicities and no replacement | [Inferred common inventories](../multisets/), exact prefix sums, or independently checked polynomial proposals if python-flint is loaded. |
| SciPy 1.17.0 `_get_wilcoxon_distr` | One NumPy recurrence across requested sizes or [native symmetric half rows](../sites/), sizes 0–1,000. Require exact array dtype, shape and bytes on replay. |
| [Rank counts and first crossings](../sharing/) matching SDK templates, plus default-policy `finite.count_box_le` on bounded lower tails | Existing Python and native rank planners including shared prefixes. For the box API also compare independent native queries. |

SymPy caches whole polynomials. The observer measures the process-wide change in its cache counters. With more misses than hits, calibration uses a copy of the pinned nC function's globals with a private, fresh polynomial cache for each replay of the original and memo control. The live cache is never cleared by the SDK. For equal or more hits it times normal warm calls. Other threads or unrelated callers can distort the signal. Override with `inventory_cache="fresh"` or `"warm"`. This binary estimate does not model partial eviction.

## What Lean checks

For the pair grammar, require plain built-in integer lists or tuples, two nested loops or a summed generator, a unit increment or Boolean indicator, and a comparison of sums or differences of loop variables, the third argument and bounded integer literals. Each loop variable must have net coefficient ±1. Only three positional parameters, distinct binders and approved global bindings are accepted. The Python frontend checks the live code against its source. It emits a typed expression tree and separately proposes signs, slope and offset. For `within`, the normalized predicate is `x + (-y) <= limit - 1`.

`trace.tune` requires Lean to prove that particular translation **for all integer inputs** before enabling a pair route. A failed proof or missing Lean leaves the original. Export the standalone source with `isc.pair_source.certificate(within)` and run `lean -DwarningAsError=true Port.lean`. The proof connects the two-loop indicator sum to the existing shared Lean kernel, sorted prefix counts and grouped histogram weights. The model also checks merging equal bins, permutation, prefix splitting, cost minimization over supplied measurements, and preservation of results under any selection among sound guarded implementations.

The parser, binding checks, Python and C++ execution, input stability, actual sorting, NumPy arithmetic, compiler and library behavior remain trusted or differentially tested. The scheduler theorem assumes each admitted backend is sound. It does not make passing a trace into a general proof. Other backends retain their [existing verification boundaries](../../VERIFICATION.md). No claim that measured times predict future performance.

## Held-out Linux results

One shared x86-64 VM, Python 3.12.14, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and scikit-learn 1.8.0. Five warm calibration trials per route, then seven shuffled held-out rounds after warm-up. Median milliseconds per complete stated workload. New temporary native cache for the experiment. Observation and calibration seconds are charged separately.

| Held-out workload | Original ms | Selected ms | Relevant control ms | Observe + tune s |
|---|---:|---:|---|---:|
| Full exact Wilcoxon, 16 rows | 359.80 | 22.41 native | 35.93 shared NumPy, 8.16 primed cache | 1.95 |
| 32 related box counts | 27.05 | 0.198 shared native | 0.684 independent native | 2.63 |
| 90 new SymPy inventories | 81.57 | 1.78 shared | 48.16 memoized | 1.01 |
| Same inventory task with primed cache | 0.306 | 0.289 original | 1.53 shared | 0.077 |
| 28 pair cutoffs | 27.23 | 0.444 histogram | 0.543 hand-sorted, 0.790 guarded shared sort | 1.89 |

- **SciPy.** Observation of an unchanged `wilcoxon` call found 16 different sizes (369–384), saving 5,640 repeated recurrence steps in a shared pass. At 250 forecast batches native won. At one batch the same setup costs favor NumPy. The timed call used 465–480 pairs with missing values and exact tests. The single-thread benchmark temporarily redirects the distribution builder and restores it in a finally block. Preparation and row copies are timed. The SDK installs no such patch. An already populated cache wins if available.
- **Ranks.** Train on second dimensions 1,500–1,531 and hold out 1,650–1,681. The same 32 varying cutoffs use a single native prefix. A cold build makes the original preferable for one batch.
- **Inventories.** Public scikit-learn digits class totals, hypothetical label moves. Train on one move per ordered label pair at size 800, then two at size 803. The fresh control clears SymPy's polynomial cache outside each timed call only in the isolated benchmark process. The warm comparison primes the fixture. Both choices matched all answers. The warm difference between wrappers is noise.
- **Pairs.** Train on 24 limits, then change both 180-item lists and use 28 limits. The hand control knows the lists repeat. The observation is much slower than a normal execution on this generator-heavy example. Avoid tracing a latency-sensitive production request.

The last four rows used 500 forecast batches. Counting the entire recorded observation plus tuning against warm savings over the original gives roughly 6 Wilcoxon, 99 rank, 13 fresh inventory and 71 pair batches to repay discovery. Against the faster shared NumPy control, Wilcoxon needs about 145 batches. No payback is claimed for warm SymPy. A benchmark of a mathematical kernel or a constructed sensitivity analysis cannot establish production demand.

Reproduce from the checkout in a fresh process with the versions above, Lean 4.35.0 and a C++20 compiler.

~~~sh
python3 runtime_test.py
lean -DwarningAsError=true isc/Runtime.lean
python3 -m examples.runtime.bench > /tmp/runtime-results.json
~~~
