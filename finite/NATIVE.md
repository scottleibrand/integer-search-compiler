# Compiling grouped searches to CPU and Metal

[Example benchmark](../bench_native.py) · [Generator](codegen.py) · [Runtime](runner.mm) · [Tests](../native_test.py) · [Raw Mac measurements](native-mac.txt)

For dense execution use `plan.native(method='dense')`. The [automatic planner and persistent cache](LAYOUTS.md) also support sparse CPU elimination. For repeated edits, see [incremental sparse execution](INCREMENTAL.md). Choose this path when many inputs share a dense search layout. A compiled session can accept updated tables and return the optimum, the number of assignments attaining it and the first such assignment in Cartesian product order. All three results include the effect of duplicate domain entries.

## A small working example

Save the example as a Python file in the repository root and run it with Python 3.10+ and a C++20 compiler. The frontend reads the source of the score function. Use trusted, total, deterministic expressions as described in the [finite frontend](README.md).

~~~python
from finite import compile_search

cost = {(a, b): 0 for a in range(8) for b in range(8)}

def score(x):
    return sum(cost[x[i], x[i+1]] for i in range(3))

plan = compile_search([range(8)]*4, score=score, score_table=cost)
with plan.native(method='dense') as search:
    print(search.devices)
    print(search.minimum(), search.stats)
    search.update_scores({(1, 2): -7})
    print(search.minimum(), search.stats)
    search.bind_scores(cost)
    print(search.minimum(), search.stats)
~~~

Initially all 4,096 assignments tie and one representative suffices. After the edit, the sequence (1, 2, 1, 2) is the unique minimum at −14. The compiler captured every place where that key is read. The original Python dictionary remains unchanged, so the final call restores the initial scores.

## What gets reused

1. The Python frontend extracts local tables and their dependencies. The generator specializes loop bounds, strides, predicate checks and the point where each term can first be evaluated. It loads a cached library or builds one in a temporary directory, keeping the compiled library for later processes when caching is enabled.
2. Before each solve, C++ compares slices of the current tables. Two values of a coordinate can share a representative if every relevant term agrees for all settings of its other coordinates. Comparing complete slices handles ties exactly. Feasibility queries can skip the score tables. Each class keeps its smallest original index and multiplicity.
3. C++ workers or Metal lanes divide up assignments of the first few coordinates. Inner loops reuse prefix costs and skip rejected branches. The representative of a complete assignment carries the product of its class multiplicities. Equal best values add those multiplicities and keep the lowest original product rank. This works because changing one coordinate at a time preserves each term, so the classes partition the original assignments into constant-score products.
4. Each CPU worker returns one summary. Metal reduces 128 lanes per threadgroup before the CPU combines group summaries. The host decodes the final rank into the user's original domain values. Only the requested result returns to Python.

### Using a session

* `plan.native(device='auto', workers=6)` tries the existing Metal toolchain and device detection on macOS. The first eligible query of each kind compares both devices on the same input, checks the answers, and chooses by median time over three runs after warm-up. Different machines, load or later edits can change the best choice. Use `device='cpu'` to omit Metal at build time or `device='metal'` to require it. A per-query override such as `search.maximum(device='cpu', merge=False)` is available on an open session. `ISC_WORKERS` sets the default worker count. `ISC_PORTABLE=1` exercises the portable CPU pool on a Mac.
* `minimum()`, `maximum()`, `count()`, `first()` and `exists()` follow the [finite API](README.md). Native witnesses are the first in input order. `stats` reports the device, grouping switch and representative product before applying predicates. Feasibility uses exact counts.
* `search.bind(other_plan)` accepts new tables and domain values with the same domain sizes and ordered score and predicate axes. It discards the old device choices. Changing the layout requires a new session.
* To update dictionary scores, supply `score_table=cost` at planning time. Each score term must be a direct read from that dictionary with fixed keys or individual coordinates. All initial axes are retained even when scores are initially constant. `bind_scores(new_dict)` rereads every required key. `update_scores(changes)` stages a copy of the packed buffer, patches every occurrence of the supplied keys and checks bounds for affected terms. Both keep the original domains, key layout, predicates and device timings fixed. Missing keys, unrecognized edits and out-of-range costs fail before changing the current scores. Rebuild or rebind the plan to update constraints.
* Use the context manager or call `close()` to release the native session. Sessions with the same layout can share the compiled library. No result is memoized across calls.

### Limits

Use [native sparse elimination](LAYOUTS.md) for sparse graphs and wider counts. The Python planner also supports arbitrary-precision counts, additive limits and ordered enumeration. Native compilation is explicit. It handles local factors on up to 64 coordinates with up to 4,096 terms. The product of representative counts must fit the plan's budget and be below 2³¹. The original product and the sum of maximum absolute term magnitudes must each be below 2⁶³. Metal also requires an original product below 2³² and an absolute cost bound below 2³¹. Automatic mode retains the CPU path for wider inputs. These are the dense engine limits. The count bound covers every partial multiplicity, tie count and original rank.

The [Lean plan checker](../VERIFICATION.md) checks exported grouping decisions, grid bounds and sparse schedules. The native code is tested by differential checks. The OpenCL, CUDA and HIP scan driver is a separate interface for divisibility filters.

## Measurements on an Apple M1 Pro

These measurements predate the persistent cache. Use `ISC_CACHE_DIR=off` for uncached builds.

The [radar triangle verifier](https://github.com/scottleibrand/squarefree-remainders/tree/5f2c287da05faae72e0ac2b982b825dd97e15c3c/applications/radar/triangle) supplies two real input tables. The minimum was zero in both cases. All implementations recovered the original tie counts and first witnesses by comparison with independent exhaustive Python. The handwritten control uses [triangle](../kernels/baselines.hpp). The previous generator compiles [the original map](../kernels/jobs.py). Both controls reduce their scores in place to return exactly the same three results as the grouped code. Both run the checked preflight outside the timing loop.

Median elapsed milliseconds from a single six-worker run with 36 rotating rounds after warm-up. Timings include the Python call, grouping when enabled, any GPU transfers, reduction and witness decoding. The controls use their prepared input buffers. All versions exclude initial planning, builds, device calibration and verification.

| Diagonal | Inputs → representatives | Optimal ties | Hand CPU | Previous CPU | New CPU without / with grouping | Metal without / with grouping |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 316,368 → 316,368 | 3,277 | 0.624 | 0.760 | 0.455 / 0.468 | 0.393 / 0.312 |
| 1 | 864,000 → 175,616 | 164,966 | 2.224 | 2.711 | 2.056 / 0.539 | 1.041 / 0.655 |

The larger case gained **3.81× from grouping within the new CPU generator**. The smaller case had no classes to merge and grouping cost about 3% on CPU. Its Metal timing difference cannot be attributed to fewer candidates. The [raw samples](native-mac.txt) show substantial variability at submillisecond timescales.

### What happens when data changes?

The edit benchmark applies ten synthetic changes to each real table, four rounds per change. Each trial starts from the original scores. It lowers one charge used by the first minimizer by one unit, so the new minimum is −1 and the number of ties changes. This is a software stress test. The perturbed tables carry no claim about the underlying radar problem.

The control edits one packed word. The new solver updates a dictionary entry with `update_scores`, validates the edit and recomputes its classes during the solve. Each timing includes the edit and the answer. Restoration of the original state and correctness checks occur outside the timed region.

| Diagonal | Hand CPU | Previous CPU | New CPU without / with grouping | Metal without / with grouping |
|---|---:|---:|---:|---:|
| 0 | 0.647 | 0.706 | 0.488 / 0.485 | 0.496 / 0.375 |
| 1 | 1.394 | 1.687 | 1.186 / 0.341 | 0.705 / 0.371 |

For diagonal 1 the grouped CPU was 4.09× faster than the hand control and 3.48× faster than the ungrouped generator by the ratio of medians. Replacing the full score dictionary and solving took 0.637 ms. Re-extracting the entire Python plan, binding and solving took 4.922 ms. Preserving the layout matters.

**Startup dominates a single search.** Initial plan extraction took 3.6 and 4.2 ms, native builds including initial binding and Metal setup took 3.13 and 3.52 seconds, and first calibrated queries took another 10 and 30 ms. Reuse an open session for repeated inputs. For one-off queries, the existing Python and NumPy methods avoid a native build.

In a separate [portable worker-pool check](native-portable.txt) on the same Mac, four C++ threads reproduced the answers without Metal. For diagonal 1, grouping sped up the CPU solve by 2.56× and the edit plus solve by 3.20× compared with the same generator without grouping. The run used 15 timing rounds. A Linux replay remains separate.

## Replay

From the compiler root, use a new data directory or a local Git checkout containing the pinned research revision. The benchmark executes trusted code from that revision.

~~~sh
python3 -B native_test.py
mkdir -p out
git init -q out/data
git -C out/data fetch --depth=1 https://github.com/scottleibrand/squarefree-remainders.git 5f2c287da05faae72e0ac2b982b825dd97e15c3c
python3 -B bench_native.py --repo out/data --rounds 36 --workers 6
ISC_PORTABLE=1 python3 -B bench_native.py --repo out/data --device cpu --workers 4 --rounds 15
~~~

Use `python3 -B native_test.py --metal` to require Metal hardware, or `--cpu-only` to skip Metal. Tests include direct evaluation of changing tables, constant axes that split and rejoin, repeated keys, negative scores, empty feasible sets, oversized updates and a 46,656,000,000-input case that fits the budget only after grouping.
