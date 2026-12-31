# Integer Search Compiler

A Python SDK and compiler for **exact counting, optimization and threshold searches**. Use it when a program repeats a calculation across many inputs, enumerates choices that have the same effect, or scans for a boundary it could calculate directly.

Developers and coding agents can scan existing Python functions for supported patterns, apply a Lean-verified rule when its conditions hold and fall back to the original function otherwise. For larger problems, model the search explicitly to reuse intermediate results or generate native code.

[SDK guide](SDK.md) · [Agent instructions](skills/guarded-integer-optimization/SKILL.md) · [Compiler guide](COMPILER.md) · [Benchmarks](examples/sites/README.md) · [Verification](VERIFICATION.md)

For a fixed number of ranked choices with spacing, prefix quotas or pair conflicts, see [ordered selection for Python, Swift and C](selection/README.md) and the [reproducible ranking benchmarks](examples/selection/README.md).

For batches with changing limits, the [multiset planner](examples/multisets/README.md)
can infer a common inventory from the requests, reuse one polynomial across
hundreds of distinct problems, and independently check proposed coefficients.

## Find work to share at runtime

[Observe a representative run](examples/runtime/README.md) to find repeated
work even when all the arguments differ. The SDK can replay selected pure
functions, compare the original with memoization and specialized algorithms,
and choose a guarded route for new batches. It recognizes selected SciPy,
SymPy, scikit-learn and rank APIs and can generate a Lean proof for an individual integer
pair-counting expression. Unknown functions produce review leads only.

In a held-out, exact SciPy Wilcoxon call with 16 different sample sizes,
runtime discovery selected a shared native recurrence. The full call took
22.41 ms versus 359.80 ms originally and 35.93 ms with shared NumPy.
A primed cache took 8.16 ms. Observation and calibration took 1.95 seconds.
[Costs, cache effects and reproduction](examples/runtime/README.md#held-out-linux-results).

In [scikit-learn's decision threshold example](examples/grid/README.md),
the observer found repeated scoring across cutoffs. A guarded estimator
reduced tuned cross-validation from 22.29 s to 1.87 s with identical decisions.
Including the separate pilot and calibration took 3.34 s. A handwritten
vectorized implementation took 1.73 s.

[A blind agent comparison](examples/shift/README.md) tested exact two-sample
shift intervals. Both agents produced Lean-verified implementations.
The SDK entry took 24.6 ms versus 59.2 ms for 640 critical values. Both took
about 112 ms for 32 complete intervals. The [Lean API](isc/RankExact.lean)
also supports exact periodic rank counts.

## Try the SDK on an existing function

Run from a source checkout. Scanning reads Python syntax without importing the target or building a worker. You can also pass `--profile app.prof` with a trusted cProfile recording to prioritize functions by time spent.

~~~sh
git clone https://github.com/scottleibrand/integer-search-compiler.git
cd integer-search-compiler
python3 -m isc scan examples/guarded/hot.py
python3 -m isc catalog
~~~

To look inside methods and larger functions, add [`--opportunities`](SDK.md#find-opportunities-inside-methods). The scanner separates leads for manual review from functions that match a guarded rule. See [two examples in SageMath](examples/sage/README.md) and [grouped classifier thresholds](examples/sweep/README.md).

The [example function](examples/guarded/hot.py) checks months one at a time until `slope * month + offset >= target`. With positive slope the SDK can calculate the first month directly. A negative slope sends the call back to the original loop.

Run this example with Lean 4.35.0 and a C compiler on your path. The SDK has been tested on Linux x86-64 with CPython 3.12. Use `strict=True` during testing to surface setup errors.

~~~python
import isc
from examples.guarded.hot import crossing

with isc.Suite(only=["threshold"], strict=True) as suite:
    first = suite.wrap(crossing)
    assert first(100, 3, -8, 184) == 64
    assert first(10, -1, 7, 6) == 0
    assert first.stats == {"optimized": 1, "fallback": 1}
~~~

Keep the suite open across calls to amortize setup. **If the original search would take too long**, use `first.try_fast(...)` and handle `None` explicitly. A returned zero is a valid answer.

## Get plain Python instead of a worker

If a loop can be replaced by a formula or a sort, print the replacement and paste it in. The result needs neither this package nor Lean at run time.

~~~sh
python3 -m isc emit examples/guarded/hot.py --explain
python3 -m isc emit examples/guarded/hot.py --diff --prove > fast.patch
~~~

`--explain` says why each other loop was left alone. `--prove` enables checks for large fixed ranges and prints nothing unless Lean 4.35.0 proves every rewrite. [Supported loops, timings and limits](SDK.md#emit-plain-python).

## Which approach fits?

| Workload | Where to start |
|---|---|
| Many similar calls occur inside an application | [Observe, select and replay](examples/runtime/README.md) on trusted inputs. Compare a held-out batch and retain the original on decline. |
| An existing Python loop sums a linear expression, finds a first crossing, counts pairs or computes rank counts and cutoffs | [Check the five built-in rules](SDK.md#supported-source-shapes). Compare a wrapped function with your best implementation using `isc.assess`. |
| Check VM placements or choose hosts to retire | [Offline placement replay](placement/README.md) with optional CP-SAT proposals and Lean checks. |
| A sequence needs minimum-cost cuts on a bounded grid | Use the [Lean segmentation library](isc/Segment.lean) and [verified DEFLATE example](examples/deflate/README.md). |
| A fast solver proposes a rank cutoff | [Check its answer independently](SDK.md#check-proposals-batch-calls-and-pin-the-application) and save a receipt for the application function. |
| A new mathematical shortcut applies under specific conditions | [Write a plugin](SDK.md#add-a-plugin) with an input guard, a Lean model and a proof of equivalence on accepted inputs. |
| Many assignments have the same effect on a count or optimum | [Model a finite search](finite/README.md) to count ties, recover a witness or eliminate variables. |
| Related requests repeat a sort or rebuild rank distributions | [Batch calls across functions](SDK.md#sharing-intermediate-results). The worker groups compatible requests and checks each reuse. [Compare 1,024 cutoff searches](examples/sharing/README.md). |
| Scores change between solves or many questions share one search | [Update affected tables](finite/INCREMENTAL.md) or [compile queries together](finite/BATCH.md). |
| You need counts for nearby weighted sums with a large period | [Compute a block of neighboring values](finite/WEIGHTED.md) by reading the bits of the largest target. |
| You need a count or histogram without listing every solution | Select a model for [bounded sums](finite/SUMS.md), [ranges](finite/RANGES.md), [Boolean configurations](finite/CNF.md) or [overlapping sets](finite/PAIRS.md). |
| A decision depends on a ratio or a changing budget | Compare [products and ratios](PRODUCTS.md) exactly or [find intervals with the same outcome](PATHS.md). |
| A scan or recurrence needs native execution | Generate C++ for [search loops](loops/README.md) or [recurrences](kernels/README.md). Selected kernels also support Apple Metal. |
| Only part of a large integer affects the output | [Request residues or capped prime exponents](COMPILER.md#scalar-projections) and skip unnecessary digits. |

The SDK recognizes a limited set of pure functions. A scan match is a candidate for review. Other [compiler backends](COMPILER.md#what-you-can-compile) require an explicit model or a restricted input program.

**Try the compiler without Lean** with `python3 -B finite_demo.py` from the checkout root. Python 3.10+ suffices. The demo solves a chain of 96 decisions with three choices each using 858 join cells. It returns the minimum, the number of ties and a witness. The [native suite](COMPILER.md#quick-start) also needs a C++20 compiler with unsigned 128-bit integer support.

## When does it pay off?

The [SciPy trial](examples/sites/README.md#signed-ranks-in-scipy) timed one exact Wilcoxon call with 16 constructed rows of 485–500 pairs. The SDK adapter shares work across sizes and computes only half of each symmetric distribution.

| Implementation | Median per call |
|---|---:|
| SciPy 1.17.0 | 592.96 ms |
| Shared rows in NumPy | 46.17 ms |
| Shared full rows in C++ | 18.71 ms |
| **SDK adapter with shared half rows in C++** | **14.21 ms** |
| Previously cached rows | 8.77 ms |

These are warm timings on Linux x86-64. The adapter required explicit integration and a fresh build added 663 ms. If the rows are already cached, use the cache.

Two other workloads illustrate how the choice depends on reuse and the available alternatives.

* **Editing one timetable at a time.** In a [192-edit replay](kernels/STREAMS.md) the compiler recomputed one of 26 schedules per edit. Median time fell from 135 to **38 ms** on an Apple M1 Pro including process startup and I/O. Building the executable took another 2.1 seconds.
* **Comparing benchmark samples.** In the [ASV trial](examples/sites/README.md#asv-benchmark-sample-comparison) a simple NumPy alternative beat the SDK on the larger cases. Keep the simpler implementation when it wins.

Measure the whole application with representative inputs. Include build time, data conversion, fallback frequency and the number of calls you expect. [See setup costs and break-even examples](examples/guarded/README.md).

## What Lean verifies

A standalone [S3 streaming upload experiment](examples/s3-upload/README.md) models how many part buffers an on-demand pool needs. Lean proves the count bound. A separate Vitess benchmark measures memory and throughput.

Lean checks equivalence of guarded rules within their mathematical models and can check concrete compiler plans. The Python source matcher, bindings, runtime and generated native code still require review and tests. The statistical adapters have separate proofs and differential tests. See the [verification guide](VERIFICATION.md) for the scope of each check.

[MIT license](LICENSE) · Developed with OpenAI Codex. External programs and data used for optional replays retain their own licenses.
