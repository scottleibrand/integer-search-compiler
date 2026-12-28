# What earns its build cost?

These measurements are for the [guarded SDK](../../SDK.md) on one Linux
x86-64 cloud guest (EPYC 9V74, Python 3.12.14, Lean 4.35.0). Runtimes
vary with scheduling. Every reported control was checked for agreement.
Times include wrapping and process communication on the guarded path.
They exclude the one-time build, reported separately. No GPU is involved.

## A compiler improvement found by testing the worker

For a single rank tail at cutoff k, both rectangle dimensions can be
clipped to k. [RankTail.clipBoth](../../finite/RankTail.lean) proves the
identity via transposition and the truncation theorem. The full binomial
mass is still needed for an upper-tail complement. Only a lower prefix
uses the reduced dimensions when choosing native word width.

On eight ranks against one billion at k = 3,000, the full mass exceeds
128 bits. The shorter rectangle fits the existing word machinery. This
does not prove the backend itself correct. The answer 4,239,021,258,179,515,899
also matched independent coefficient extraction in
[boundaries.py](../exact_ranks/boundaries.py).

| Eight versus | Cutoff | Previous native option | Revised native option |
|---|---:|---:|---:|
| 2,500 | 5,118 | 37.1 µs | 37.1 µs |
| 17,000 | 3,000 | 21.5 µs | 22.0 µs |
| 1 billion | 3,000 | 1,854 µs | 37.7 µs |
| 1 billion | 12,000 | 43.8 µs | 40.0 µs |

[Final interleaved run](clip.json) with 31 timed rounds per pair, swapped
order, one warm-up, same native library. The previous implementation is
from acf222dd. The 49× result saves about 1.8 ms per query. No evidence
here establishes demand for a billion-observation workload.

The [first interleaved run](clip-first.json) exposed a 4.3× slowdown at
12,000. A cheap reusable period table had been displaced by a linear
prefix. The planner now retains that route when the full mass previously
overflowed and the query justifies its period table. Freshly preparing
a period table can cost more than a warm lookup. The 7,560 breakpoint for
eight ranks is covered by a [regression test](../../word_test.py).

## Guarded source ports

[After clipping](after.json) and [before clipping](before.json) were
separate runs during development. Use the interleaved experiment above
for the final comparison. Each row below shows the after run's median of
five timed calls in alternating order. The four-rule worker took 5.20 s
to build and start. These controlled examples measure Python source shapes,
not replacements for the best available algorithms.

| Kernel | Original Python | Compiled Lean | Tuned control |
|---|---:|---:|---:|
| Sum 2 million affine terms | 124 ms | 273 µs | 2.2 µs (formula) |
| First crossing within 2 million | 89.6 ms | 359 µs | 2.7 µs (formula) |
| Count 3,000 × 3,000 pairs | 376 ms | 3.92 ms | 839 µs (sort and bisect) |
| Seven ranks against 18 | 56.3 ms | 275 µs | 71 µs (native option) |

The verified worker helps replace an enumeration when verification matters.
All four tuned controls won on pure speed. Keep those controls in production
where available. The build cannot amortize against a faster alternative.

## Statistical thresholds

[Seven archived untied Mann–Whitney boundaries](limits.json) were recovered
with the new first-excess plugin. At m = 8 and n = 17,000 the first
cumulative count greater than floor(total/200) occurs at U = 33,095.
Thus the last significant lower-tail U for the two-sided 1% test is 33,094.
Median elapsed times were 48.5 ms in Lean, 6.0 ms for repeated native
queries with binary search and 1.85 ms for a native table with binary search.
Every method rebuilt its table per call. The Lean worker was already running.

## Reproduce

Run from a trusted checkout with full history for the acf222dd comparison.
The benchmark command now builds the additional rank_limit rule too.

~~~sh
python -m examples.guarded.bench
python -m examples.guarded.limits
python -m examples.guarded.clip
~~~
