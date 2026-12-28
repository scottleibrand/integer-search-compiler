# SDK application trials

**Use shared signed-rank rows for repeated exact Wilcoxon workloads with
different sample sizes.** On this machine the tested SDK path won at the
largest batch size against freshly built controls. If all row sizes are
already cached, keep using the cache. For ASV the simpler NumPy control was
at least competitive. For independently checked rank cutoffs, budget for
verification even with a fast proposer.

The tests used installed SciPy 1.17.0, NumPy 2.3.5 and pinned ASV source on
Linux x86-64, CPython 3.12.14. Inputs are constructed. These are complete
library calls or the specifically named kernels. No production trace or
user adoption is implied. Comparisons cover the controls below, without a
claim about every implementation.

## Signed ranks in SciPy

[Batch driver](batch.py) · [Raw nanoseconds](batch.json) ·
[Individual calls](individual.json) · [Cold builds](startup.json)

Each batch is a single scipy.stats.wilcoxon call on 16 shuffled rows, using
axis=1, method='exact', nan_policy='omit'. After dropping missing entries
the rows have distinct absolute differences and no zeros. Sample sizes
range from maximum minus 15 through maximum. The adapter shares the
distribution recurrence across all 16 sizes, saving copies only at
requested rows. Symmetry allows calculation of the left half of each row.
The wrapper copies retained rows to avoid cross-call mutation.

| Maximum pairs | Original | Independent SDK rows | Shared NumPy | Shared full C++ | Shared half C++ via Site | Primed cache |
|---|---:|---:|---:|---:|---:|---:|
| 50 | 7.89 | 6.06 | 5.63 | 5.52 | 6.01 | 5.83 |
| 200 | 33.41 | 8.06 | 8.75 | 7.14 | 8.26 | 5.52 |
| 500 | 592.96 | 42.75 | 46.17 | 18.71 | **14.21** | 8.77 |

Milliseconds per call. Medians of seven randomized rounds after warm-up.
Fresh shared controls include finding sizes, preparation, and row copies.
The primed control keeps all rows before timing and gives each consumer
a copy. On the largest case the whole-call gain is **41.7× over SciPy,
3.25× over shared NumPy and 1.32× over shared full native**. Most savings
come from avoiding repeated work. At smaller sizes prefer the simpler
shared control. The cache costs memory proportional to all retained rows.

A single call with 500 pairs took 23.91 ms upstream, 2.83 ms via Site,
5.16 ms with a full native kernel and 0.80 ms with a primed table.
[Startup](startup.py) adds 663 ms for a new C++ build and binding or 37–41 ms
in a fresh process with a compiled library available, with imports excluded.
These costs are outside the warm tables. A new build wipes out the savings
from a single 16-row batch. Reuse the adapter.

The workload intentionally selects the exact method. SciPy's automatic
choice can instead use an asymptotic approximation on large samples.
The benchmark changes only the internal distribution builder during each
test and restores it immediately in a single process. Applications should
use an explicit, version-tested adapter. No global patch is installed by
the SDK. The statistical assumptions of the test do not change.

The two native paths matched all original probability array bytes for
sizes 0–100, 128, 197, 256, 500, 999 and 1000. Full calls compared both
statistics and p-values. The [Lean proof](../../isc/Statistics.lean) covers
symmetry and read bounds assuming a commutative finite averaging operation.
The Python binding, numerical rounding, vectorization and C++ memory
accesses rely on inspection and tests.

## ASV benchmark sample comparison

[Driver](apps.py) · [Control versions, fingerprints and timings](individual.json)

Use the real mann_whitney_u function with its existing exact/normal choice
and tie handling. Optimize just the nested win/tie counter. The SDK refuses
small products and nonfinite or unsupported values. For repeated values
it can group comparisons with their multiplicities. Other cases use ordered
lookup. No arithmetic is applied to the timing values.

| Samples per arm / possible values | ASV | SDK | Bisect | NumPy |
|---|---:|---:|---:|---:|
| 20 / 1,000 | 688 | 686 | 659 | 711 |
| 100 / 100,000 | 244 | 30 | 24 | 20 |
| 1,000 / 100,000 | 26,780 | 388 | 400 | 324 |
| 1,000 / 5 | 33,993 | 303 | 297 | 251 |
| 3,000 / 5 | 290,162 | 618 | 986 | 554 |

Microseconds per complete call, median of nine after warm-up. Each result
includes conversions. ASV's default exact case at 20 benefits little.
**Park this as a performance target.** The big ratios at unusually large
sample sizes do not establish a competitive advantage. The Lean lemmas
cover grouping and strict comparisons on integers. Floating-point inputs
and the adapter are tested, without claiming an end-to-end proof.

## Independent proposals and worker overhead

[Rank experiment](crossing.py) · [Site receipt, samples and maxima](crossing.json)
· [IPC experiment](overhead.json)

Tested all seven 1% boundaries at n=17,000, plus mixed budget queries.
For eight ranks the first crossing is 33,095. Checking the result of a
retained native proposal took 17.50 ms including proposal and transport,
versus 48.61 ms for the full Lean search. Rebuilding the native table and
checking took 18.84 ms. Across seven shapes the retained and checked path
was 2.78–5.82× faster than direct Lean. Verification alone and combined
medians are timed separately. The retained table without independent
verification took 30 µs and complete native table preparation plus search
took 1.87 ms. Select checked proposals when independent assurance matters.

The separate five-plugin build took 5.60 s cold and 111 ms reusing its
private cache. Sending 1,024 distinct affine queries together took 4.58 ms
versus 47.13 ms one at a time. A direct Python formula took 0.24 ms. This
is a transport improvement over an already running verified worker.

## Reproduce

Use a trusted checkout. The ASV file is checked by SHA-256 before import.
Keep Python assertions enabled. Timings vary with CPU and load.

~~~sh
curl -fL https://raw.githubusercontent.com/airspeed-velocity/asv/23212850c16652cca6e509b3b08c157e9639009e/asv/_stats.py -o /tmp/isc-stats.py
python -m isc scan /tmp/isc-stats.py
python -m examples.sites.apps /tmp/isc-stats.py
python -m examples.sites.batch
python -m examples.sites.startup
python -m examples.sites.crossing
python -m examples.sites.overhead
python site_test.py
~~~
