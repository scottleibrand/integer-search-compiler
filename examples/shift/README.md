# Exact two-sample shift intervals in Lean

[Agent brief](brief.md) · [Blind entry](Red.lean) · [SDK entry](Blue.lean) · [Scored timings](results.json) · [Complete intervals](batch.json) · [Lean SDK API](../../isc/RankExact.lean)

**The SDK-assisted agent won the cutoff benchmark. Both agents found the core
mathematics and completed general Lean proofs.** The advantage largely
disappeared on complete intervals. The practical use case for the code is
generating many exact critical values for different sample sizes or serving
many queries from one periodic count table.

## Results

Linux x86-64, compiled Lean 4.35.0, median milliseconds. Columns refer to the
original submissions. Each row is a fresh batch. Timing noise is substantial,
especially for millisecond-scale cases. This is a single paired experiment.

| m | n range sampled | Nominal level | Jobs | Blind | SDK |
|---:|---:|---:|---:|---:|---:|
| 3 | 200–900 | 95% | 64 | 0.021 | 0.064 |
| 5 | 1,500–2,150 | 99% | 128 | 0.395 | 0.469 |
| 6 | 200–3,200 | 95% | 32 | 0.985 | 0.764 |
| 7 | 4,000–6,000 | 99% | 256 | 12.177 | 4.634 |
| 8 | 17,000–20,000 | 99% | 128 | 30.998 | 13.041 |
| 8 | 800–1,600 | 95% | 32 | 14.664 | 5.652 |
| **Sum of medians** | | | **640** | **59.241** | **24.625** |

The SDK entry was 2.41× faster by the predefined score. It won four batches.
The blind entry won the two smallest by duration. Peak process RSS was
19,504 KiB blind and 17,556 KiB assisted. Both finished in under eight minutes
(7m41s and 7m35s self-reported). Token counts were unavailable.

| Complete interval workloads | Blind ms | SDK ms | Direct recurrence ms |
|---|---:|---:|---:|
| 32 nested windows, m = 6 | 112.96 | 111.12 | 143.57 |
| One 8 × 17,000 interval | 66.37 | 66.10 | — |
| Archived timings, 7 × 7 | 0.028 | 2.539 | — |

The full application still constructs and sorts every pairwise difference.
On the 32-window example the cutoff work alone is under 1 ms. There is no
meaningful demonstrated advantage over the blind agent on complete intervals.
A deployment that already has a fast rank solver should measure that larger
cost first. No R runtime comparison or upstream change was made.

Both agents independently used finite differences and Newton interpolation
in residue classes to recover counts beyond a short initial table, with exact
numerator corrections for finite samples. Red switched between a dense table
and interpolation, using previous queries to predict the next cutoff. Blue
reused SDK proofs and proposed a cutoff from a continuous approximation,
then checked the adjacent exact counts or bisected. The proof holds for
arbitrary guesses. The trial does not isolate which difference caused the
timing result. It does show a capable agent could derive this mathematics
and verify it unaided given a precise specification.

## Use the verified implementation

After the trial we added [public wrappers](../../isc/RankExact.lean) around
Blue. For small problems they skip periodic setup when the combined full
prefix lengths fit in the initial interpolation table. The archived 7 × 7
case fell to 0.024 ms in a [separate replay](sdk.json). This heuristic has
no effect on the proof or the original competition results. To repeat the
post-trial checks run `python3 bench.py SDK` here.

From the project root the following emits self-contained Lean source for
integration into a verified program. The Python entry is
`isc.technique('certified_ranks')()`.

~~~sh
python3 -m isc.rank_exact > /tmp/Ranks.lean
cat >> /tmp/Ranks.lean <<'LEAN'
#eval RankExact.counts 2 [(3,0),(3,2)]     -- some [1, 4]
#eval RankExact.cutoffs 2 [(3,0),(3,2)]    -- [0, 2]
#eval RankExact.intervals [1,2] [[4,5,6,7]] 15  -- [some (-6, -2)]
LEAN
lean -j2 -DwarningAsError=true /tmp/Ranks.lean
python3 rank_exact_test.py
~~~

* `counts m [(n,k),…]` gives cumulative counts through U = k. For m > 9
  it returns none to guard against rapid period growth. At m = 8, one
  initial table of 7,560 entries suffices regardless of n. Large-count
  regression tests include n = one billion.
* `cutoffs m [(n,b),…]` returns first ranks above integer budgets. It uses
  the direct recurrence for m > 9, which may be prohibitively expensive.
  Keep the smaller dimension first and check resource use before a large job.
* `intervals x ys d` gives a result for each comparison sample in ys.
  Use signed integer measurements, with d = 40 or 200 for the examples.
  Use d ≥ 3. The proof covers algorithmic equivalence for any inputs. The
  statistical interpretation requires the assumptions below.

The [worker and standalone comparison](../guarded/CUTOFFS.md) measures
a later change to the wrappers. They now retain fixed table and guide
constants across calls within one process. The original submissions and
archived timings above are unchanged.

## What is being computed

For two independent samples of size m and n, a nonparametric location-shift
interval can be obtained from the ordered differences xᵢ − yⱼ. See the untied,
two-sided branch of [R's wilcox.test](https://github.com/wch/r-source/blob/trunk/src/library/stats/R/wilcox.test.R)
and the [R documentation](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/wilcox.test.html).
Exact critical values cost real time when many comparisons have different sample
sizes. [SciPy #19692](https://github.com/scipy/scipy/issues/19692) illustrates
such imbalances for the underlying rank test. The workloads here are constructed
to exercise the interval calculation. We have no evidence about the frequency
of these particular batches in user projects.

Write N = binomial(m+n,m). Under the continuous common-shift null, assume
each of those assignments of ranks is equally likely. Let C(k) count assignments
with Mann–Whitney U ≤ k. For a positive tail divisor d > 2, set b = floor(N/d)
and r = the first k with C(k) > b. Divisors 40 and 200 give nominal 95% and
99% two-sided intervals. Equality at the budget is allowed. For r > 0 take
differences r and mn−r+1 in **one-based** order. For r = 0 return the
unbounded interval. This uses exact integer arithmetic. R's floating tolerances,
tie procedures, estimates and other options are outside this calculation.

Inputs for the sample-level function are integer measurements in a common
unit. Require nonempty samples, a valid divisor and the applicable statistical
model. The caller must assess exchangeability and ties. The proof does not
justify rounding measurements to force these assumptions.

## Independent agent trial

* Two fresh agent contexts received the same [brief](brief.md) and
  [enumeration specification](Spec.lean). The spec exposes exhaustive rank
  choices and the first-crossing objective. It includes no efficient solver.
  Red had no repository access in its instructions. Blue could also read
  [the SDK at db8d71e](https://github.com/scottleibrand/integer-search-compiler/tree/db8d71e).
  They used separate directories on the same machine with no feedback.
  Isolation was by instructions and fresh context. There was no security sandbox separating agents.
* Each had eight minutes of wall time with the same model and Lean 4.35.0.
  Neither saw the [held-out inputs](trials.py) or the other's submission.
  The [scoring rule](protocol.txt) was fixed before inspecting either submission.
  This measures one pair of agents on a proof-required task. It does not
  estimate average coding productivity or the best speed of unrestricted C++.
* The judge checked 521 tiny jobs by direct enumeration, including empty axes
  and budgets beyond support. For larger sizes an independent Python oracle
  expands the denominator of the cumulative Gaussian binomial and uses
  inclusion-exclusion over the numerator shifts. It checks both sides of
  every reported crossing. Each timed solver must return all ranks in order.
  Six distinct batches contain 640 jobs. Single-query and sample-level tests
  are separate. Five native Lean trials after warmup, serial and shuffled,
  time each complete solver call including setup. Process startup, file I/O,
  parsing, output formatting and proof checking are excluded.
* Sample-level checks use seven recorded [runtime measurements](../runtime/results.json)
  per implementation, a tiny unbounded case, exact equality at the budget and
  a seeded 8 × 17,000 case. The recorded data exercise the calculation only.
  They cannot establish independent sampling or a statistical speed claim.

## Lean scope

[Interval.lean](Interval.lean) proves the fast cardinality equals the exhaustive
count, the crossing corresponds to the rational budget at every rank, and
the sorted differences form an ordered permutation with the correct endpoint
indices. It proves that substituting a certified solver throughout the batch
agrees with the exhaustive interval definition. [Coverage.lean](Coverage.lean)
reuses [rank reflection](../../finite/RankTail.lean) to prove that the boundary
does not exceed the midpoint, both tails have equal size and their combined
mass is at most 2/d under the rank model. The compiled [driver](Driver.lean)
instantiates the equivalence theorem with the very solver it calls.

The mathematical functions use unbounded Lean integers. The operating system,
toolchain, Lean kernel, native compilation, driver I/O, timing harness and
independent Python test oracle are trusted or tested. The theorem does not
model a statistical package, observed wall time or sampling assumptions.

## Reproduce

From this directory with Lean 4.35.0 (including leanc) on PATH, Linux and
Python 3.12, run the following. The benchmark writes results.json.

~~~sh
bash certify.sh
python3 bench.py
~~~

To build and run the standalone solver in a new directory, replace SDK by
the desired certified entry.

~~~sh
python3 bench.py --build SDK /tmp/shift-demo
echo '0 2 3 0 3 2' | /tmp/shift-demo/SDK
echo '1 2 15 1 2 4 5 6 7' | /tmp/shift-demo/SDK
~~~

Each response starts with elapsed nanoseconds. The first command after building
uses mode 0 followed by m and successive (n, budget) pairs. It returns [0, 2].
The second uses mode 1 followed by m, divisor, m nonnegative observations
from the first sample and all remaining observations from the second. It
returns [-6, -2]. An empty result in mode 1 denotes an unbounded interval.
Use trusted well-formed lines only. For signed values call the Lean API
directly or add a common offset to both groups before using this driver.

### Separate controls

`python3 bench.py Direct` checks a conventional dynamic program which
builds a fresh cumulative rank table for every n. It uses the SDK's
[verified recurrence](../../isc/RankPrefix.lean). The control is outside
the head-to-head. It exceeded the 20-second limit during warmup of batch 4,
so [the report](control.json) has no aggregate time. A preliminary run of
that case took 18.4 s. No ratio is inferred from the timeout.

`python3 batch.py` times the entire interval computation on batch 2's
32 sizes using prefixes of one seeded reference sample. The nested estimates
are dependent. This additional check includes computing budgets, choosing
cutoffs, generating all pairwise differences, sorting and selecting the
endpoints. It excludes building the input lists. The independent oracle
checks all 64 endpoint values in every run. This separate workload was
added after the scoring rules were set and has no effect on the winner.
