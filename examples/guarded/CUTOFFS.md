# Verified rank cutoffs for repeated queries

Use the existing `rank_limit` rule for a Python loop matching
[first_excess](../../isc/rules/rank_limit/source.py). Use
[RankExact.cutoffs](../../isc/RankExact.lean) inside Lean when the search
runs over the full support with nonnegative budgets. The worker also
handles signed budgets, reversed dimensions, arbitrary exclusive stops,
and explicit checks of proposed answers.

~~~python
from math import comb
from isc import Suite
from isc.rules.rank_limit.source import first_excess

with Suite(strict=True, only=['rank_limit']) as suite:
    f = suite.wrap(first_excess)
    args = (8, 10**9, 4*10**9+1, comb(10**9+8, 8)//200)
    assert f.try_fast(*args) == 1947336736
    assert f.check(1947336736, *args) == 1947336736
    assert f.check(1947336735, *args) is None
~~~

The answer is the first rank whose cumulative count strictly exceeds
the budget. The stop itself means no crossing. For the two-sided untied
1% example the last significant U is one less. Use `try_fast` or
`try_many` to handle refusal explicitly on large jobs. Calling an ordinary
wrapped function on refusal may start the original exhaustive enumeration.
The separate runtime observation API still has conservative replay limits.

## What Lean verifies

* [Rule.lean](../../isc/rules/rank_limit/Rule.lean) proves the returned
  integer agrees with filtering the enumerated subsets on every guarded
  request. The guess uses an integer approximation to the distribution of
  a sum of independent uniforms. Its accuracy plays no role in the proof.
  Budgets equal to the total count divided by 40 or 200 with integer
  truncation can reuse the corresponding quantile.
* The periodic path uses [the shift trial's interpolation proof](../shift/Blue.lean)
  with the worker's prefix API. [Assembly](../../isc/rank_exact.py) selects
  the unique product-through-interpolation section. Keep that source file
  with the SDK. Changed section markers cause a build failure. The complete
  generated source is hashed and Lean checks it afresh on a cache miss.
  The worker checks the candidate and its predecessor where applicable.
  Failure invokes bisection with the same exact count function. The public
  [proposal checker](../../isc/rules/rank_limit/Check.lean) uses the same
  acceptance proof and returns no answer on a miss.
* With dimensions sorted as m ≤ n, the additional guard covers m from
  2 through 8, n at most one billion, and stops from 512 through
  8,000,000,001. The periodic path is mandatory for admitted requests
  beyond the dense limit. Inside that limit it is selected in this range
  for positive budgets when m ≤ 6 or n ≥ 512. The initial interpolation
  row has at most 7,560 entries. Difference rows and arbitrary-precision
  integers occupy additional memory. These jobs never request a dense
  table from the batch planner.
* Otherwise admission requires nonnegative dimensions and stop and
  (m+1) × stop ≤ 2,000,000. A speculative prefix may use at most half
  the original width. If its last count crosses, monotonicity lets the
  search clamp all later probes to that endpoint, even on an overshoot.
  An undershoot builds the original table. The combined widths are at
  most 1.5 times the original. Existing shared dense hits still work.
  These bounds describe lengths. Time and memory costs vary.
* [FixedMemo](../../isc/FixedMemo.lean) proves that every read equals
  evaluation of its pure builder, including indices beyond the cache.
  Only fixed dimensions and constants enter these caches. Bind each
  specialization as a top-level constant so Lean can reuse the closure.
  Rebuilding a memo per query also passes the correctness proof.

Trust still includes the Python binding to the source model, protocol,
toolchain, local build cache and host. The proof establishes algorithmic
equivalence. Statistical coverage and the absence of ties require separate
justification. The archived shift solvers are unchanged.

## Replay

Run from the SDK checkout with Python 3.12, Lean 4.35, leanc and a C++
compiler. The benchmark pairs its own driver with the checkout selected
by PYTHONPATH. Point BASE at an unmodified checkout of 216a19a.

~~~sh
python3 rank_limit_test.py
python3 rank_exact_test.py
python3 sdk_test.py
python3 sharing_test.py
python3 site_test.py
driver="$PWD/examples/guarded/cutoffs.py"
(cd "$BASE" && PYTHONPATH=. python3 "$driver" --baseline) > /tmp/before.json
PYTHONPATH=. python3 "$driver" > /tmp/after.json
~~~

[Tests](../../rank_limit_test.py) include forced low and high guesses, the
21 archived boundaries with both dimension orders, 320 edge cases and
640 varying-size jobs from the original shift benchmark. The
[benchmark](cutoffs.py) checks all answers, includes both worker and
standalone transport, rotates method order and records nine samples
after warm-up. Single calls use the lower half of the support. Batch
calls use the full support. The Python and native-option baselines
rebuild a plan per job using integer bisection. Their internal period
cache may be warm. Reused native prefixes are timed separately.

## Measurements

One x86-64 Linux guest with an AMD EPYC 9V74, Python 3.12.14 and Lean
4.35.0. [Before](cutoffs-before.json) is 216a19a and
[after](cutoffs-after.json) is 86d5527. Each file records the generated
source hash, compiler, build cost, warm-up and samples. Runs on the two
checkouts were sequential. Expect scheduling noise, particularly below
a millisecond. The guarded worker build without its disk cache rose from
7.16 to 10.16 seconds. The following times exclude compilation.

Median milliseconds per batch of changing sample sizes. The last line
sums the medians, so it describes a fixed mix of 640 jobs. The standalone
column measures the same public Lean API and driver on both checkouts.
The general worker also supports arbitrary exclusive stops and explicit
proposals. Its batch timings include Python binding and transport.

| m | Jobs | Divisor | Old standalone | New standalone | New worker | Python plans | Native option |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 64 | 40 | 0.121 | 0.179 | 0.684 | 1.493 | 1.533 |
| 5 | 128 | 200 | 0.603 | 0.682 | 2.076 | 7.309 | 5.454 |
| 6 | 32 | 40 | 0.756 | 0.708 | 1.297 | 5.176 | 1.733 |
| 7 | 256 | 200 | 5.240 | 2.893 | 5.767 | 63.307 | 37.911 |
| 8 | 128 | 200 | 10.248 | 6.600 | 7.037 | 52.191 | 233.811 |
| 8 | 32 | 40 | 8.131 | 0.698 | 1.494 | 173.820 | 2.832 |
| Total | 640 | | 25.099 | 11.761 | 18.355 | 303.296 | 283.273 |

The standalone gain was 2.13× overall, concentrated at m = 7 and 8.
For the first 128-job batch at m = 8, including the initial table build,
the new standalone call took 11.34 ms. The next 32-job batch could
already reuse that table. The first two small standalone workloads got
slower. Use warm measurements only when a process really persists.

Median microseconds per single call at n = 17,000, budget = total / 200
rounded down. The first worker column measures the first call for each
dimension in an already launched new worker. Native reuse times bisection
on a prepared prefix. An application with identical repeated requests
should also consider caching the final answer.

| m | Old warm | First new | New warm | Python rebuilt | Native rebuilt | Native reused |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 526.45 | 828.48 | 94.68 | 26.95 | 65.53 | 8.80 |
| 3 | 1161.69 | 245.36 | 100.31 | 33.12 | 103.59 | 7.85 |
| 4 | 2395.97 | 284.70 | 111.22 | 35.63 | 148.38 | 7.94 |
| 5 | 3207.74 | 604.12 | 107.17 | 55.29 | 200.88 | 7.68 |
| 6 | 13911.44 | 371.32 | 173.15 | 176.33 | 812.39 | 10.61 |
| 7 | 28723.88 | 2636.07 | 221.80 | 267.29 | 1184.01 | 14.43 |
| 8 | 55683.86 | 6404.20 | 304.27 | 387.36 | 1572.34 | 15.53 |

The worker gained 5.6–183× over its own warm predecessor. A reused
native prefix still wins these single calls. The 9 × 8,000 and 12 × 2,000
controls cross beyond half the allowed prefix, outside the periodic path.
They still take 28.05 and 12.85 ms warm, versus 0.61 and 0.30 ms rebuilding
native prefixes. Keep those native routes where performance dominates.
These timings cover cutoff selection only. They exclude data ranking,
sorting pairwise differences and computing complete intervals.

## Changing sizes and less common budgets

Run `python3 -m examples.guarded.cutoff_mix` for a
[stronger Python control](cutoff_mix.py). It caches a continuous quantile
by short dimension and divisor, checks both neighboring counts using the
Python sum plan, and falls back to integer bisection on a miss. The Python
control has no Lean proof. Each route receives the same precomputed
integer budgets. Python plan construction, worker transport and response
decoding are timed. Only the explicit final-answer cache sees duplicate
requests.

All 3,100 jobs agreed in the [recorded run](cutoff-mix.txt), including
warm-up. The batched worker beat Python bisection in nine of ten mixes.
Python prediction beat the batch worker in seven, including all five
mixes of uncommon divisors. At m = 8 near n = one billion, with divisor
200, the batch worker took 110 µs per query and Python prediction took
115 µs. With mixed divisors those figures were 526 and 283 µs.
Small differences can change with scheduling. Benchmark on the intended
mix and keep final-answer caching for identical requests.
