# Exact Mann–Whitney tails for very unequal samples

Two timings against 17,000. Eight positive examples against a billion negatives. When all ranks are distinct and labels are exchangeable under the null, each subset of ranks of the smaller size is equally likely. [Integer Search Compiler](https://github.com/scottleibrand/integer-search-compiler) now compiles that count without making its storage grow with the larger sample. The implementation extends standard Gaussian-binomial and restricted-partition methods. We make no priority claim for the mathematics.

**Results.** On three unbalanced inputs, replacing just SciPy's exact probability calculation accelerated a first test by **19–69×**. We also found a reproducible threshold reversal in ASV's performance comparisons. For ASV-sized inputs a simpler direct recurrence is generally preferable. The methods here require untied samples. They do not justify a statistical test on correlated, censored or otherwise nonexchangeable data.

## Use it

Run from the repository root. No packages are needed to work from a known U statistic. For a first sample x and second sample y, U counts pairs with x greater than y. For rank-only input, the caller is responsible for the absence of ties.

~~~sh
PYTHONPATH=.:examples/exact_ranks python3 -B - <<'PY'
from fractions import Fraction
from ranks import distribution, probability, critical, two_sided
plan = distribution(8, 10**9)
print(plan.total, plan.period, len(plan.table))
print(critical(plan, Fraction(1, 100)))  # 1947336735
print(two_sided(3, 21, 0))  # 1/1012 from a single short tail
PY
~~~

[The example API](ranks.py) also includes test(x, y), a narrow two-sample helper for finite, one-dimensional NumPy float64 inputs. It checks for ties. It has no batching, tie correction, missing-data policy or general SciPy compatibility. The compiler is pure Python here with optional NumPy table construction.

## SciPy and the cost of a first query

[SciPy #19692](https://github.com/scipy/scipy/issues/19692) reports a pipeline with 2 against 17,000 and a 1% threshold. [SciPy #14622](https://github.com/scipy/scipy/issues/14622) used 5 against 5,000. [Lodestar #814](https://github.com/CyrilB1531/lodestar/issues/814) discusses 8 against 2,500. These issues are closed. We used their sample sizes with seeded continuous data, retaining the two fixed observations in #19692. We did not reproduce historical memory failures or benchmark Lodestar itself.

| Smaller × larger | SciPy first | Same SciPy frontend with compiled tail | Speedup | Standalone helper first | SciPy repeat | Helper repeat |
|---|---:|---:|---:|---:|---:|---:|
| 2 × 17,000 | 191.16 ms | 2.77 ms | 69.0× | 0.96 ms | 3.26 ms | 0.92 ms |
| 5 × 5,000 | 61.72 ms | 1.34 ms | 45.9× | 0.30 ms | 1.38 ms | 0.26 ms |
| 8 × 2,500 | 24.63 ms | 1.30 ms | 19.0× | 0.48 ms | 1.17 ms | 0.16 ms |

[Raw timings and exact fractions](results/timings.jsonl) · [Benchmark](replay.py). Median of seven alternating rounds on a shared AMD EPYC 9V74 Linux x86-64 machine, CPython 3.12.14, NumPy 2.3.5, SciPy 1.17.0 and one OpenBLAS thread. First means distribution caches cleared with libraries imported. Repeats use exactly the same data. The benchmark temporarily replaces only SciPy 1.17.0's private per-thread survival-function object and restores it after each measurement. All input handling and ranking in that comparison still run through scipy.stats.mannwhitneyu. Use the example API in applications. The private hook is only for benchmarking. U agreed exactly and p-values agreed within 5e-11 relative tolerance.

### Is the algorithm itself faster than a native control?

The [C++20 control](linear.cpp) directly builds a truncated cumulative Gaussian binomial with a linear pass per small-sample observation, using two buffers and unsigned 128-bit integers. The driver verifies a spare bit before adding. These comparisons start from U, include plan construction on the Python side and include allocation on the C++ side. Both exclude input ranking, program builds and imports. Every exact count matched.

| Shape | C++ direct prefix | Compile and query | Query existing plan |
|---|---:|---:|---:|
| 8 × 2,500 | 62 µs | 336 µs | 22 µs |
| 5 × 100,000 | 2,327 µs | 152 µs | 16 µs |
| 8 × 100,000 | 3,536 µs | 377 µs | 58 µs |
| 8 × 200,000 | 4,094 µs | 403 µs | 58 µs |
| 5 × 1,000,000 | 35,996 µs | 137 µs | 18 µs |

The direct control wins on the small 8 × 2,500 cold query. The largest observed **262×** comparison is for a known U on 5 × 1,000,000. Ranking that million-item input in the standalone helper still took around 110 ms including the test. The speedup does not apply to that entire operation. A direct formula is available for the two-observation case, too.

## A billion positions without a billion-element array

For m ≤ n choose m zero-based positions in 0 through m+n−1. Their sum minus m(m−1)/2 is U. The [sum compiler](../../finite/SUMS.md) obtains a cumulative count from a rational generating function. At m=8 the period is 840 and the table holds 7,560 integers. An input-size change updates numerator shifts and reuses that table. This is useful for planning thresholds and evaluating existing ranks. It does not rank a billion raw observations.

At m=8 and n=1,000,000,000 the largest lower-tail U passing a two-sided 1% test is **1,947,336,735**. With no ties this also gives a null cutoff for ROC AUC via U/(mn). For higher scores favoring positives the symmetric upper cutoff is 6,052,663,265 / 8,000,000,000. An ordinary prefix recurrence up to the lower cutoff alone would need almost 1.95 billion positions per row. Computing the exact threshold need not enumerate them.

[21 exact boundaries](results/boundaries.csv) include both adjacent cumulative counts and the total number of labelings. [An independent check](boundaries.py) uses Bostan–Mori coefficient halving, multiplying by the denominator at −z and keeping only the even or odd coefficients dictated by the requested index. It shares the generating-function identity but uses no period table. Each row verifies with integers that 200 times the lower count is at most the total and 200 times the next count exceeds it. [Small exhaustive checks](check.py) compare every U and all three alternatives against subsets on 72 shapes.

## ASV performance regressions

[ASV](https://github.com/airspeed-velocity/asv) compares benchmark samples. Its [statistical test](https://github.com/airspeed-velocity/asv/blob/23212850c16652cca6e509b3b08c157e9639009e/asv/_stats.py) uses a strict p < 0.002 threshold in is_different and changes to a normal approximation when either sample has more than 20 entries. This can reverse a decision when every additional timing reinforces the observed separation.

Take three timings 0.98, 1.00, 1.02. Compare them with n timings starting at 2.00 and increasing by 0.01. All values are distinct and U is zero.

| n | ASV automatic p | ASV flags difference | Exact two-sided p |
|---:|---:|:---:|---:|
| 20 | 0.00112931 | yes | 2/1,771 |
| 21 | 0.00596780 | no | 1/1,012 |
| 100 | 0.00326372 | no | 2/176,851 |

The [ASV 0.6.6 table replay](asv_compare.py) uses asv-runner 0.3.2 to compute summary statistics and ASV's own `Compare.print_table` at factor 2 with raw samples. The [output](results/asv-compare.log) marks the 2.09× slowdown at n=20 with a plus. At n=21 it prints ~2.10 and returns `worsened=False`. These are constructed samples. This exercises the comparison logic without launching a benchmark or reading a user's history.

At U=0 the exact probability is just twice the reciprocal binomial coefficient. The observation goes beyond complete separation. Across 1,600 sample-size pairs reaching ASV's U-test branch for m=2…8 and n=21…250, 1,587 had different rejection boundaries. All changes in this grid were conservative. These are counts of **sample-size pairs**. They give no estimate of the percentage of real benchmarks affected. For 5 × 100 the lower cutoff rises from 44 to 59, and 133,672 of 96,560,646 equiprobable labelings change decision. No real regression rate is inferred.

[Full boundary audit](results/asv.csv) · [Pinned ASV replay](asv_replay.py) · [Measurements](results/asv.jsonl). For each cutoff we ran the actual is_different code at the boundary and just beyond it, checking the exact probabilities against an independent direct prefix recurrence. Each CSV entry counts disagreeing labelings under a continuous exchangeable null. Comparisons below ASV's minimum sample guard and its confidence-interval fallback are excluded.

At 5 × 64 the compiled exact call took 109 µs against 22,980 µs with ASV's exact recursion and 22 µs for its default approximation. The simple Python prefix control took 24 µs. These are medians over seven rounds at U = floor(mn/5), clearing the count caches. All methods used ASV's pair counting. For maintainers, the short prefix recurrence is the best first experiment for this range. The large-unbalanced compiler is more useful for much larger samples. Changing the test's cutoff is a separate policy decision.

### How much work does an exact comparison need?

The new [one-shot count](../../finite/SUMS.md#a-single-ordered-sum-query) stops at the observed lower-tail U. The [Lean proof](../../finite/RankTail.lean) checks the recurrence and row cutoff against enumeration for arbitrary sample sizes. It also checks transposition and reflection. The statistical choice of test and the Python implementation remain separate.

| Samples | ASV auto | ASV exact | Full plan | One-shot exact | Simple exact control |
|---|---:|---:|---:|---:|---:|
| 3 × 20 | 564 | 577 | 20.8 | 5.5 | 4.4 |
| 3 × 21 | 3.2 | 638 | 18.4 | 5.0 | 4.1 |
| 5 × 64 | 18.6 | 25,666 | 104.5 | 38.8 | 28.6 |
| 8 × 64 | 43.9 | 80,392 | 205.0 | 78.6 | 62.0 |

[New measurements](results/asv-one-shot.jsonl) in microseconds, medians over 25 rounds rotating the order, same inputs as the earlier seven-round comparison, CPython 3.12.14 with site packages disabled. All five include ASV's pair counting and start with count caches cleared. ASV auto uses exact recursion on the first row and the normal approximation on the others. The simple exact control is faster than building a general plan or calling the new API here. A dependency-free implementation is a practical option for ASV. The one-shot path is 2.6–3.8× faster than the full compiler plan in this run. All three integer methods agreed at the audited boundaries on the 1,600-shape grid.

## Reproduce

Run from the repository root. The first two checks require Python 3.10+ only. Use the versions above and GCC 14.2 for the timed comparison. The ASV replay checks the digest of the pinned upstream Python module before importing it. It does not require an ASV installation.

~~~sh
export PYTHONPATH=.
export OPENBLAS_NUM_THREADS=1
d=examples/exact_ranks
python3 -B -S "$d/check.py"
python3 -B -S "$d/boundaries.py" > /tmp/isc-boundaries.csv
diff -u "$d/results/boundaries.csv" /tmp/isc-boundaries.csv
python3 -B "$d/replay.py"
curl -fL https://raw.githubusercontent.com/airspeed-velocity/asv/23212850c16652cca6e509b3b08c157e9639009e/asv/_stats.py -o /tmp/isc-asv-stats.py
python3 -B -S "$d/asv_replay.py" /tmp/isc-asv-stats.py /tmp/isc-asv.csv
diff -u "$d/results/asv.csv" /tmp/isc-asv.csv
# Optional table check with asv==0.6.6 and asv-runner==0.3.2 installed
python3 -B "$d/asv_compare.py"
~~~
