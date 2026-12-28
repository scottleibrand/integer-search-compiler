# Grouped binary thresholds

For a fixed grid or scikit-learn's TunedThresholdClassifierCV use the
[grid adapter](../grid/README.md), including for cutoffs between observations.

Use this adapter when a classifier is evaluated at **every observed score**.
Sort the observations once and count positives strictly before each tied
group. The group starts give the number of observations strictly below the
threshold. Subtraction gives all four confusion counts. For n observations
and u unique scores this replaces u scans of n observations with one sort
and linear work, using O(n) temporary space. For one fixed cutoff just count
directly.

~~~python
import isc
import numpy as np

y = np.array([1, 0, 0, 1])
s = np.array([0.9, 0.5, 0.1, 0.5])
rows = isc.technique('thresholds')(y, s)
if rows is not None:
    print(rows.thresholds, rows.tp, rows.fp)
    # Reuse the counts for a different objective, e.g. false-positive budget.
    eligible = rows.thresholds[rows.fp <= 1]

cut = isc.technique('maximin')(y, s)
if cut is None:
    # Supply your actual fallback here.
    from examples.sweep.reference import select
    cut = select(y, s)
~~~

* Rows are in ascending order. Predict positive at score **≥** cutoff.
  Output fields are tn, fp, fn, tp and thresholds. No infinity sentinel or
  pruning of collinear points. All observations at the cutoff are positive
  predictions. These are unweighted counts.
* The built-in objective maximizes the smaller of recall and specificity,
  then their arithmetic mean, then prefers the lowest cutoff. An absent
  class gets a rate of zero. The computation keeps the rounded division and
  addition order of [the baseline](reference.py).
* Requires NumPy. Pass exact one-dimensional NumPy arrays of equal nonzero
  length at most 2^53, native boolean or integer 0/1 labels, and finite native
  float32 or float64 scores. Negative zero declines to preserve the original
  representative of a tie. Unsupported requests return None. Test with
  `is None` since zero is a valid answer.
* For custom objectives reuse the rows. Check threshold order, missing
  classes and ties against the original. Weighted examples and arbitrary
  policy changes need separate review.

## Discover and test

~~~sh
python -m isc scan examples/sweep/reference.py
python sweep_test.py
lean -DwarningAsError=true isc/Sweep.lean
python -m examples.sweep.bench
~~~

For the exact reference shape the scanner reports
`explicit_adapter=maximin_threshold`. Opt in with `site = isc.Site(select)`
and call `site(y, s)`. This needs scikit-learn for the original callable.
Keywords, stale bindings and declined inputs route to the original. Inspect
`site.stats` and `site.receipt(revision)`. Changed comparisons, weights, or
tie rules do not qualify. The broader `--opportunities` scan only produces
leads. The direct catalog functions require no scikit-learn.

[Lean model](../../isc/Sweep.lean) starts with individual binary observations
in arbitrary order. Given a sorted permutation of their score ranks, it proves
that group starts produce exactly the distinct cutoffs in increasing order,
the four counts at each cutoff equal direct recounts, counts stay bounded,
and the two-stage winner agrees with the lexicographic loop including ties.
The two keys are ranks of the evaluated rates and their secondary scores.
The proof assumes correct sorting, rank representation, an attained maximum
and consistent key evaluation. Python, the source match, NumPy, floating-point
evaluation and native execution are outside the proof. This is an explicit
adapter, separate from Suite's Lean workers.

The tests check all 9,330 nonempty labeled sequences through length five on
three score values, plus strided inputs, adjacent floats, absent classes,
guard failures, changed bindings and comparisons to scikit-learn.

## Controls and results

Warm median microseconds for one selection, including sorting and allocation.
All returned cutoffs matched bit for bit. The SDK column is the direct guarded
NumPy implementation. Site adds the live source and binding checks. Stable is
a standalone unguarded NumPy implementation using a stable sort. The two
C++ controls sort observations or hash into groups and sort the groups.
They assume validated arrays and include the ctypes call. They are benchmark
controls only.

| Samples | Distinct | Loop | scikit-learn | Stable | C++ sort | C++ hash | SDK | Site |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 200 | 200 | 194,146 | 691 | 55 | 6 | 16 | 40 | 53 |
| 1,000 | 1,000 | 896,494 | 409 | 77 | 16 | 99 | 70 | 90 |
| 1,000 | 16 | 12,426 | 376 | 52 | 11 | 16 | 64 | 68 |
| 10,000 | 10,000 | — | 1,628 | 1,016 | 925 | 2,586 | 647 | 717 |
| 100,000 | 100,000 | — | 20,070 | 17,836 | 10,673 | 44,982 | 9,960 | 8,642 |
| 100,000 | 16 | — | 8,082 | 6,510 | 3,632 | 2,015 | 5,304 | 5,430 |
| 1,000,000 | 1,000,000 | — | 227,329 | 218,335 | 124,063 | 1,093,823 | 131,993 | 134,597 |
| 1,000,000 | 16 | — | 74,028 | 62,022 | 34,868 | 17,842 | 38,416 | 38,470 |

The large gain is over calling a library confusion matrix for each cutoff.
For 1,000 distinct scores the adapter was about 4.5× faster than
[confusion_matrix_at_thresholds](https://scikit-learn.org/stable/modules/generated/sklearn.metrics.confusion_matrix_at_thresholds.html)
with the same decision rule. An independent C++ sort was faster on small
inputs. For a million observations and 16 scores, native hashing took
under half the SDK time. Consider it when profiling shows a bottleneck.
A warmed NumPy implementation is often competitive already.

[Raw output](results.log) from an AMD EPYC 9V74 Linux VM, CPython 3.12.14,
NumPy 2.3.5, scikit-learn 1.9.1, GCC 14.2.0. Seeded synthetic binary labels
and float64 scores. One repeat uses a calibrated number of calls on the same
arrays. Nine repeats per method, three for the loop, which is skipped above
1,000 observations. Excludes imports, Site creation and the 0.64 s native
build. Method order, shared VM load and caches affect these values, so
small differences and occasional apparent speedups from wrapping are noise.
Measure the surrounding application separately.
