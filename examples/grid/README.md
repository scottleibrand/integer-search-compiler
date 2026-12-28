# Scoring a grid of classification thresholds

[Application benchmark](bench.py) · [Raw timings](results.json) · [Tests](../../grid_test.py) · [Adapter](../../isc/sklearn_grid.py) · [Count algorithms](../../isc/sweep.py) · [Proofs](../../isc/Sweep.lean)

Scikit-learn's [decision threshold example](https://scikit-learn.org/stable/auto_examples/model_selection/plot_tuned_decision_threshold.html)
fits a binary classifier and chooses how large a score must be to predict a positive.
The nested validation evaluates 25,000 cutoffs. On each fold, the labels and model
scores stay fixed while the cutoff changes. The [stock scorer](https://github.com/scikit-learn/scikit-learn/blob/1.8.0/sklearn/metrics/_scorer.py)
builds predicted labels and calls a metric at each cutoff. We count both classes
across the entire requested grid in one operation per fold. This includes cutoffs
between observed scores and preserves ties, repeated cutoffs and caller order.

## Discover the work, then opt in

Run from the checkout with scikit-learn imported before observation. Use a
trusted, representative, single-threaded pilot. This example uses local data.

~~~python
import isc
from sklearn.datasets import load_breast_cancer
from sklearn.model_selection import TunedThresholdClassifierCV
from sklearn.tree import DecisionTreeClassifier

X, y = load_breast_cancer(return_X_y=True)
tuner = TunedThresholdClassifierCV(DecisionTreeClassifier(max_depth=3, random_state=41))
with isc.observe() as trace:
    tuner.fit(X, y)
print(trace.report())

candidates = [f for f in trace.candidates()
              if f.__module__ == "sklearn.metrics._scorer"
              and f.__qualname__ == "_CurveScorer._score"]
try:
    if candidates:
        plan = trace.tune(candidates[0], batches=50)
        print(plan.report)
        tuner = plan.wrap(tuner)
finally:
    trace.clear()

# Fit the selected estimator on the next dataset as usual.
tuner.fit(X, y)
~~~

The observer records successful returns from a recognized library function.
It keeps in-memory copies of binary labels, scores, grids and actual score
curves. These can be sensitive. Each fold costs 2(n + m) logical cells for n
examples and m cutoffs. Use `trace.clear()` to release them. Reports and plans
retain aggregate statistics and timings only. One fold suffices for two or
more cutoffs, including prefit estimators. Other threads and processes are
outside this observer's scope.

Calibration compares four count strategies and a scalar sklearn replay on
equivalent 0/1 labels. It never refits a model. A route must match the
recorded curve's dtype, shape and bytes on every retained fold. A declined
or mismatched scalar replay keeps the original. The scalar replay runs once
to bound its cost. Other methods get a first run and repeated warm trials.
Selection minimizes estimated first-use overhead plus the requested number
of batches times median warm time. This times the scoring kernels, excluding
response extraction and label conversion. Use a tractable pilot and measure
a fresh full fit. A substantial change in fold or grid size warrants retuning.

`plan.wrap(tuner)` accepts a plain upstream tuner and returns either that
object or a new, unfitted, cloneable SDK estimator with the same shallow
parameters. This retains a prefit base model. Wrap **before** the next fit.
For a known task, skip profiling and import
`TunedThresholdClassifierCV` from `isc.sklearn_grid` directly. The default
`grid_method="auto"` uses a size and spacing heuristic. A measured plan
instead selects a fixed method. No monkey-patching or upstream changes.

## Application results

We selected classwise sorting from a pilot on the built-in Wisconsin breast
cancer dataset (five folds, 500 cutoffs). We then reproduced the complete
tuned cross-validation call from the [published Python example](https://github.com/scikit-learn/scikit-learn/blob/1.8.0/examples/model_selection/plot_tuned_decision_threshold.py)
on [OpenML 37](https://www.openml.org/d/37) (768 rows). Standard scaling,
logistic regression, balanced accuracy, 5 outer splits repeated 10 times
with seed 42, 5 inner folds and 100 candidate cutoffs per fold. Each timed
run includes fitting, scoring training and test sets and returning estimators.
Data loading, plots, the separate untuned model and verification are excluded.
Errors raise immediately. Three shuffled rounds, one Linux x86-64 machine,
single-threaded BLAS, scikit-learn 1.8.0.

| Complete tuned cross-validation | Median seconds |
|---|---:|
| Stock scikit-learn | 22.293 |
| SDK selected on pilot | 1.868 |
| Handwritten sklearn confusion_matrix_at_thresholds plus grid lookup | 2.137 |
| Handwritten classwise sort and search | 1.825 |
| Handwritten dense comparison matrix | 1.726 |

The SDK was **11.9× faster than stock**. Charging the separate observed
pilot (1.090 s) and calibration (0.384 s) once gives 3.342 s, or **6.7×**.
The fastest handwritten control was about 8% quicker than the SDK by median.
Small differences among the vectorized controls vary across rounds. For
these small folds the useful part is automatically recognizing the loop and
preserving the estimator interface. There is no evidence to replace an
already optimized implementation. This is a benchmark of an existing
example, with no claim about clinical utility or adoption.

All 250 inner folds used the optimized scorer in each SDK run. A digest
matched across all 15 runs over the 50 selected thresholds and best scores,
all returned train/test metric arrays, logistic coefficients and intercepts,
and 50 × 768 fresh binary predictions per run. Mean outer test balanced
accuracy was 0.7440294898672257. Upstream retains split generation, model
training, interpolation, tie breaking, refitting and prediction.

## Larger grids and the direct API

`isc.technique("threshold_grid")(y, scores, thresholds, method="auto")`
returns tn, fp, fn, tp and thresholds in input order or None on decline.
Requires one-dimensional native NumPy arrays, 0/1 integer or boolean
labels, 1 to 2^52 aligned observations and a nonempty grid. Scores and
thresholds must be finite and both float32 or both float64. Equal scores
predict positive. For all *observed* cutoffs use [thresholds](../sweep/README.md).

* `sort` sorts scores by class and searches for the number strictly below
  each cutoff. O(n log n + m log(n+1)) time, O(n+m) working space.
* `matrix` counts comparisons directly. O(nm) work and space. Declines
  above two million comparisons.
* `bucket` sorts the grid if necessary, uses right insertion for each
  score, counts packed (slot, class) pairs and takes prefixes. O(n log(m+1) + m)
  for an ordered grid plus O(m log m) if sorting is needed.
* `predict` proposes the insertion slot from the endpoints and grid size,
  then validates both adjacent **original** cutoffs. On failure it uses
  exact ordered search. With k repairs an ordered grid costs
  O(n + m + k log(m+1)). Both histogram methods use O(n+m) working space.

Median **counting only** in milliseconds for seeded synthetic arrays with
uniformly spaced cutoffs. Seven shuffled trials after warmup. The sklearn
control computes the full observed curve and indexes the requested grid.

| n | m | Sort | Bucket | Checked prediction | Matrix | sklearn |
|---:|---:|---:|---:|---:|---:|---:|
| 120 | 100 | 0.025 | 0.033 | 0.053 | 0.047 | 0.285 |
| 20,000 | 100 | 0.805 | 0.978 | 0.252 | 2.077 | 2.789 |
| 500,000 | 100 | 36.41 | 28.35 | 15.25 | declined | 94.21 |
| 500,000 | 4,096 | 34.48 | 47.72 | 14.61 | declined | 94.62 |

These uniform large cases needed zero repairs. On irregular grids, many
searches may need repair and plain search can be faster. The shortcut has
no numerical accuracy requirement beyond checking the actual boundaries.

## Verification and limits

The optional adapter recognizes three sklearn source digests and checks
live bindings. Integration tests passed with 1.8.0 and 1.10.0. Only standard
unweighted binary balanced accuracy, accuracy and binary F1 (upper class 1)
are eligible. Both classes must occur in the fold. Ordinary integer, boolean
and string labels are supported, including common pandas categorical Series.
String labels decline for F1. Unsupported grids, weights, custom objectives,
other label encodings and changed bindings retain sklearn's scorer.
A late decline reuses the original model response. The adapter relies on
private sklearn interfaces. New releases can require revalidation or changes.
Use stable, trusted estimators and immutable inputs. A plan receipt identifies
the reviewed files and scorer sources, with no guarantee about modified
library internals or arbitrary application code.

The Grid namespace in [Sweep.lean](../../isc/Sweep.lean) models a common
ordered alphabet of scores and thresholds. It proves the adjacent check and
repair for arbitrary guesses, the packed histogram and prefixes, counts by
class partition and comparison matrix, and preservation under arbitrary
requested order and repetition. These are count identities. Python capture,
class encoding, NumPy sorting, searching, machine arithmetic and floating
metric evaluation rely on their implementations and differential tests.

~~~sh
lean -j2 -DwarningAsError=true isc/Sweep.lean
python3 grid_test.py -v
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 -m examples.grid.bench > grid-results.json
~~~

The benchmark uses Python 3.12.14, NumPy 2.3.5, pandas 2.2.3 and SciPy 1.17.0.
It fetches OpenML 37 on first use and checks its dataset identifier and
checksum metadata. Pass `--data-home DIR` to reuse an existing sklearn cache.
No dataset, fitted models or raw predictions are included here.
