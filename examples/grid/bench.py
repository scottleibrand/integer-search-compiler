"""scikit-learn's threshold-tuning example. Run with single-threaded BLAS."""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.metadata import version
import json
import platform
from statistics import median
from time import perf_counter_ns as now

import numpy as np
from sklearn.datasets import fetch_openml, load_breast_cancer
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import confusion_matrix_at_thresholds
from sklearn.metrics._scorer import _CurveScorer
from sklearn.model_selection import RepeatedStratifiedKFold, TunedThresholdClassifierCV, cross_validate
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler

import isc
from isc.sweep import grid_rows


class _HandScorer(_CurveScorer):
    """Benchmark-only controls. Assume two classes, standard grid, no weights."""
    def _score(self, method_caller, estimator, X, y_true, **kwargs):
        scores = method_caller(estimator, self._response_method, X, pos_label=None)
        grid = np.linspace(scores.min(), scores.max(), self._thresholds)
        pos = np.asarray(y_true) == estimator.classes_[1]
        if self.route == 'library':
            tn, fp, fn, tp, observed = confusion_matrix_at_thresholds(pos, scores)
            i = np.searchsorted(-observed, -grid, side='right') - 1
            assert (i >= 0).all()
            result = ((tn/(tn+fp)+tp/(tp+fn))/2)[i]
        elif self.route == 'sort':
            p, n = np.sort(scores[pos]), np.sort(scores[~pos])
            result = (np.searchsorted(n, grid)/n.size +
                      (p.size-np.searchsorted(p, grid))/p.size)/2
        else:
            result = ((scores[pos,None] >= grid).mean(axis=0) +
                      (scores[~pos,None] < grid).mean(axis=0))/2
        return result, grid


class _Control(TunedThresholdClassifierCV):
    def _get_curve_scorer(self):
        base = super()._get_curve_scorer()
        scorer = _HandScorer.from_scorer(base, base._response_method, base._thresholds)
        scorer.route = self.route
        return scorer


class Matrix(_Control):
    route = 'matrix'


class Library(_Control):
    route = 'library'


class Sort(_Control):
    route = 'sort'


def model():
    return make_pipeline(StandardScaler(), LogisticRegression())


def fingerprint(result, X):
    """Outside timing, compare every output used, including fresh decisions."""
    digest = sha256()
    for name in sorted(result):
        if name.startswith(('train_', 'test_')):
            digest.update(result[name].tobytes())
    for estimator in result['estimator']:
        digest.update(np.array([estimator.best_threshold_, estimator.best_score_]).tobytes())
        digest.update((estimator.predict(X) == estimator.classes_[1]).tobytes())
        digest.update(estimator.estimator_[-1].coef_.tobytes())
        digest.update(estimator.estimator_[-1].intercept_.tobytes())
    return digest.hexdigest()


def workload(data_home, repeats):
    # Select the route using an unrelated, built-in numeric dataset.
    X, y = load_breast_cancer(return_X_y=True)
    tuner = TunedThresholdClassifierCV(model(), scoring='balanced_accuracy')
    start = now()
    with isc.observe() as trace:
        tuner.fit(X, y)
    observed = now()-start
    candidates = [f for f in trace.candidates() if f.__name__ == '_score']
    fn, = candidates
    plan = trace.tune(fn, batches=50, repeats=9)
    assert plan.method != 'original' and not plan.report['rejected'], plan.report
    report = dict(trace=trace.report(), observation_ns=observed, plan=plan.report)
    trace.clear()

    # OpenML 37, 50 outer test splits and sklearn's default five inner folds.
    data = fetch_openml(data_id=37, as_frame=True, parser='pandas', data_home=data_home)
    assert data.details['md5_checksum'] == '3cbaa3e54586aa88cf6aacb4033e4470'
    X, y = data.data, data.target
    models = dict(sklearn=tuner, selected=plan.wrap(tuner), library=Library(model()),
                  matrix=Matrix(model()), sort=Sort(model()))
    rng = np.random.default_rng(171)
    samples = {k: [] for k in models}
    digest = None
    for _ in range(repeats):
        for key in rng.permutation(list(models)):
            split = RepeatedStratifiedKFold(n_splits=5,n_repeats=10,random_state=42)
            start = now()
            results = cross_validate(models[key], X, y, scoring=['accuracy','balanced_accuracy'],
                                     cv=split, return_train_score=True,return_estimator=True,
                                     error_score='raise')
            samples[key].append(now()-start)
            if key == 'selected':
                assert sum(e._curve_scorer.optimized for e in results['estimator']) == 250
            got = fingerprint(results, X)
            if digest is None:
                digest = got
            assert digest == got, key
    report.update(raw_ns=samples, median_ns={m: median(t) for m,t in samples.items()},
                  digest=digest, balanced_accuracy=results['test_balanced_accuracy'].mean())
    return report


def kernels():
    """Compare counting strategies for small and large score arrays."""
    rng = np.random.default_rng(429)
    rows = []
    for n, m in [(120,100),(20_000,100),(500_000,100),(500_000,4096)]:
        scores = rng.random(n)
        labels = rng.integers(2, size=n)
        cuts = np.linspace(scores.min(),scores.max(),m)
        def library():
            tn,fp,fn,tp,t = confusion_matrix_at_thresholds(labels,scores)
            i = np.searchsorted(-t,-cuts,side='right')-1
            return tn[i],fp[i],fn[i],tp[i]
        methods = ['bucket','sort','predict','library']
        if n*m <= 2_000_000:
            methods.append('matrix')
        samples = {k:[] for k in methods}
        expected = library()
        for j in range(8):
            for key in rng.permutation(methods):
                start = now()
                result = (library() if key == 'library'
                          else grid_rows(labels,scores,cuts,method=key)[:4])
                dt = now()-start
                assert all(np.array_equal(x,y) for x,y in zip(expected,result,strict=True))
                if j:
                    samples[key].append(dt)
        info = {}
        auto = grid_rows(labels, scores, cuts, report=info)
        assert all(np.array_equal(x,y) for x,y in zip(expected,auto[:4],strict=True))
        rows.append(dict(n=n, m=m, auto=info, samples_ns=samples,
                         median_ns={k:median(t) for k,t in samples.items()}))
    return rows


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--data-home')
    parser.add_argument('--repeats',type=int,default=3)
    args = parser.parse_args()
    assert __debug__ and args.repeats > 0
    print(json.dumps(dict(python=platform.python_version(),arch=platform.machine(),
                          versions={p:version(p) for p in ['numpy','scikit-learn','pandas','scipy']},
                          application=workload(args.data_home,args.repeats),
                          kernels=kernels()), indent=2))
