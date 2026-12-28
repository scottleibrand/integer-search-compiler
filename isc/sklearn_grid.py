"""Guarded grid scoring for scikit-learn. Import only when sklearn is available."""
import inspect
from pathlib import Path
from statistics import median_low
import sys
from time import perf_counter_ns

import numpy as np
from sklearn import metrics
from sklearn.metrics import _scorer
from sklearn.metrics._scorer import _CurveScorer
from sklearn.model_selection import TunedThresholdClassifierCV as _Tuner

from . import build, sweep


_METHODS = ('bucket', 'predict', 'sort', 'matrix')
_METRICS = {name: getattr(metrics, name+'_score')
            for name in ('balanced_accuracy', 'accuracy', 'f1')}
_SCORE = _CurveScorer._score
_THRESHOLD = _scorer._threshold_scores_to_class_labels
_GET = _Tuner._get_curve_scorer
_CODES = tuple(getattr(fn, '__code__', None) for fn in (_SCORE, _THRESHOLD, _GET))
_DIGESTS = ('83650a7e08f9ffc16ae2ee6099a914ea7b8e6659260d72cf05ea35d2c7bd8f75',
            'e8167f6b5ab6266426af4c9b315af7b2563958a1458b2164fbfe9b166e219842',
            '0a189ba424d57abc19b6a2844f4e0ad079a73786e4d1a11c999e9ef4d6202fb9')


def _supported():
    try:
        return tuple(build.digest(inspect.getsource(f).encode())
                     for f in (_SCORE, _THRESHOLD, _GET)) == _DIGESTS
    except (OSError, TypeError):
        return False


_RECOGNIZED = _supported()


def live():
    return (_RECOGNIZED and None not in _CODES
            and getattr(_CurveScorer, '_score', None) is _SCORE
            and getattr(_scorer, '_threshold_scores_to_class_labels', None) is _THRESHOLD
            and getattr(_Tuner, '_get_curve_scorer', None) is _GET
            and getattr(_scorer, 'np', None) is np
            and all(f.__code__ is c for f,c in zip((_SCORE,_THRESHOLD,_GET),_CODES))
            and all(getattr(metrics,n+'_score',None) is f for n,f in _METRICS.items()))


def _metric(scorer, kwargs):
    options = scorer._kwargs
    if (kwargs or type(options) is not dict or type(scorer._sign) is not int
            or scorer._sign != 1 or not live()):
        return None
    for name, fn in _METRICS.items():
        if scorer._score_func is fn:
            if name == 'f1':
                if (len(options) == 1 and type(options.get('average')) is str
                        and options['average'] == 'binary'):
                    return name
            elif not options:
                return name
    return None


def _binary(y, classes, metric):
    """Allow ordinary integer and string classes, including categorical Series."""
    pandas = sys.modules.get('pandas')
    if pandas is not None and type(y) is vars(pandas).get('Series'):
        y = y.to_numpy()
    if (type(y) is not np.ndarray or y.ndim != 1 or not y.size
            or type(classes) is not np.ndarray or classes.shape != (2,)):
        return None
    if y.dtype.kind in 'biu' and classes.dtype.kind in 'biu':
        if y.dtype != classes.dtype:
            return None
    elif y.dtype.kind in 'UO' and classes.dtype.kind in 'UO':
        for values in (y, classes):
            if values.dtype.kind == 'O' and any(type(v) is not str for v in values):
                return None
        if metric == 'f1':
            return None
    else:
        return None
    if not classes[0] < classes[1] or (metric == 'f1' and classes[1] != 1):
        return None
    labels = y == classes[1]
    if not labels.any() or labels.all() or not (labels | (y == classes[0])).all():
        return None
    return labels


def _curve(y, scores, thresholds, metric, method):
    return sweep.grid_scores(sweep.grid_rows(y, scores, thresholds, method=method), metric)


class _GridScorer(_CurveScorer):
    """Leave fitting, response extraction, interpolation and the final choice upstream."""
    def _score(self, method_caller, estimator, X, y_true, **kwargs):
        metric = _metric(self, kwargs)
        grid = self._thresholds
        if metric is None or (type(grid) is not int and type(grid) is not np.ndarray):
            return super()._score(method_caller, estimator, X, y_true, **kwargs)
        scores = method_caller(estimator, self._response_method, X, pos_label=self._get_pos_label())
        y = _binary(y_true, estimator.classes_, metric)
        if (y is not None and type(scores) is np.ndarray and scores.shape == y.shape
                and scores.dtype in (np.float64,np.float32) and np.isfinite(scores).all()):
            if type(grid) is int:
                grid = np.linspace(np.min(scores),np.max(scores),grid)
            values = _curve(y, scores, grid, metric, self.grid_method)
            if values is not None:
                self.optimized += 1
                return values, grid
        # Do not ask a stochastic estimator for a second response on decline.
        return super()._score(lambda *a, **kw: scores, estimator, X, y_true, **kwargs)


class TunedThresholdClassifierCV(_Tuner):
    """Opt-in, cloneable scikit-learn estimator with a guarded curve scorer."""
    def __init__(self, estimator, *, scoring='balanced_accuracy', response_method='auto',
                 thresholds=100, cv=None, refit=True, n_jobs=None, random_state=None,
                 store_cv_results=False, grid_method='auto'):
        self.grid_method = grid_method
        super().__init__(estimator, scoring=scoring, response_method=response_method,
                         thresholds=thresholds, cv=cv, refit=refit, n_jobs=n_jobs,
                         random_state=random_state, store_cv_results=store_cv_results)

    def _get_curve_scorer(self):
        base = super()._get_curve_scorer()
        if self.grid_method not in ('auto', *_METHODS):
            raise ValueError('unsupported grid method')
        if type(base) is not _CurveScorer or _metric(base, {}) is None:
            return base
        result = _GridScorer.from_scorer(base, base._response_method, base._thresholds)
        result.grid_method = self.grid_method
        result.optimized = 0
        return result


def capture(local, result, remaining):
    """Called only on a normal return from the pinned unmodified scorer."""
    scorer = local['self']
    if (type(scorer) is not _CurveScorer or type(result) is not tuple or len(result) != 2
            or type(scorer._thresholds) not in (int, np.ndarray)):
        return None
    metric = _metric(scorer, local['kwargs'])
    scores = local['y_score']
    expected, grid = result
    if (metric is None or any(type(a) is not np.ndarray or a.ndim != 1
                              for a in (scores, grid, expected))
            or scores.dtype not in (np.float64, np.float32) or scores.dtype != grid.dtype
            or not grid.size or expected.shape != grid.shape or expected.dtype != np.float64
            or not np.isfinite(scores).all() or not np.isfinite(grid).all()
            or 2*(scores.size + grid.size) > remaining):
        return None
    y = _binary(local['y_true'],local['estimator'].classes_,metric)
    if y is None or y.shape != scores.shape:
        return None
    return (y, scores.copy(), grid.copy(), metric, expected.copy()), 2*(scores.size+grid.size)


class GridPlan:
    """A measured scoring strategy. Retains no models, probabilities or labels."""
    def __init__(self, report):
        self.report = report
        self.method = report['selected']

    def wrap(self, tuner):
        if type(tuner) is not _Tuner:
            raise TypeError('expected a plain TunedThresholdClassifierCV')
        if self.method == 'original' or not live():
            return tuner
        return TunedThresholdClassifierCV(**tuner.get_params(deep=False), grid_method=self.method)

    def receipt(self):
        if not live():
            raise ValueError('stale sklearn binding')
        return dict(method=self.method, sklearn=list(_DIGESTS),
                    files={p:build.digest((Path(__file__).parent/p).read_bytes())
                           for p in ('sweep.py','sklearn_grid.py','Sweep.lean')})


def _reference(y, scores, grid, metric):
    # Replay on equivalent 0/1 labels without re-running any user estimator.
    f = _METRICS[metric]
    return np.array([f(y, scores >= cut) for cut in grid])


def tune_grid(rows, *, repeats=3, batches=1):
    """Require bit equality with the actual observed curve for every fold."""
    if type(repeats) is not int or repeats < 1 or type(batches) is not int or batches < 1:
        raise ValueError('expected positive repeats and batches')
    start = perf_counter_ns()
    times, rejected = {}, {}
    for method in ('original', *_METHODS):
        samples = []
        # Repeating the upstream scalar loop can dominate the discovery budget.
        for trial in range(1 if method == 'original' else repeats+1):
            t = perf_counter_ns()
            outputs = [(_reference(y,s,g,m) if method == 'original'
                        else _curve(y,s,g,m,method)) for y,s,g,m,_ in rows]
            samples.append(perf_counter_ns()-t)
            if any(a is None or a.dtype != r[-1].dtype or a.shape != r[-1].shape
                   or a.tobytes() != r[-1].tobytes() for a,r in zip(outputs,rows)):
                rejected[method] = 'decline or mismatch'
                break
        if method not in rejected:
            typical = median_low(samples[1:] or samples)
            setup = max(0, samples[0]-typical)
            times[method] = dict(first_ns=samples[0], samples_ns=samples[1:],
                                 median_ns=typical, setup_ns=setup,
                                 predicted_ns=setup+batches*typical)
    best = (min(times, key=lambda m: times[m]['predicted_ns'])
            if 'original' in times and live() else 'original')
    return GridPlan(dict(kind='threshold_grid', selected=best, timings=times,
                         rejected=rejected, calibration_ns=perf_counter_ns()-start,
                         captured=len(rows), batches=batches))
