"""Differential tests for arbitrary thresholds and the optional sklearn adapter."""
from itertools import product
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

import isc
from isc.sweep import grid_rows, grid_scores

try:
    import numpy as np
except ImportError:
    np = None

try:
    from sklearn import metrics
    from sklearn.base import clone
    from sklearn.datasets import load_breast_cancer
    from sklearn.tree import DecisionTreeClassifier
    from sklearn.model_selection import TunedThresholdClassifierCV as Original
    from isc import sklearn_grid as adapter
except (ImportError, AttributeError):
    adapter = None

try:
    import pandas as pd
except ImportError:
    pd = None


@unittest.skipIf(np is None, 'needs NumPy')
class Grid(unittest.TestCase):
    def check_counts(self, y, scores, grid):
        expected = []
        for t in grid:
            pos = scores >= t
            expected.append([int(((y == label) & (pos == prediction)).sum())
                             for label, prediction in product((0, 1), repeat=2)])
        for method in ('sort', 'matrix', 'bucket', 'predict', 'auto'):
            rows = grid_rows(y, scores, grid, method=method)
            self.assertEqual(rows.thresholds.tobytes(), grid.tobytes())
            self.assertEqual(np.stack(rows[:4], axis=1).tolist(), expected, method)

    def test_exhaustive(self):
        self.assertIs(isc.technique('threshold_grid'), grid_rows)
        for n in (1, 2, 3):
            for case in product(range(6), repeat=n):
                x = np.array(case)
                self.check_counts(x % 2, (x//2-1).astype(float),
                                  np.array([2., 1., -0., -2., 0., -.5, -1., 1.]))

    def test_repair(self):
        for dtype in (np.float32, np.float64):
            cuts = np.array([0., 0., .0001, .0002, .3, .9999, 1.], dtype=dtype)
            scores = np.concatenate((cuts, np.nextafter(cuts, dtype(1)),
                                     np.nextafter(cuts, dtype(-1))))[::-1]
            y = np.arange(len(scores)) % 2
            report = {}
            grid_rows(y, scores, cuts, method='predict', report=report)
            self.assertGreater(report['binary_searches'], 0)
            self.assertLess(report['binary_searches'], y.size)
            top = np.finfo(dtype).max
            for g in (cuts, cuts[:1], cuts[:2], np.array([-top, top], dtype=dtype)):
                self.check_counts(y, scores, g)
        report = {}
        scores = np.linspace(-1, 1, 5000)
        y = scores > 0
        grid_rows(y, scores, np.linspace(-1, 1, 100), report=report)
        self.assertEqual(report['method'], 'predict')

    def test_declines(self):
        y = np.array([0, 1])
        s = np.array([.1, .2])
        for labels, scores, cuts in ((y, s, []), (y, s, s[:0]), (y, s, s.astype('f')),
                                     (y, s, s[:, None]), (y, s, s*np.inf),
                                     (y, s*np.nan, s), (y[::-1], s[:1], s),
                                     (y-1, s, s), (y+1, s, s), (s, s, s)):
            self.assertIsNone(grid_rows(labels, scores, cuts))
        self.assertIsNone(grid_scores(grid_rows(y*0, s, s), 'accuracy'))
        self.assertIsNone(grid_rows(y, s, np.zeros(1_000_001), method='matrix'))
        with self.assertRaises(ValueError):
            grid_rows(y, s, s, method='other')


@unittest.skipUnless(adapter and adapter.live(), 'needs a supported scikit-learn source')
class Integration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.X, cls.y = load_breast_cancer(return_X_y=True)

    def tuner(self, **kw):
        return Original(DecisionTreeClassifier(max_depth=3, random_state=41),
                        cv=3, store_cv_results=True, **kw)

    def compare(self, original, fast, y):
        a = clone(original).fit(self.X, y)
        b = clone(fast).fit(self.X, y)
        self.assertEqual(b._curve_scorer.optimized, 3)
        self.assertEqual(a.best_threshold_, b.best_threshold_)
        self.assertEqual(a.best_score_, b.best_score_)
        for k in a.cv_results_:
            self.assertEqual(a.cv_results_[k].tobytes(), b.cv_results_[k].tobytes())
        np.testing.assert_array_equal(a.predict(self.X), b.predict(self.X))

    def test_fit(self):
        for metric in ('balanced_accuracy', 'f1', 'accuracy'):
            for cuts in (13, np.array([.5, .3, .5, .7, .1])):
                tuner = self.tuner(scoring=metric, thresholds=cuts)
                for method in adapter._METHODS:
                    fast = adapter.TunedThresholdClassifierCV(**tuner.get_params(deep=False),
                                                               grid_method=method)
                    self.compare(tuner, fast, self.y)

    def test_label_encodings(self):
        labels = np.where(self.y, 'yes', 'no')
        for y in (labels, self.y.astype(bool), labels.astype(object)):
            tuner = self.tuner(thresholds=7)
            fast = adapter.TunedThresholdClassifierCV(**tuner.get_params(deep=False))
            self.compare(tuner, fast, y)
        if pd is not None:
            self.compare(tuner, fast, pd.Series(pd.Categorical(labels)))

    def test_discovery(self):
        tuner = self.tuner(thresholds=9)
        with isc.observe() as trace:
            tuner.fit(self.X, self.y)
        fn = adapter._SCORE
        self.assertIn(fn, trace.candidates())
        info, = [r for r in trace.report() if r['kind'] == 'threshold_grid']
        self.assertEqual((info['captured'], info['cutoffs']), (3, 27))
        curve = adapter._curve

        def broken(y, scores, grid, metric, method):
            result = curve(y, scores, grid, metric, method)
            return result+0.01 if method == 'sort' else result

        with patch.object(adapter, '_curve', broken):
            plan = trace.tune(fn, repeats=2)
        self.assertIn('sort', plan.report['rejected'])
        self.assertIn(plan.method, ('bucket', 'predict', 'matrix'))
        self.assertIn('Sweep.lean', plan.receipt()['files'])
        trace.clear()
        self.assertFalse(trace.candidates())
        self.compare(tuner, plan.wrap(tuner), self.y)
        with patch.object(adapter._scorer, '_threshold_scores_to_class_labels', None):
            self.assertIs(plan.wrap(tuner), tuner)
            with self.assertRaises(ValueError):
                plan.receipt()

    def test_budget_and_prefit(self):
        est = DecisionTreeClassifier(max_depth=3, random_state=1).fit(self.X, self.y)
        tuner = Original(est, cv='prefit', refit=False, thresholds=7)
        with isc.observe(budget=8) as trace:
            tuner.fit(self.X, self.y)
        self.assertNotIn(adapter._SCORE, trace.candidates())
        with isc.observe() as trace:
            tuner.fit(self.X, self.y)
        self.assertIn(adapter._SCORE, trace.candidates())
        fast = trace.tune(adapter._SCORE).wrap(tuner).fit(self.X, self.y)
        self.assertIs(fast.estimator_, est)
        self.assertEqual(fast.best_threshold_, tuner.best_threshold_)

    def test_decline(self):
        for scoring in ('recall', metrics.make_scorer(metrics.balanced_accuracy_score,
                                                      adjusted=True)):
            tuner = adapter.TunedThresholdClassifierCV(None, scoring=scoring)
            self.assertIs(type(tuner._get_curve_scorer()), adapter._CurveScorer)
        estimator = SimpleNamespace(classes_=np.array([0, 1]))
        scores = np.array([.1, .25, .3, .8])
        y = np.array([0, 0, 1, 1])
        for grid, kw in ((scores.astype('f'), {}), (scores, {'sample_weight': y+1}),
                         (list(scores), {})):
            caller = Mock(return_value=scores)
            params = dict(estimator=None, thresholds=grid, scoring='accuracy')
            scorer = adapter.TunedThresholdClassifierCV(**params)._get_curve_scorer()
            answer = scorer._score(caller, estimator, None, y, **kw)
            self.assertEqual(caller.call_count, 1)
            self.assertEqual(scorer.optimized, 0)
            ref = Original(**params)._get_curve_scorer()._score(caller, estimator, None, y, **kw)
            np.testing.assert_array_equal(answer, ref)


if __name__ == '__main__':
    unittest.main()
