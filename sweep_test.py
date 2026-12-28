"""Check every decision and every count, with no dependence on training data."""
import itertools
import unittest
from unittest.mock import patch
import isc

try:
    import numpy as np
except ImportError:
    np = None

try:
    from examples.sweep import reference
except ImportError:
    reference = None


def brute(y, s):
    # Direct counts, without sorting the observations or calling scikit-learn.
    result = []
    for t in sorted(set(s)):
        tn, fp = int(((s < t) & (y == 0)).sum()), int(((s >= t) & (y == 0)).sum())
        fn, tp = int(((s < t) & (y == 1)).sum()), int(((s >= t) & (y == 1)).sum())
        result.append((tn, fp, fn, tp, t))
    def key(row):
        tn, fp, fn, tp, _ = row
        a, b = tp / max(tp + fn, 1), tn / max(tn + fp, 1)
        return min(a,b), (a+b)/2
    return result, float(max(result, key=key)[-1])


@unittest.skipIf(np is None, 'optional NumPy')
class Sweep(unittest.TestCase):
    def check(self, y, s):
        rows, chosen = brute(y,s)
        fast = isc.technique('thresholds')(y,s)
        self.assertEqual(list(zip(*fast)), rows)
        self.assertEqual(fast.thresholds.dtype, s.dtype)
        self.assertEqual(isc.technique('maximin')(y,s).hex(), chosen.hex())

    def test_exhaustive(self):
        for n in range(1,6):
            for encoded in itertools.product(range(6),repeat=n):
                z = np.asarray(encoded)
                self.check(z % 2, (z // 2).astype(float) - 1)

    def test_numeric(self):
        rng = np.random.default_rng(387)
        for kind in (np.float32,np.float64):
            for dtype in (bool,np.int8,np.int32,np.uint64):
                y = rng.integers(2, size=105).astype(dtype)
                s = rng.normal(size=105).astype(kind)
                s[1:5] = [np.nextafter(kind(1),kind(2)), 1, 1, np.finfo(kind).max]
                for stride in (1, -2, 3):
                    self.check(y[::stride], s[::stride])
        # Equal primary and secondary at two adjacent thresholds.
        self.check(np.array([1,0,1,0]),np.array([1.,2.,2.,3.]))

    def test_decline(self):
        y,s = np.array([0,1]),np.array([0.,1.])
        for args in [(y, np.ma.array(s)), (np.ma.array(y),s), (y.tolist(),s), (y,s.tolist()),
                     (y,s.astype(int)), (y,s.astype(np.float16)), (y.astype(float),s),
                     (y[:1],s), (y[:0],s[:0]), (y[:,None],s[:,None]),
                     (y-1,s), (y*2,s), (y,np.array([-0.,0.])),
                     (y,s+np.inf), (y,s+np.nan)]:
            self.assertIsNone(isc.technique('maximin')(*args))

    @unittest.skipIf(reference is None, 'optional scikit-learn')
    def test_site(self):
        matches = isc.scan([reference.__file__])
        self.assertEqual(matches[0]['explicit_adapter'], 'maximin_threshold')
        f = isc.Site(reference.select)
        self.assertEqual(f.name, 'maximin_threshold')
        rng = np.random.default_rng(0)
        for dtype in (np.float32,np.float64):
            for n in (1,3,15,100):
                for kind in (bool,np.int64,np.uint64):
                    y = rng.integers(0,2,n).astype(kind)
                    s = rng.integers(-3,4,n).astype(dtype)
                    self.assertEqual(f(y,s).hex(),reference.select(y,s).hex())
        self.assertEqual(f.stats, {'optimized':24})
        receipt = f.receipt('working-tree')
        self.assertTrue(receipt['kernel'] and receipt['lemma'])
        self.assertEqual(f(labels=y,probabilities=s),reference.select(y,s))
        self.assertEqual(f(y,s.astype(int)),reference.select(y,s.astype(int)))
        self.assertEqual(f.stats['fallback'],2)
        for name in ('np','float','min','max','confusion_matrix'):
            with patch.object(reference,name,None,create=True):
                self.assertIsNone(f.try_fast(y,s))
                with self.assertRaises(ValueError):
                    f.receipt('stale')
        with patch.object(np,'unique',None):
            self.assertIsNone(f.try_fast(y,s))
        with self.assertRaises(TypeError):
            f(y[:0],s[:0])


if __name__ == '__main__':
    unittest.main()
