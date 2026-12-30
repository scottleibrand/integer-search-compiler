"""Exhaustive small archives, witnesses at scale and rejected certificates."""
from itertools import combinations
from random import Random
import shutil
import unittest

import isc
from isc.joint import joint_range


def observed(w, s):
    return sum(c for t, c in w.items() if t & s == s)


def archives(patterns, rows):
    """Every way to put a number of rows into the given patterns."""
    if patterns == 1:
        yield (rows,)
        return
    for k in range(rows+1):
        for rest in archives(patterns-1, rows-k):
            yield (k, *rest)


def pairwise(n, rows, single, pair):
    c = {0: rows, **{1 << i: single for i in range(n)}}
    c.update({1 << i | 1 << j: pair for i, j in combinations(range(n), 2)})
    return c


class Ranges(unittest.TestCase):
    def test_against_every_small_archive(self):
        # All sets of measurements on three properties, up to five rows.
        proved = refused = 0
        for rows in range(6):
            tables = [dict(enumerate(a)) for a in archives(8, rows)]
            seen = [([observed(w, s) for s in range(7)], w[7]) for w in tables]
            for choice in range(64):
                masks = [0]+[s for s in range(1, 7) if choice >> (s-1) & 1]
                possible = {}
                for counts, q in seen:
                    possible.setdefault(tuple(counts[s] for s in masks), set()).add(q)
                for key, qs in possible.items():
                    counts = dict(zip(masks, key))
                    r = joint_range(3, counts)
                    if r is None:
                        refused += 1
                        continue
                    proved += 1
                    self.assertEqual(qs, set(range(r.high+1)), counts)
                    for q in qs:
                        w = r.witness(q)
                        self.assertEqual([observed(w, s) for s in masks], list(key))
                        self.assertEqual(w.get(7, 0), q)
                        self.assertGreaterEqual(min(w.values(), default=0), 0)
        self.assertTrue(proved and refused)

    def test_contradictions_are_never_certified(self):
        # Two rows. No archive has these counts, for any set of measurements.
        real = {tuple(observed(dict(enumerate(a)), s) for s in range(7)) for a in archives(8, 2)}
        for key in archives(7, 6):
            if key[0] == 2 and key not in real:
                self.assertIsNone(joint_range(3, dict(enumerate(key))))
        self.assertIsNone(joint_range(2, {0: 1, 1: 2}))

    def test_many_properties(self):
        for single, pair, triple in ((10_000, 100, None), (10_000, 100, 1), (32_000, 1_024, None)):
            counts = pairwise(32, 1_000_000, single, pair)
            if triple is not None:
                counts[7] = triple
            r = joint_range(32, counts)
            self.assertEqual(r.high, pair if triple is None else triple)
            for q in {0, r.high//2, r.high}:
                w = r.witness(q)
                self.assertTrue(all(c > 0 for c in w.values()))
                self.assertTrue(all(observed(w, s) == c for s, c in counts.items()))
                self.assertEqual(w.get((1 << 32)-1, 0), q)

    def test_order_and_snapshot(self):
        counts = {0: 20, 3: 7, 6: 4}
        items = list(counts.items())
        Random(1).shuffle(items)
        r = joint_range(3, dict(items))
        self.assertEqual(r.witness(4), joint_range(3, counts).witness(4))
        counts[0] = 0
        self.assertEqual(r.counts[0], 20)
        self.assertIs(isc.technique('joint_range'), joint_range)

    def test_inconclusive_is_not_a_smaller_range(self):
        # The construction uses only measured patterns. Pair AB is not one.
        self.assertIsNone(joint_range(3, {0: 10, 1: 5, 2: 5, 4: 5}))
        for q in range(6):
            w = {7: q, 3: 5-q, 4: 5-q, 0: q}
            self.assertEqual([observed(w, s) for s in (0, 1, 2, 4)], [10, 5, 5, 5])

    def test_input(self):
        for size, counts in ((0, {0: 1}), (True, {0: 1}), (2, {1: 1}), (2, {0: 1, 3: 1}),
                             (2, {0: 1, 4: 1}), (2, {0: 1, -1: 1}), (2, {0: -1}), (2, {0: 1.0}),
                             (2, {0: True}), (2, {0: 1, True: 1}), (2, [(0, 1)])):
            with self.assertRaises(ValueError):
                joint_range(size, counts)
        r = joint_range(2, {0: 3, 1: 2})
        for q in (-1, 3, 1.0, True):
            with self.assertRaises(ValueError):
                r.witness(q)


@unittest.skipUnless(shutil.which('lean'), 'optional Lean')
class Replay(unittest.TestCase):
    def verify(self, r):
        return isc.technique('verify')(r, lean=shutil.which('lean'))

    def test_accepts(self):
        self.assertEqual(self.verify(joint_range(3, {0: 20, 3: 7, 6: 4})), 1)

    def test_rejects(self):
        # A false range, then counts on which the test is inconclusive.
        wrong = joint_range(3, {0: 20, 3: 7, 6: 4})
        wrong.high = 5
        weak = joint_range(3, {0: 20, 1: 5, 2: 5, 4: 5})
        weak.counts[0] = 10
        for r in (wrong, weak):
            with self.assertRaisesRegex(RuntimeError, 'false'):
                self.verify(r)


if __name__ == '__main__':
    unittest.main()
