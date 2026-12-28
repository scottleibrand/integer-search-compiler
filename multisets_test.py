"""Independent enumeration, exact certificate mutations and mixed-batch replay."""
from collections import Counter
from itertools import product
from math import comb
from random import Random
import unittest
import shutil
from unittest.mock import patch

import isc
from isc.multisets import counts, checked, _edits
from isc.multiset_proof import Certificate
try:
    from examples.multisets import source
except ImportError:
    source = None


def naive(caps):
    # Direct convolution of nonnegative coefficients, no differences.
    values = [1]
    for c in caps:
        row = [0]*(len(values)+c)
        for i,x in enumerate(values):
            for j in range(c+1):
                row[i+j] += x
        values = row
    return values


class Batches(unittest.TestCase):
    def test_all_small(self):
        for n in range(7):
            args, expected = [], []
            for caps in product(range(4),repeat=n):
                freq = Counter(map(sum,product(*(range(c+1) for c in caps))))
                for k in range(-1,sum(caps)+2):
                    args.append((caps,k))
                    expected.append(freq[k])
            self.assertEqual(counts(args),expected)
            self.assertEqual(counts(args,propose=naive),expected)

    def test_random(self):
        r = Random(850)
        for _ in range(24):
            args, expected = [], []
            for d in (6,9,11,25):
                base = [r.randrange(1,12) for _ in range(d)]
                for j in range(35):
                    c = base.copy()
                    for i in r.sample(range(d),j%7):
                        c[i] = r.randrange(1,20)
                    p = naive(c)
                    r.shuffle(c)
                    k = r.randrange(len(p))
                    args.append((c,k))
                    expected.append(p[k])
            self.assertEqual(counts(args,propose=None),expected)
            self.assertEqual(counts(args,propose=naive),expected)

    def test_anchor(self):
        c = (6,7,8,9,10,11,12,13,14,15,16,17,18,19)
        q = [(c[:i]+(c[i]+1,)+c[i+1:],60) for i in range(len(c))]
        report = {}
        seen = []
        def record(base):
            seen.append(base)
            return naive(base)
        ans = counts(q,propose=record,report=report)
        self.assertEqual(ans, [naive(b)[k] for b,k in q])
        self.assertEqual(seen, [c])
        self.assertNotIn(c,[caps for caps,k in q])
        self.assertEqual(report['plans'][0]['strategy'],'anchor')
        self.assertEqual(report['checked-plugin'],1)
        q2 = [(c[:i]+(c[i]+1,)+c[i+1:j]+(c[j]+4,)+c[j+1:],40+i)
              for i in range(len(c)) for j in range(i+1,len(c))]
        ans = counts(q2,propose=lambda _: [],report=report)
        self.assertEqual(ans,[naive(b)[k] for b,k in q2])
        self.assertEqual(report['plans'][0]['strategy'],'anchor')
        self.assertEqual(report['rejected'],1)
        self.assertEqual(report['prefix'],1)

    def test_merge(self):
        for a in product(range(3),repeat=4):
            for b in product(range(3),repeat=4):
                x,y = _edits(tuple(sorted(a)),tuple(sorted(b)))
                self.assertEqual(Counter(x), Counter(a)-Counter(b))
                self.assertEqual(Counter(y), Counter(b)-Counter(a))

    def test_guard(self):
        self.assertIsNone(counts([([-1,2],1)]))
        self.assertIsNone(counts([([True,2],1)]))
        self.assertIsNone(counts([([3,2],2.0)]))
        self.assertIsNone(counts(iter([])))
        self.assertIsNone(counts([([2]*80,81)],budget=100))
        self.assertIsNone(counts([([2]*5+[10**20]*2,10**20)],budget=1000))
        self.assertEqual(counts([]),[])
        n = 10**20
        self.assertEqual(counts([([n]*50,n)]),[comb(n+49,49)])
        self.assertEqual(counts([([n]*50+[1],n)]),[comb(n+49,49)+comb(n+48,49)])
        self.assertEqual(counts([((),k) for k in (-1,0,1)]),[0,1,0])

    def test_rejection(self):
        cap = (1,2,3,4,5,6,7,8)
        good = naive(cap)
        self.assertTrue(checked(cap,good))
        for i in range(len(good)):
            row = good.copy()
            row[i] += 1
            self.assertFalse(checked(cap,row))
        for bad in [good+[0],good[:-1],[-1]+good[1:],[True]+good[1:],
                    [0]*len(good),[10**8]+good[1:],None]:
            info = {}
            self.assertEqual(counts([(cap,17)],propose=lambda _:bad,report=info),[good[17]])
            self.assertEqual(info['rejected'],1)
        def fail(_):
            raise RuntimeError('backend failed')
        self.assertEqual(counts([(cap,15)],propose=fail),[good[15]])

    def test_intersection_and_unrelated(self):
        report = {}
        q = [((1,2,3,4,5,6,7,i),18) for i in range(2,11)]
        self.assertEqual(counts(q,report=report),[naive(c)[k] for c,k in q])
        self.assertEqual(report['plans'][0]['strategy'],'intersection')
        q = [([i]*9,4*i) for i in range(2,23)]
        self.assertEqual(counts(q,report=report),[naive(c)[k] for c,k in q])
        self.assertTrue(all(p['strategy']=='direct' for p in report['plans']))

    def test_certificate_input(self):
        with self.assertRaises(ValueError):
            Certificate([1],[0,'invalid'])
        with self.assertRaises(ValueError):
            Certificate([2],[1,1]).certificate()

    @unittest.skipUnless(shutil.which('lean'), 'optional Lean')
    def test_kernel_rejects_wrong_claims(self):
        # Exercise both the polynomial identity and the final extraction.
        for plan in (Certificate([1,2],[1,2,1,1]),
                     Certificate([1,2],[1,2,2,1],[([1,2,3],1,4)])):
            with self.assertRaisesRegex(RuntimeError, 'false'):
                isc.technique('verify')(plan, lean=shutil.which('lean'))

    @unittest.skipIf(source is None,'optional SymPy')
    def test_site(self):
        self.assertIs(isc.technique('submultisets'),counts)
        rows = isc.scan([source.__file__])
        self.assertEqual([r['explicit_adapter'] for r in rows],['submultisets']*2)
        for fn in (source.inventory_counts,source.inventory_loop):
            site = isc.Site(fn)
            q = [('aab',1),([0,1,1],2),({str(i):i+1 for i in range(8)},12)]
            self.assertEqual(site(q),fn(q))
            self.assertEqual(site.stats['optimized'],1)
            self.assertEqual(site.plan['requests'],len(q))
            self.assertTrue(site.receipt('testing')['lemma'])
            self.assertEqual(site(queries=q),fn(q))
            self.assertFalse(site.plan)
            self.assertEqual(site(iter(q)),fn(q))
            self.assertEqual(site([(5,2)]),[10])
            self.assertEqual(site.stats['fallback'],3)
            self.assertIsNone(site.try_fast([({0:-1,1:4},1)]))
            with patch.object(source,'nC',lambda *_:42):
                self.assertEqual(site(q),[42]*len(q))
                with self.assertRaises(ValueError):
                    site.receipt('stale')


if __name__ == '__main__':
    unittest.main()
