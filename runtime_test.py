"""Runtime tests. Use Python 3.10+, Lean 4.35 and the library extras for integration."""
from itertools import product
from pathlib import Path
from unittest.mock import patch
import json
import random
import sys
import unittest

import isc
from isc import pair_source, planner, runtime
from isc.rules.pairs.source import nested, aggregate
from isc.rules.ranks.source import rank_tail
from isc.rules.rank_limit.source import first_excess
from examples.runtime.source import delayed, within, unsupported
import finite


def backwards(xs, ys, k):
    return sum(1 for x in xs for y in ys if k + k > x - y + 1)


def negate(xs, ys, k):
    v = 0
    for x in xs:
        for y in ys:
            v += x + y > k
    return v


def bad_total(xs, ys, limit):
    count = 0
    for x in xs:
        for y in ys:
            if x + y <= limit:
                count += 2
    return count


def bad_capture(xs, ys, k):
    return sum(1 for x in xs for x in ys if x + x <= k)


def bad_call(xs, ys, k):
    return sum(1 for x in xs for y in ys if abs(x) + y <= k)


def review(a, b):
    return len(a) + b


class Trap(list):
    def __iter__(self):
        raise AssertionError('must never iterate on decline')


class Observe(unittest.TestCase):
    def test_unknown(self):
        xs = [100000343, 1, 8]
        with isc.observe(review, unsupported, libraries=False) as obs:
            review(xs, 1)
            review([1,8,100000343], 5)
            review(Trap(), 8)
            unsupported(xs, [1], 4)
        self.assertEqual(obs.candidates(), [])
        self.assertEqual(obs.reuse()[0]['orders'], 2)
        self.assertEqual(obs.reuse()[0]['calls'], 3)
        self.assertNotIn('100000343', json.dumps([obs.report(),obs.reuse()]))
        with self.assertRaises(ValueError):
            obs.tune(review)
        obs.clear()
        self.assertEqual(obs.report(), [])

    def test_review_arrays(self):
        try:
            import numpy as np
        except ImportError:
            self.skipTest('need NumPy')
        with isc.observe(review) as obs:
            x = np.array([1,4,3])
            review(x,1)
            x.sort()
            review(x,2)
        self.assertEqual(obs.candidates(), [])
        self.assertEqual(obs.reuse()[0]['orders'], 2)

    def test_scope_and_limits(self):
        with self.assertRaises(LookupError):
            with isc.observe(paths=Path('examples/runtime'), limit=2) as trace:
                for k in range(4):
                    within([1],[2],k)
                raise LookupError()
        self.assertIsNone(sys.getprofile())
        self.assertEqual(trace.candidates(), [within])
        self.assertEqual(trace.report()[0]['declined'], 2)
        with self.assertRaises(RuntimeError):
            with trace:
                pass
        with isc.observe(within, budget=6) as small:
            within([1],[2],3)
            within([4],[5],6)
            with self.assertRaises(RuntimeError):
                with isc.observe():
                    pass
        self.assertEqual(small.report()[0]['captured'], 1)
        self.assertIsNone(sys.getprofile())

    def test_stale_after_prepare(self):
        args = ([1,2],[3,4],0)
        with isc.observe(within) as trace:
            within(*args)
            within(*args)
        plan = planner.Plan(trace._sites[within], 500, 'shared-sort', {})
        saved = plan.prepare([args])
        self.assertEqual(saved(*args), 4)
        args[0][:] = [6,7]
        self.assertEqual(saved(*args), 0)
        args[0][:] = [1,2]
        with patch.dict(within.__globals__, sum=lambda _: 77):
            self.assertIsNone(plan.try_batch([args]))
            self.assertEqual(plan.batch([args]), [77])
            self.assertEqual(saved(*args), 77)
            with self.assertRaises(ValueError):
                trace.tune(within)
        original_code = within.__code__
        try:
            within.__code__ = delayed.__code__
            self.assertEqual(saved(*args), delayed(*args))
        finally:
            within.__code__ = original_code
        self.assertIsNone(plan.try_batch([(Trap(),[],1)]))
        self.assertIsNone(plan.try_batch([([1.0],[],1)]))
        self.assertIsNone(plan.try_batch([([True],[],1)]))
        self.assertIsNone(plan.try_batch([([],[],True)]))
        self.assertIsNone(plan.try_batch([([],[],1), 'bad']))
        self.assertEqual(plan.batch([([], [], 1), ([1.0], [2.0], 1)]), [0, 1])
        with self.assertRaises(TypeError):
            plan.batch([args, ([],)])
        self.assertEqual(saved(*args[:2],limit=0), 4)

    def test_reject_proposals(self):
        with isc.observe(within) as trace:
            for i in range(3):
                within([1], [2], i)
        plan = trace.tune(within, lean='/missing/lean')
        self.assertEqual(plan.method, 'original')
        with patch.object(planner, '_pairs', return_value=[1,2,3]):
            plan = trace.tune(within, repeats=1)
        self.assertEqual(plan.method, 'original')
        self.assertEqual(set(plan.report['rejected'].values()), {'mismatch'})
        receipt = plan.receipt()
        self.assertEqual(receipt['certificate_sha256'],plan.report['certificate_sha256'])
        with patch.dict(within.__globals__, sum=abs):
            with self.assertRaises(ValueError):
                plan.receipt()

    def test_pairs(self):
        for fn in [bad_total, bad_capture, bad_call, unsupported]:
            self.assertIsNone(pair_source.lower(fn))
        for fn in [nested, aggregate, within, backwards, delayed, negate]:
            self.assertEqual(len(pair_source.verify(fn)),64)
            with isc.observe(fn) as trace:
                fn([2], [3], 1)
                fn([1], [1], 1)
            site = trace._sites[fn]
            seq = [()] + [v for n in (1,2) for v in product((-1,0,1),repeat=n)]
            data = list(product(seq, seq, range(-4,5)))
            oracle = [fn(*q) for q in data]
            for method in planner._methods(site, data, False):
                self.assertEqual(planner._run(site, data, method, 200000, {}),oracle)
        # The source and the proposed normalized threshold are independent.
        proof = pair_source.certificate(within)
        with patch.object(pair_source, 'certificate', return_value=proof.replace('(-1 : Int)*y','(1 : Int)*y')):
            with self.assertRaises(RuntimeError):
                pair_source.verify(within)

    def test_ranks(self):
        with isc.observe(first_excess,rank_tail) as trace:
            for k in (2,3,4):
                rank_tail(3,4,k)
                first_excess(3,4,6,k)
                finite.count_box_le(4,100,k)
        for fn in (first_excess,rank_tail,finite.count_box_le):
            plan = trace.tune(fn, native=False)
            rows = trace._rows[fn]
            self.assertEqual(plan.batch(rows),[fn(*r) for r in rows])
            site = trace._sites[fn]
            self.assertEqual(planner._run(site, rows, 'rank-python',1000,{}),[fn(*r) for r in rows])
        self.assertIsNone(runtime.requests(site,[(1,2,3,2_000_000,False)],1000))

    def test_sympy(self):
        try:
            from sympy.functions.combinatorial.numbers import nC
        except ImportError:
            self.skipTest('need SymPy')
        bag = {1:3, 2:4}
        with isc.observe() as trace:
            nC(bag, 2)
            bag[1] += 1
            nC(bag, 3)
            nC(bag, 3, replacement=True)
        self.assertEqual(trace._rows[nC][0][0][1], 3)
        plan = planner.Plan(trace._sites[nC], 10000, 'shared-inventory', {})
        rng = random.Random(9)
        queries = []
        for _ in range(100):
            b = {i:rng.randrange(1,10) for i in range(8)}
            queries.append((b, rng.randint(0,sum(b.values()))))
        self.assertEqual(plan.try_batch(queries), [nC(*args) for args in queries])
        self.assertIsNone(plan.try_batch([(bag,3,True)]))
        self.assertIsNone(plan.try_batch([(bag,10)]))
        self.assertIsNone(plan.try_batch([({1:0,2:7},5)]))
        self.assertIsNone(plan.try_batch([({1:True},1)]))
        self.assertIsNone(plan.try_batch([(bag,3,False,1)]))
        self.assertEqual(plan.batch([(bag,3,True)]),[nC(bag,3,True)])
        with patch.dict(nC.__globals__, _AOP_product=lambda _: (3,)*10):
            self.assertIsNone(plan.try_batch([(bag,3)]))

    def test_isolated_replay(self):
        try:
            from sympy.functions.combinatorial.numbers import nC, _AOP_product
        except ImportError:
            self.skipTest('need SymPy')
        with isc.observe() as trace:
            for k in (24,25,26):
                nC({0:18,1:17,2:k},17)
        before = _AOP_product.cache_info()
        plan = trace.tune(nC, inventory_cache='fresh')
        self.assertEqual(plan.report['calibration_cache'], 'fresh')
        self.assertEqual(before, _AOP_product.cache_info())
        self.assertIs(nC.__globals__['_AOP_product'],_AOP_product)
        with isc.observe() as warm:
            for k in (24,25,26):
                nC({0:18,1:17,2:k},17)
        self.assertEqual(warm.tune(nC).report['calibration_cache'], 'warm')

    def test_optional_checked_delegation(self):
        try:
            import flint
            from sympy.functions.combinatorial.numbers import nC
        except ImportError:
            self.skipTest('need python-flint and SymPy')
        queries = [(dict(enumerate([1,2,3]*24+[j,j+2])),72+j%5) for j in range(1,9)]
        with isc.observe() as trace:
            expected = [nC(*q) for q in queries]
        selected = trace.tune(nC, repeats=2)
        stats = selected.report['timings']['checked-flint']['details']
        self.assertEqual(stats['checked_proposals'], 1)
        self.assertEqual(selected.batch(queries), expected)

    def test_scipy(self):
        try:
            import numpy as np
            from scipy.stats._hypotests import _get_wilcoxon_distr as w
        except ImportError:
            self.skipTest('need SciPy')
        with isc.observe() as trace:
            w(0)
            w(np.int64(13))
        plan = planner.Plan(trace._sites[w], 5000, 'shared-numpy', {})
        saved = plan.prepare([(0,),(1,),(9,)])
        saved(9)[0] = 8
        self.assertEqual(saved(9).tobytes(), w(9).tobytes())
        self.assertEqual(saved(10).tobytes(), w(10).tobytes())
        got = plan.batch([(1,), (1,)])
        self.assertFalse(np.shares_memory(*got))
        self.assertIsNone(plan.try_batch([(1001,)]))
        self.assertIsNone(plan.try_batch([(500,)]))
        with patch.object(np,'zeros',None):
            self.assertIsNone(plan.try_batch([(10,)]))


if __name__ == '__main__':
    unittest.main()
