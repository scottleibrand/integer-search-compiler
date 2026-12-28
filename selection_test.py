"""Differential and contract tests. All data is synthetic."""
from itertools import permutations, combinations
from random import Random
from fractions import Fraction
import unittest
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from selection.emit import emit_policy

from selection import Item, compile_selection, fixed_point
from selection.paths import rank_intervals, tune
from selection.sparse import SparseSelection


class Tests(unittest.TestCase):
    def test_random(self):
        rng = Random(521)
        for trial in range(240):
            n = rng.randint(2,7)
            k = rng.randint(1,min(n,5))
            items = [Item(str(i),rng.randint(-6,6),rng.choice([None,'a','b','c']),
                          rng.choice([True,False]), rng.random() < .24) for i in range(n)]
            ids = tuple(r.id for r in items)
            pairs = {e:rng.choice([1,5,None]) for e in combinations(ids,2) if rng.random()<.14}
            order = tuple(rng.sample(ids,k))
            plan = compile_selection(items,k,weights=sorted(rng.choices(range(5),k=k),reverse=True),
                       edges=pairs,hard_quotas=rng.random()<.2,hard_spacing=rng.random()<.25,
                       quotas={i:rng.randint(0,i) for i in range(1,k+1)},
                       pinned=order[:rng.randint(0,min(k,2))] if trial%2 else ())
            best = sorted([(result[0],x) for x in permutations(ids,k)
                           if (result:=plan.evaluate(x))], key=lambda pair:pair[0],reverse=True)
            answer = plan.maximum()
            self.assertTrue(answer.complete)
            self.assertEqual((answer.value,answer.witness),best[0] if best else (None,None))
            if best:
                other = plan.maximum(exclude=answer.witness)
                self.assertEqual((other.value,other.witness),best[1] if len(best)>1 else (None,None))
                early = plan.maximum(nodes=1,incremental=False)
                self.assertGreaterEqual(early.bound,answer.value)
                if early.value:
                    self.assertLessEqual(early.value,answer.value)
            sparse = SparseSelection(k)
            scores = {r.id:r.score for r in items}
            possible = []
            for subset in combinations(ids,k):
                costs = [pairs.get(e,0) for e in combinations(subset,2)]
                if None not in costs:
                    possible.append(sum(scores[i] for i in subset)-sum(costs))
            actual = sparse.maximum(scores,pairs)
            self.assertEqual(actual and actual[0],max(possible,default=None))

    def test_changes(self):
        plan = compile_selection([Item(str(i),i) for i in range(6)],3)
        self.assertEqual(plan.maximum().witness, ('5','4','3'))
        plan.update_scores({'0':-4})
        self.assertEqual(plan.maximum().nodes,0)
        plan.freeze(['4'])
        plan.remove('5')
        plan.add([Item('z',100)])
        plan.set_edges({('4','z'):None})
        plan.update_scores({'0':20})
        plan.set_quotas({2:1})
        answer = plan.maximum()
        self.assertEqual(answer.witness,('4','0','3'))
        self.assertEqual(answer.violations,(('shortfall',2,1),))
        self.assertEqual(answer.value,plan.maximum(incremental=False).value)
        self.assertFalse(plan.maximum(incremental=False,cancel=lambda: True).complete)
        with self.assertRaises(ZeroDivisionError):
            plan.maximum(incremental=False,cancel=lambda: 1/0)
        with self.assertRaises(OverflowError):
            compile_selection([Item('a',2**62)],1,weights=[3]).maximum()
        with self.assertRaises(ValueError):
            plan.add([Item('a',.1)])
        with self.assertRaises(ValueError):
            plan.freeze(['z','z'])
        sparse = SparseSelection(2)
        scores = {'a':3,'b':5,'c':7,'d':6}
        pairs = {('a','b'):None,('c','d'):10}
        sparse.maximum(scores,pairs)
        scores['a'] = 12
        self.assertEqual(sparse.maximum(scores,pairs)[0],19)
        self.assertEqual(sparse.stats['reused'],1)

    def test_precision(self):
        items = [Item('a',.501),Item('b',.502)]
        self.assertFalse(fixed_point(items,1,scales=[10]).certified)
        p = fixed_point(items,1,scales=[10,1000])
        self.assertTrue(p.certified)
        self.assertEqual(p.scale,1000)
        self.assertEqual(p.answer.witness,('b',))
        self.assertEqual(p.exact_utility,Fraction(.502))

    def test_export(self):
        with TemporaryDirectory() as tmp:
            emit_policy(tmp, 2, quotas={1:1}, hard_quotas=True)
            Path(tmp, 'driver.cpp').write_text("""
#include "isc_selection.h"
int main() {
    isc_row rows[] = {{9,0,0,0}, {5,1,1,0}};
    int out[ISC_POLICY_SLOTS];
    isc_result r{};
    int code = isc_policy_v1(rows,2,nullptr,0,nullptr,0,nullptr,100,nullptr,nullptr,out,&r);
    return code || !r.found || !r.complete || out[0]!=1 || out[1]!=0 || r.value.utility!=19;
}
""")
            subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','selection.cpp','driver.cpp',
                            '-o','driver'],cwd=tmp,check=True)
            subprocess.run(['./driver'],cwd=tmp,check=True)

    def test_floor(self):
        rows = [Item(str(i),50-i,str(i%2),i==4) for i in range(8)]
        plan = compile_selection(rows,4,quotas={3:1})
        seed = ('0','1','4','3')
        plan.propose(seed)
        answer = plan.maximum(nodes=1)
        self.assertFalse(answer.complete)
        self.assertGreaterEqual(answer.value,plan.evaluate(seed)[0])
        with self.assertRaises(ValueError):
            plan.propose(('0','1','2','0'))

    def test_paths(self):
        rng = Random(8)
        for _ in range(120):
            lines = [(rng.randint(-4,4),rng.randint(-20,20)) for _ in range(12)]
            k = rng.randrange(1,12)
            threshold = rng.choice([None,0,14])
            def order(x):
                score = [a*x+b for a,b in lines]
                return tuple(i for i in sorted(range(len(score)),key=lambda i:-score[i])
                             if threshold is None or score[i]>=threshold)[:k]
            actual = [seg.output for seg in rank_intervals(lines,k,-20,21,threshold=threshold)
                      for _ in range(seg.lo,seg.hi+1)]
            self.assertEqual(actual,[order(x) for x in range(-20,21)])
            tuned = tune([lines,lines],k,-20,21,lambda i,out:sum(out),threshold=threshold)
            best = max(range(-20,21),key=lambda x:sum(order(x)))
            self.assertEqual(tuned[:2],(best,2*sum(order(best))))

if __name__ == '__main__':
    unittest.main()
