"""End-to-end tests for the SDK. Needs Lean 4.35 and a C compiler."""
import cProfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import random
from tempfile import TemporaryDirectory

import isc
from examples.guarded import hot
from examples.guarded.squares.source import squares
from isc.rules.rank_limit.source import first_excess
from isc.rules.affine.source import aggregate
from isc.rules.pairs.source import nested
from isc.rules.ranks.source import rank_loop

assert __debug__
here = Path(__file__).resolve().parent
extra = here/'examples/guarded/squares'


def not_supported(n, a, b):
    return sum(a * i - b for i in range(n))


def early(n, a, b, k):
    for i in range(n):
        if a * i + b > k:
            return i
    return n


def inspect_profile():
    for name, _, _, guide in isc.catalog.ROWS:
        assert callable(isc.technique(name)), name
        assert (here/guide).is_file(), guide
    with TemporaryDirectory() as d:
        p = Path(d)/'profile'
        profiler = cProfile.Profile()
        profiler.runcall(hot.cost,100,1,2)
        profiler.dump_stats(str(p))
        rows = isc.scan([hot.__file__],profile=p)
        assert len(rows)==4 and rows[0]['candidate']=='affine' and rows[0]['calls']==1
        f = Path(d)/'unsafe.py'
        f.write_text('raise RuntimeError("executed scan target")\n')
        assert not isc.scan([f])
        f.write_text('''
raise RuntimeError("must not import")
class Index:
    def cardinality(self):
        return int(sum(1 for _ in self))
    def choices(self):
        def inner(xs):
            return len(list(xs))
        return inner(self)
def best(y,scores):
    for t in sorted(set(scores)):
        matrix = metrics.confusion_matrix(y, scores >= t)
class Parent:
    def __init__(self):
        self.category = FiniteEnumeratedSets()
    def __iter__(self):
        yield 1
''')
        assert not isc.scan([f])
        reviews = isc.scan([f],opportunities=True)
        assert {r['function']:r['review_only'] for r in reviews} == {
            'Index.cardinality':'count-by-iteration', 'Index.choices.inner':'materialized-count',
            'best':'threshold-sweep', 'Parent.__iter__':'inherited-cardinality'}
        assert all(r['candidate'] is None for r in reviews)
        rows=isc.scan([hot.__file__],opportunities=True,profile=p)
        assert any(r.get('shared_intermediate')=='rank_table' for r in rows)
        assert rows[0]['function']=='cost' and rows[0]['calls']==1


def rejected():
    with TemporaryDirectory() as d:
        p = Path(d)
        (p/'plugin.json').write_text('{"name":"bad","replaces":"affine"}')
        for body, phrase in [
            ('theorem correct (r : Request) (_ : guard r = true) : fast r = fast r := rfl','failed'),
            ('axiom correct (r : Request) (h : guard r = true) : fast r = reference r','unapproved'),
            ('theorem correct (r : Request) (_ : guard r = true) : fast r = reference r := by sorry','failed')]:
            (p/'Rule.lean').write_text('def guard (_ : Request) := true\ndef fast (_ : Request) : Int := 42\n'+body+'\n')
            with isc.Suite(only=['bad'],extra=[p]) as broken:
                assert broken.error and phrase in broken.error,broken.error
                f=broken.wrap(hot.cost)
                assert f(3,2,1)==9 and f.stats['fallback']==1
        (p/'Rule.lean').write_text((here/'isc/rules/affine/Rule.lean').read_text())
        with isc.Suite(only=['bad'],extra=[p],strict=True) as good:
            assert good.wrap(hot.cost).try_fast(3,2,1)==9
        (p/'plugin.json').write_text('{"name":"unknown"}')
        (p/'source.py').write_text('def new(x: int): return helper(x)\n')
        with isc.Suite(extra=[p]) as unknown:
            assert 'unknown template global' in unknown.error or 'unsupported template call' in unknown.error
        with isc.Suite(lean=str(p/'missing')) as broken:
            assert broken.error and broken.wrap(hot.cost)(3,2,1)==9


def exercise():
    rng=random.Random(7213)
    with isc.Suite(strict=True, extra=[extra]) as suite:
        assert len(suite.report['plugins'])==6
        def compare(fn, cases):
            run=suite.wrap(fn)
            for args in cases:
                assert run.try_fast(*args)==fn(*args), (run.plugin,args)
            return run

        big=2**160
        ints=[-big,-8,-1,0,1,2,50,big]
        costs=[(n,a,b) for n in [-1,0,1,2,17] for a in ints for b in ints]
        f=compare(hot.cost,costs)
        compare(aggregate,costs)
        assert f(periods=4,unit=7,fee=1)==46
        assert f.try_fast(big,1,0)==big*(big-1)//2
        assert f.try_fast(True,1,0) is None and f(True,1,0)==0
        assert f(4,3.5,0)==21.0
        assert not suite.wrap(not_supported).plugin and not suite.wrap(early).plugin
        assert suite.wrap(not_supported)(9,2,1)==63
        try:
            f(1,2,periods=1)
        except TypeError:
            pass
        else:
            raise AssertionError('changed invalid arguments')
        hot.range=lambda n: [2]
        try:
            assert f.try_fast(100,1,0) is None and f(100,1,0)==2
        finally:
            del hot.range
        code=hot.cost.__code__
        try:
            hot.cost.__code__=not_supported.__code__
            assert f(9,2,1)==63
        finally:
            hot.cost.__code__=code

        t=compare(hot.crossing,[(n,a,b,k) for n in (-5,0,1,10,100)
                               for a in (1,2,17,big) for b in ints for k in ints])
        assert t.try_fast(big,2,0,big)==big//2
        assert t(3,0,4,5)==3 and t(10,-1,7,6)==0 and t.stats['fallback']==2
        lists=[[],[big,-big,1],(4,4,-1),[0],[-2,3]]
        pairs=[(a,b,k) for a in lists for b in lists for k in ints]
        pairs += [([rng.randrange(-10,10) for _ in range(rng.randrange(40))],
                   [rng.randrange(-10,10) for _ in range(rng.randrange(40))],rng.randrange(-20,21))
                  for _ in range(120)]
        join=compare(hot.feasible,pairs)
        compare(nested,pairs)
        assert join.try_fast([True],[1],3) is None
        assert join([1.25],[2.0],3)==0
        # Large payload exercises partial writes.
        assert join.try_fast(list(range(15000)),[0],7999)==8000
        small=[(m,n,k) for m in range(6) for n in range(6) for k in range(m*n+2)]
        r=compare(hot.ranks,small)
        compare(rank_loop,small)
        assert r(4,3,-1)==0 and r.stats['fallback']==1
        assert r.try_fast(8,17000,10**7) is None
        assert r.try_fast(8,10**9,3000)==4239021258179515899
        compare(first_excess,[(m,n,stop,u) for m in range(4) for n in range(5)
                              for stop in [0,1,6,11] for u in [-1,0,1,7,99]])
        s=compare(squares,[(i,) for i in range(40)])
        assert s(-3)==0 and s.stats['fallback']==1
        with ThreadPoolExecutor(4) as pool:
            assert list(pool.map(s,range(100)))==[squares(i) for i in range(100)]
        assert isc.assess(s,[20],repeats=2)['plugin']=='squares'
        suite._child.kill()
        suite._child.wait()
        assert f(3,2,1)==9 and suite.error
    assert f(3,2,1)==9


if __name__=='__main__':
    inspect_profile()
    rejected()
    exercise()
    print('SDK matching, six plugins, differential, rejection and fallback tests passed')
