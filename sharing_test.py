"""Batch equivalence, admission, order, sharing limits and extension tests."""
from itertools import product
from pathlib import Path
import random
from tempfile import TemporaryDirectory
from unittest.mock import patch

import isc
from examples.guarded.hot import crossing, feasible, ranks, cost
from examples.sites.port import exceed


def exercise():
    rng = random.Random(5017)
    with isc.Suite(strict=True) as suite:
        f, g, p, t = map(suite.wrap, (ranks, exceed, feasible, crossing))
        assert 'shared_answers' in suite.report['statements']
        calls = [(f, (m,n,k)) for m,n in product(range(5), repeat=2)
                 for k in range(m*n+3)]
        calls += [(g, (m,n,k,b)) for m,n in product(range(4),repeat=2)
                  for k in range(m*n+3) for b in (-1,0,1,3,15,100)]
        left, right = [-2,1,1,3], (2,4,2**140)
        calls += [(p, (a,b,i)) for a,b in [(left,right),([],()),(right,left)]
                  for i in (0,1,3,4,5,2**140)]
        calls += [(t, (i,2,1,3)) for i in range(25)]
        rng.shuffle(calls)
        expected = [fn.original(*args) for fn,args in calls]
        for pos,call in [(3,(t,(1,0,0,0))), (75,(g,(-1,1,1,0))),
                         (0,(f,(True,1,1))), (83,(f,(3,4,10**9))),
                         (91,(p,([1],(True,),3))), (50,(g,(3,2,0)))]:
            calls.insert(pos,call)
            expected.insert(pos,None)
        report = {}
        assert suite.try_many(iter(calls), report=report) == expected
        assert report['pairs']['builds'] == 3 and report['pairs']['users'] == 18
        assert report['rank_table']['users'] > 500
        assert suite.try_many(calls, share=False, report=report) == expected and not report
        assert not f.stats and not g.stats
        args = [(left,right,5), (left.copy(),right,4)]
        assert p.try_many(args,report=report) == [feasible(*x) for x in args]
        assert report['pairs']==dict(builds=1, users=2, units=7)
        left.append(0)
        assert p.try_many(args,report=report) == [feasible(*x) for x in args] and not report
        batch = [(f,(8,10**9,3000)), (g,(9000,8,3001,0)), (f,(8,5000,2900))]
        assert suite.try_many(batch,report=report)==suite.try_many(batch,share=False)
        assert report == {'rank_table':dict(builds=1,users=3,units=3001)}
        # Different answers, one unrestricted row. At the next score
        # the same correction would over-subtract the first double shift.
        for m in range(3,9):
            asks = [(m,n,2*n+2) for n in range(9,22)]
            got = f.try_many(asks,report=report)
            assert got == f.try_many(asks,share=False) and len(set(got))>1
            assert report == {'rank_table':dict(builds=1,users=13,units=45)}
            past = [(m,n,2*n+3) for n in range(9,22)]
            assert f.try_many(past,report=report)==f.try_many(past,share=False) and not report
        assert f.try_many([],report=report)==[] and not report
        assert f.try_many([(0,0,0)],report=report)==[1] and not report
        assert g.try_fast(10**60,10**80,0,0)==0
        assert g.check(0,10**60,10**80,0,0)==0
        assert g.check(1,10**60,10**80,0,0) is None
        rows = [(3,i,41) for i in range(3,300) for _ in range(2)]
        assert f.try_many(rows,report=report)==f.try_many(rows,share=False)
        # Bound the planner even when all keys are repeated.
        lists = [([i],[i+1],i+2) for i in range(280) for _ in range(2)]
        assert p.try_many(lists,report=report)==[feasible(*x) for x in lists]
        assert report['pairs']['builds']==256
        original=suite._roundtrip
        def corrupt(packet):
            fields=original(packet).split(b'|')
            fields[1]=b'1,1,0;0,0,0'
            return b'|'.join(fields)
        with patch.object(suite,'_roundtrip',side_effect=corrupt):
            assert suite.try_many(batch,report=report)==[None]*3
            assert suite.error and not report
        assert f(2,3,4)==ranks(2,3,4)
    assert f.try_many([(1,2,3)]*2)==[None,None]


def extension():
    # An external plugin can share exact duplicates without changing the registry.
    with TemporaryDirectory() as tmp:
        d=Path(tmp)
        (d/'plugin.json').write_text('{"name":"factor","replaces":"affine"}')
        (d/'Rule.lean').write_text((Path(isc.__file__).parent/'rules/affine/Rule.lean').read_text())
        share=d/'Share.lean'
        share.write_text("""
def demand (r : Request) := (r, 1)
def prepare (r : Request) (_ : Nat) := fast r
def consume (_ : Request) (x : Int) := x
theorem consume_ok (r : Request) (_ : guard r = true) (w : Nat) (_ : (demand r).2 ≤ w) :
    consume r (prepare (demand r).1 w) = fast r := rfl
""")
        with isc.Suite(only=['factor'],extra=[d],strict=True) as suite:
            report={}
            assert suite.wrap(cost).try_many([(5,2,-1)]*2,report=report)==[15]*2
            assert report['factor']['builds']==1
        share.write_text(share.read_text().replace(':= x\n',':= x+1\n'))
        with isc.Suite(only=['factor'],extra=[d]) as bad:
            assert bad.error and 'failed' in bad.error


if __name__=='__main__':
    exercise()
    extension()
    print('Shared batches, caps, fallback, plugin extension and proof rejection passed')
