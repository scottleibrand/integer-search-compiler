"""Differential and large-count tests for native sparse variable elimination."""
from itertools import product
from random import Random
from finite import Answer, BudgetError, compile_search
from native_test import expect, verify
from sparse_demo import score as path_score, valid as path_valid


def changing():
    rng=Random(2657)
    domains=[(0,1,2,1),range(3),range(3),range(4),range(2),range(3),range(2)]
    edges=[(0,1),(0,2),(0,3),(3,4),(4,0),(5,6)]
    costs={(e,x,y):0 for e,(i,j) in enumerate(edges) for x,y in product(domains[i],domains[j])}
    def score(x):
        return sum(costs[e,x[i],x[j]] for e,(i,j) in enumerate(edges))
    def ok(x):
        return enabled and (x[1]+x[2])%3 != mask and x[5]!=x[6]
    def plan():
        return compile_search(domains,score=score,score_table=costs,where=ok,backend='python')
    enabled,mask=True,1
    with plan().native(method='sparse',workers=4) as session:
        for trial in range(100):
            enabled,mask=trial%11!=7,trial%3
            for key in costs:
                costs[key]=rng.randrange(-4,5) if trial%9 else 0
            p=plan()
            session.bind(p)
            verify(session,domains,score,ok)
            actual=session.minimum()
            expected=p.minimum()
            assert (actual.value,actual.count)==(expected.value,expected.count)
            assert p.count()==session.count()
            if enabled:
                key=next(iter(costs))
                costs[key]=-99
                session.update_scores({key:-99})
                direct=min((score(x),x) for x in product(*domains) if ok(x))
                assert session.minimum().value==direct[0]
        before=session.minimum()
        expect(OverflowError,lambda:session.update_scores({key:2**64}))
        assert session.minimum()==before
        expect(ValueError,lambda:session.minimum(device='metal'))
    print('100 tables matched exhaustive min/max/count/first and Python elimination, including edits')


def big():
    p=compile_search([range(3)]*96,score=path_score,where=path_valid)
    with p.native() as r:
        assert r.method=='sparse'
        assert r.minimum()==Answer(95,2**49,(0,1)*48)
        assert r.stats['joined_cells']==858 and r.stats['peak_cells']==9
        assert r.maximum()==Answer(190,2,(0,2)*48)
        assert r.count()==3*2**95
        assert r.stats['distinct_candidates']==3**96
        assert r.first()==(0,1)*48
    # Independent branches have to multiply multiword counts at the root.
    # Forcing the leading digit to 4 also puts the first witness above 2**256.
    n=141
    def star(x):
        return x[0]==4 and all(x[i]!=x[0] for i in range(1,n))
    p=compile_search([range(5)]*n,where=star)
    with p.native() as r:
        answer=Answer(0,4**(n-1),(4,)+(0,)*(n-1))
        assert r.minimum()==answer==r.maximum(merge=False)
        assert r.count()==p.count()==4**(n-1)
    with compile_search([range(2)]*64).native() as r:
        assert r.count()==2**64 and r.count(merge=False)==2**64
    # Two independent components each supply a nontrivial multiword factor.
    def twins(x):
        return (all(x[i]!=x[0] for i in range(1,72))
                and all(x[j]!=x[72] for j in range(73,144)))
    with compile_search([range(4)]*144,where=twins).native() as r:
        assert r.count()==(4*3**71)**2
        assert r.first()==((0,)+(1,)*71)*2
    print('96-step chain, two wide components, 141-coordinate star and 2**64 boundary passed')


def limits():
    def triangle(x):
        return x[0]*x[1] + x[0]*x[2] + x[1]*x[2]
    p=compile_search([range(5)]*3,score=triangle,budget=100)
    with p.native(method='sparse') as r:
        expect(BudgetError,r.minimum)
        assert r.count()==125 and r.stats['joined_cells']==3
    expect(ValueError,lambda:p.native(method='sparse',device='metal'))
    expect(ValueError,lambda:p.native(method='unknown'))
    with compile_search([]).native(method='sparse') as r:
        assert r.minimum()==Answer(0,1,()) and r.first()==()
    def a(x):
        return (x[0]+x[1]) % 80 - 3*x[0] + x[1]*x[2] - x[2]
    # A wide join exercises independent output rows across the worker pool.
    def objective(x):
        return (x[0]+x[1]) % 80 + x[1]*x[2] + (-3*x[0]) + (-x[2])
    wide=[range(80)]*3
    p=compile_search(wide,score=objective,backend='python')
    with p.native(method='sparse',workers=4) as session:
        got=session.maximum()
        ref=p.maximum()
        assert (got.value,got.count)==(ref.value,ref.count)
        assert a(got.witness)==ref.value
    print('Independent feasibility schedule, join budget, empty product and threaded rows passed')


if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    changing()
    big()
    limits()
