"""Compare generated projections against independent product-order enumeration."""
from itertools import product
from random import Random

from finite import Answer, BudgetError, compile_search, compile_batch
from native_test import expect


def reference(domains,score,gate,mode):
    allowed = [(score(x) if mode else 0,x) for x in product(*domains) if gate(x)]
    if not allowed:
        return Answer(None,0,None)
    value = (max if mode==2 else min)(v for v,_ in allowed)
    tied = [x for v,x in allowed if v==value]
    return Answer(value,len(tied),tied[0])


def verify(batch, cases):
    for mode,op in enumerate((None,batch.minimum,batch.maximum)):
        expected = tuple(reference(*case,mode) for case in cases)
        if mode:
            assert op()==expected
        else:
            assert batch.count()==tuple(a.count for a in expected)
            assert batch.first()==tuple(a.witness for a in expected)


def series():
    rng = Random(1244)
    domains = [(1,2,1),(-7,0,1),range(3),range(5),range(4)]
    def case(i,j,c,w):
        def score(x):
            return x[0]*x[1]+x[3]**2+x[0]*x[1]+w*x[i]*x[j]-c
        def gate(x):
            return x[2]!=x[3] and x[i]+x[j]<=c
        return domains,score,gate
    cases = [case(rng.randrange(5),rng.randrange(5),rng.randint(-16,13),rng.randint(-2,2))
             for _ in range(64)]
    plans = [compile_search(d,score=f,where=g) for d,f,g in cases]
    batch = compile_batch(plans,workers=4,method='shared')
    verify(batch,cases)
    assert batch.stats[0]['method']=='shared'
    print('64 changing local terms, duplicate digits and gates matched in all four operations')


def edits():
    d = [range(4)]*5
    table = {(i,a):0 for i in range(5) for a in range(4)}
    def score(x):
        return sum(table[i,x[i]] for i in range(5))
    p = compile_search(d,score=score,score_table=table)
    expect(KeyError,lambda:p.with_scores({(4,0):1,'unknown':2}))
    plans = [p]
    for key in table:
        plans.append(p.with_scores({key:-1}))
    batch = compile_batch(plans)
    assert batch.stats[0]['method']=='shared' and batch.stats[0]['bins']==21
    got = batch.minimum()
    assert got[0]==Answer(0,1024,(0,)*5)
    for (i,a),result in zip(table,got[1:]):
        assert result==Answer(-1,256,tuple(a if j==i else 0 for j in range(5)))
    assert p.minimum().value==0 and set(table.values())=={0}
    assert compile_batch([]).minimum()==()
    expect(ValueError,lambda:compile_batch(plans,workers=0))
    print('Snapshots preserve the input and automatically share 21 queries')


def mixed():
    # Equal radices with different values require separate witness decoding.
    def price(x):
        return (x[0]+x[1])%2
    def cutoff(x):
        return sum(x[i] for i in range(4))<=3
    p=compile_search([range(5),range(3)],score=price)
    q=compile_search([range(4)]*4,where=cutoff)
    a=compile_search([(2,3,4,5,6),(-2,1,4)],score=price)
    batch=compile_batch([p,q,a],method='auto')
    assert [s['method'] for s in batch.stats]==['shared','separate']
    assert batch.count()==(15,35,15)
    assert batch.first()==((0,0),(0,0,0,0),(2,-2))
    assert batch.minimum()[2]==Answer(0,8,(2,-2))
    print('Mixed groups preserve query order and per-query domain values')


def bundled_proofs():
    from finite.proofs import bundle_native, native_model
    def score(x):
        return x[0] % 2
    p = compile_search([range(4)], score=score)
    q = compile_search([range(4)])
    batch = compile_batch([p,p,q], method='separate')
    files = list(batch.certificates())
    assert len(files)==1 and files[0].count('namespace Case')==2
    assert 'namespace Case1' in files[0] and 'end Case1' in files[0]
    assert next(batch.certificates(scoring=False)).count('namespace Case')==1
    prefix = native_model()
    sample = [prefix+'example : True := trivial',prefix+'example : 0 = 0 := rfl']
    assert len(list(bundle_native(sample,limit=1)))==2
    expect(ValueError,lambda:list(bundle_native(['bad prefix'])))
    expect(ValueError,lambda:list(bundle_native([prefix])))
    print('Distinct fallback certificates preserved across deduplication and chunk boundaries')


def limits():
    def total(x):
        return sum(x[i] for i in range(3))<=3
    d = [range(4)]*3
    p = compile_search(d,where=total)
    q = compile_search([range(2)]*70)
    batch = compile_batch([p,q,p,q])
    assert batch.count()==(20,2**70,20,2**70)
    expect(BudgetError,lambda:compile_batch([q,q],method='shared'))
    expect(ValueError,lambda:compile_batch([p,p],method='shared'))
    expect(ValueError,batch.certificate)
    def constant(x):
        return -5
    def never(x):
        return False
    m = compile_search([],score=constant)
    n = compile_search([],where=never)
    assert compile_batch([m,n],method='shared').maximum()==(Answer(-5,1,()),Answer(None,0,None))
    print('Sparse, packed, scalar and empty cases passed')


if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    series()
    edits()
    mixed()
    bundled_proofs()
    limits()
