"""Regression controls for native range_counts. Run with Python 3.10+."""
from collections import Counter
from itertools import product
from random import Random

from finite import compile_search, BudgetError


def test_random():
    rnd = Random(10214)
    for rep in range(240):
        n = rnd.randint(2,6)
        dom = [[rnd.randint(-2,2) for _ in range(rnd.randint(1,4))] for _ in range(n)]
        caps = [rnd.randint(-7,12) for _ in range(rep%7)]
        matrix = [[rnd.randint(-5,5) for _ in range(n)] for _ in caps]
        scale = 100000 if rep%11==0 else 1

        def test(x):
            return (x[0]+x[1]!=1 and
                    all(sum(matrix[j][i]*x[i]*scale for i in range(n))<=caps[j]*scale
                        for j in range(len(caps))))

        def gate(x):
            return sum((x[0]*x[1],x[1],-1,2))<2 and x[0]!=2

        pred = gate if rep%5==0 else test
        p = compile_search(dom, where=pred)
        rows = [x for x in product(*dom) if pred(x)]
        assert p.range_counts() == ({(0,0):len(rows)} if rows else {})
        expected = Counter((max(map(abs,x)),sum(t!=0 for t in x)) for x in rows)
        got = p.range_counts(levels=[list(map(abs,d)) for d in dom],
                             weights=[[int(t!=0) for t in d] for d in dom],
                             width=rnd.choice([1,9,64,200,8192]))
        assert got==expected,(got,expected)


def test_sweep():
    # Force the probe to exhaust its budget. The reference uses packed rows.
    for n in (20,21,22,23):
        a = [i*53%37-21 for i in range(n)]
        b = [i*97%47-20 for i in range(n)]
        rows = [a,b]
        def test(x):
            return all(sum(sign*rows[k][i]*x[i] for i in range(n))<=29
                       for k in (0,1) for sign in (-1,1))
        plan = compile_search([(-1,1)]*n,where=test)
        assert plan.range_counts()=={(0,0):plan.count()}

    def big(x):
        return sum((x[0],x[1]))<=2**63 and sum((x[1],-x[0]))<=0
    p = compile_search([(0,2**63),(0,1)],where=big)
    assert p.range_counts()=={(0,0):2}
    assert compile_search([(0,1)]*50).range_counts()=={(0,0):2**50}


def test_large():
    from math import comb
    n = 112

    def rare(x):
        return sum(x[i] for i in range(n)) <= 3

    def both(x):
        return (sum(x[i] for i in range(n)) <= 3 and
                sum(x[i] for i in range(0,n,2)) <= 1)

    def wide(x):
        return sum(x[i] for i in range(n)) <= 57

    d = [(0,1)]*n
    a = sum(comb(n,i) for i in range(4))
    b = sum(comb(56,i)*comb(56,j) for i in (0,1) for j in range(4-i))
    assert compile_search(d,where=rare).range_counts()=={(0,0):a}
    assert compile_search(d,where=both).range_counts()=={(0,0):b}
    expect(BudgetError,lambda:compile_search(d,where=wide,budget=10000).range_counts())


def expect(exc, fn):
    try:
        fn()
    except exc:
        return
    raise AssertionError('missing rejection')


if __name__=='__main__':
    test_large()
    test_random()
    test_sweep()
    expect(OverflowError,lambda:compile_search([(0,1)]*64).range_counts())
    expect(ValueError,lambda:compile_search([(1,)]).range_counts(weights=[[-1]]))
    expect(BudgetError,lambda:compile_search([(1,2)],budget=2).range_counts())
    print('240 random models with two outputs, four sweep controls, 112-axis sparse tails, wide and rejection checks passed')
