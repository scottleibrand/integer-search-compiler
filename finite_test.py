"""Deterministic independent checks of objectives, witnesses, and period reductions."""
from collections import Counter
from itertools import product
from math import prod
from random import Random

from finite import compile_search, BudgetError
from finite.coverage import union_counts
from finite_demo import path, powers, residues
from loops.lowering import Scan
from views import Factored

try:
    import numpy as np
except ImportError:
    np = None


def expect(error, fn):
    try:
        fn()
    except error:
        return
    raise AssertionError(error)


def oracle(plan, domains, valid, score):
    matches = [x for x in product(*domains) if valid(x)]
    assert list(plan.matches()) == matches
    assert plan.count() == len(matches)
    assert plan.exists() == bool(matches)
    assert (plan.first() in matches) if matches else plan.first() is None
    if score is not None:
        for op, answer in ((min,plan.minimum()), (max,plan.maximum())):
            values = list(map(score, matches))
            if not values:
                assert (answer.value,answer.count,answer.witness) == (None,0,None)
            else:
                assert answer.value == op(values)
                assert answer.count == values.count(answer.value)
                assert answer.witness in matches and score(answer.witness) == answer.value


def objectives(rng):
    for _ in range(100):
        n = rng.randint(2,6)
        domains = [tuple(rng.randint(-2,3) for _ in range(rng.randint(1,4))) for _ in range(n)]
        edges = [(j,i) for i in range(n) for j in range(i) if rng.randrange(2)]
        data = [rng.randint(-4,5) for _ in range(n)]
        threshold = rng.randint(-4,3)
        caps = [rng.randint(-8,10) for _ in range(3)]
        def score(x):
            return sum((x[i]-x[j])**2 * data[i] for i,j in edges) + x[-1]
        def valid(x):
            return all(x[i]+x[j] >= threshold for i,j in edges) and x[0] != 2
        def windows(x):
            return (all(x[i] != x[j] for i,j in edges)
                    and all(sum((data[i]+k)*x[i] for i in range(n)) < cap for k,cap in enumerate(caps)))
        for backend in (('python','numpy') if np is not None else ('python',)):
            oracle(compile_search(domains, score=score, where=valid, backend=backend), domains, valid, score)
        def cost(x):
            return sum((data[i]-x[i])**2 for i in range(n))
        for fn in (cost, score):
            oracle(compile_search(domains, where=windows, score=fn), domains, windows, fn)
    print('100 random graphs and 100 inequality systems passed, including repeats, ties and empty solutions')


def edge_cases():
    def even(x):
        return x[0] % 2 == 0
    wide = compile_search([range(4100)], where=even)
    assert list(wide.matches()) == [(k,) for k in range(0,4100,2)]
    def expensive(x):
        return (x[0] - x[1]) * 10**100
    def changing(x):
        return x[x[0]]
    def impossible(x):
        return False
    def constant(x):
        return 5
    def repeated(x):
        return x[0] - x[0] + abs(x[1])
    def projected(x):
        return (x[0]**3 * x[1]) % 81 == 0 and (x[0]+x[1])%7 != 0
    def over(x):
        return x[0]*x[1]
    dom = [range(3),range(2)]
    expect(ValueError,lambda: compile_search(dom,score=changing))
    expect(BudgetError,lambda: compile_search(dom,score=over,budget=5))
    expect(OverflowError,lambda: compile_search(dom,score=expensive,backend='numpy').maximum())
    assert compile_search(dom,score=expensive).maximum().value == 2*10**100
    assert compile_search([range(2)]*90).count() == 2**90
    assert compile_search([],score=constant).minimum().witness == ()
    assert compile_search(dom,where=impossible).first() is None
    assert compile_search(dom,score=repeated).minimum().count == 3
    facts = [[Factored({2:a,3:b}) for a in range(3) for b in range(4)], [Factored({3:k}) for k in range(5)]]
    result = compile_search(facts,where=projected)
    assert list(result.matches()) == [xs for xs in product(*facts) if projected([v.exact() for v in xs])]
    assert result.explain()['representations'] == ['capped exponent','residue']
    if np is not None:
        weights = np.arange(9,dtype=np.int64).reshape(3,3)
        def total(x):
            return np.sum([int(weights[x[i], x[i+1]]) for i in range(3)], dtype=object)
        def allowed(x):
            return np.all([x[i] != x[i+1] for i in range(3)])
        def unsafe(x):
            return np.sum([x[0],x[1]])
        d = [np.arange(3)]*4
        oracle(compile_search(d,score=total,where=allowed,backend='numpy'), d, allowed, total)
        expect(ValueError,lambda: compile_search(dom,score=unsafe))
        print('NumPy exact reductions and overflow rejection passed')


def covers(rng):
    for _ in range(100):
        valid = rng.randrange(32)
        rows = [Counter(rng.randrange(32) & valid for _ in range(4)) for _ in range(rng.randrange(6))]
        hist = [0]*(valid.bit_count()+1)
        for xs in product(*rows):
            m = 0
            for x in xs:
                m |= x
            hist[m.bit_count()] += prod(row[x] for row,x in zip(rows,xs))
        got = union_counts(rows, valid)
        assert tuple(hist) == got.counts
        for j, xs in enumerate(got.choices):
            if xs is None:
                assert hist[j] == 0
                continue
            m = 0
            for row,x in zip(rows,xs,strict=True):
                assert row[x] > 0
                m |= x
            assert m.bit_count() == j
    expect(BudgetError,lambda: union_counts([{1:1,2:2}],3,1))
    # A non-unit slope, repeated shifts and bit restrictions exercise collision handling.
    for _ in range(80):
        shifts = tuple(rng.randrange(50) for _ in range(rng.randint(1,7)))
        spec = Scan(rng.choice([1,2,3,5,9,15]),rng.randrange(30),shifts,rng.randint(1,2),rng.randint(1,len(shifts)))
        plan = spec.plan([3,5,7])
        valid = rng.randrange(1<<len(shifts))
        def hits(x):
            return sum(any((spec.scale*x+spec.bias-t)%q == 0 for q in plan.qs)
                       for i,t in enumerate(shifts) if valid>>i&1)
        result = plan.period(valid)
        direct = Counter(hits(x) for x in range(prod(plan.qs)))
        assert result.counts == tuple(direct[i] for i in range(valid.bit_count()+1))
        assert result.passing == sum(n for j,n in direct.items() if j>=spec.need)
        for j,x in enumerate(result.witnesses):
            assert (x is None) == (not direct[j])
            if x is not None:
                assert 0 <= x < result.length and hits(x)==j
    print('100 weighted unions and 80 complete prime-power periods passed')


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    rng = Random(170)
    objectives(rng)
    edge_cases()
    covers(rng)
    path()
    residues()
    powers()
