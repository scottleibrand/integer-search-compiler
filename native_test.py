"""Compare dense reductions with unbounded Python on changing finite tables."""
import argparse
from itertools import product
from math import prod
from random import Random
from finite import compile_search, Answer, BudgetError


def expect(error, call):
    try:
        call()
    except error:
        return
    raise AssertionError(error)


def verify(runner, domains, score, valid):
    entries = [(score(x),x) for x in product(*domains) if valid(x)]
    def optimal(op):
        if not entries:
            return Answer(None,0,None)
        value = op(v for v,_ in entries)
        ties = [x for v,x in entries if v==value]
        return Answer(value,len(ties),ties[0])
    low, high = optimal(min), optimal(max)
    for device in runner.devices:
        for merge in (True,False):
            kw = dict(device=device,merge=merge)
            assert runner.minimum(**kw)==low
            assert runner.maximum(**kw)==high
            assert runner.count(**kw)==len(entries)
            assert runner.first(**kw)==(entries[0][1] if entries else None)
            assert runner.exists(**kw)==bool(entries)
    assert runner.minimum()==low


def main(device):
    rng = Random(817)
    domains = [range(n) for n in (7,7,5,6,6,2)]
    # Changes in class sizes, actual representatives, feasibility, ties and signs.
    def score(x):
        return bias + sum(table[i][x[i]][x[i+1]] for i in range(5)) + x[1]*x[3]*x[5]
    def valid(x):
        return enabled and x[0] != x[1] and (x[4]+x[5]) % 3 != 1
    for step in range(10):
        enabled = step!=3
        bias = rng.randrange(-300,300)
        table = []
        for a,b in zip(domains,domains[1:]):
            period = rng.randrange(2,8)
            table.append([[((u%period)*(v%period)+u%period-v%period)*(1-2*(step%2)) for v in b] for u in a])
        p = compile_search(domains,score=score,where=valid)
        if step==0:
            runner = p.native(device=device, workers=4, method='dense')
            print('devices',runner.devices,flush=True)
        else:
            runner.bind(p)
        verify(runner,domains,score,valid)
        runner.minimum()
        distinct = runner.stats['distinct_candidates']
        p.minimum()
        assert p.stats['distinct_candidates']==distinct
        assert distinct <= prod(map(len,domains))
    print('10 changing tables with original-order witnesses and verified grouping',flush=True)
    expect(ValueError,lambda:runner.bind(compile_search([range(2)])))
    assert runner.count()==p.count()
    runner.close()
    expect(RuntimeError,runner.minimum)

    table = {(a,b):0 for a,b in product(range(8), repeat=2)}
    def dynamic(x):
        return sum(table[x[i],x[i+1]] for i in range(3))
    def gate(x):
        return x[0] < 5
    def bad(x):
        return table[x[0],x[1]] + 1
    d = [range(8)]*4
    expect(ValueError,lambda:compile_search(d,score=bad,score_table=table))
    dynamic_plan = compile_search(d,score=dynamic,where=gate,score_table=table)
    with dynamic_plan.native(device=device,workers=3,method='dense') as r:
        for mod in (1,2,8,3,1):
            changed = {(a,b):(a%mod)-(b%mod) for a,b in table}
            r.bind_scores(changed)
            def reference(x):
                return sum(changed[x[i],x[i+1]] for i in range(3))
            verify(r,d,reference,gate)
        # (1, 2) is read in all three score terms. Update every occurrence.
        r.update_scores({(1,2):-7,(2,1):3})
        changed.update({(1,2):-7,(2,1):3})
        verify(r,d,reference,gate)
        previous=r.minimum()
        expect(OverflowError,lambda:r.update_scores({(0,1):2**62}))
        expect(KeyError,lambda:r.update_scores({(1,2):2,(9,9):1}))
        assert previous==r.minimum()
        expect(KeyError,lambda:r.bind_scores({}))
        expect(OverflowError,lambda:r.bind_scores({k:2**62 for k in table}))
        assert r.minimum()==previous
    print('Direct score updates split and rejoin initially constant axes',flush=True)

    def distinct(x):
        return all((x[i]-x[j]) % 6 != 0 for i in range(6) for j in range(i))
    large = compile_search([range(60)]*6,where=distinct)
    # 46.7 billion original candidates exceed the GPU count bound.
    expect(OverflowError, lambda:large.native(device='metal'))
    with large.native(device='cpu') as r:
        assert r.count()==720_000_000 and r.stats['distinct_candidates']==46_656
        assert r.first()==tuple(range(6))
        expect(BudgetError,lambda:r.count(merge=False))
    print('46,656 representatives and 720,000,000 solutions, raw budget enforced',flush=True)

    def cost(x):
        return x[0] * scale
    def limit(x):
        return sum(x[i] for i in range(2)) <= 1
    scale = 1<<62
    wide=compile_search([[1,0,1]],score=cost)
    expect(OverflowError,lambda:wide.native(device='metal'))
    with wide.native(device='cpu',workers=1) as r:
        assert r.maximum()==Answer(scale,2,(1,))
        scale = 1<<63
        expect(OverflowError,lambda:r.bind(compile_search([[1,0,1]],score=cost)))
    expect(OverflowError,lambda:compile_search([range(2)]*63).native(method='dense'))
    expect(ValueError,lambda:compile_search([range(2)]*2,where=limit).native())
    with compile_search([]).native(device='cpu') as r:
        assert r.minimum()==Answer(0,1,())
    print('Empty product, duplicate coordinates, overflow and unsupported plan checks passed')


if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    ap=argparse.ArgumentParser(description=__doc__)
    backend=ap.add_mutually_exclusive_group()
    backend.add_argument('--cpu-only',action='store_true')
    backend.add_argument('--metal',action='store_true')
    args=ap.parse_args()
    main('cpu' if args.cpu_only else 'metal' if args.metal else 'auto')
