"""Exhaustive small equal-share elections and generic grid tests."""
from fractions import Fraction as Q
from random import Random

from equal_shares import EqualShares
from parametric import first_hits, partition


def reference(n, costs, support, budget, priority):
    # Exhaustively try every prefix of the individually sorted supporters.
    funds = [Q(budget,n)]*n
    wins = []
    while True:
        possible = []
        for c,cost in costs.items():
            if c in wins:
                continue
            xs = sorted(funds[j] for j in support[c])
            if sum(xs) < cost:
                continue
            # At a feasible price, any group of k voters can pay no more
            # than k times the cap plus the other voters' balances.
            price = max((cost-sum(xs[:j],Q()))/(len(xs)-j) for j in range(len(xs)))
            assert sum(min(price,x) for x in xs)==cost
            possible.append((price/cost,cost,-len(xs),priority.index(c),price,c))
        if not possible:
            return tuple(wins)
        *_,price,winner = min(possible)
        wins.append(winner)
        for i in support[winner]:
            funds[i] -= min(funds[i],price)


def main():
    rng = Random(167)
    tested = 0
    for _ in range(120):
        n = rng.randint(1,7)
        order = list(range(rng.randint(1,6)))
        costs = {p:rng.randint(1,12) for p in order}
        support = {p:rng.sample(range(n),rng.randint(1,n)) for p in order}
        rng.shuffle(order)
        rule = EqualShares(n,costs,support,order=order)
        total = sum(costs.values())
        alternate = EqualShares(n,costs,support,order=order,sparse=True)
        other = {}
        for p in alternate.paths(0,total+1,record=True):
            for b in range(p.lo,p.hi+1):
                assert all(a*b+t >= 0 for a,t in p.guards)
                other[b] = p.output
        fixed = {}
        for p in rule.paths(0,total+1,record=True):
            for b in range(p.lo,p.hi+1):
                assert b not in fixed
                assert all(a*b+t>=0 for a,t in p.guards)
                fixed[b] = p.output
        cache = {}
        def point(b):
            if b not in cache:
                cache[b] = reference(n,costs,support,b,order)
            return cache[b]

        complete = [w for lo,hi,w in rule.completed(0,total+1) for _ in range(lo,hi+1)]
        assert len(complete)==len(fixed)==total+1
        for b in range(total+1):
            w = point(b)
            assert w == fixed[b] == rule.fixed(b) == other[b] == alternate.fixed(b)
            k = b//n
            while any(c not in w and sum(costs[i] for i in w)+costs[c]<=b for c in order):
                k+=1
                nxt = point(k*n)
                if sum(costs[i] for i in nxt)>b:
                    break
                w = nxt
            assert w == complete[b]
            tested += 1

    for _ in range(500):
        o,t,r = sorted(rng.sample(range(-300,300),3))
        blocks = list(first_hits(o,t,r,100))
        assert blocks[0][0]==1 and blocks[-1][1]==100
        assert all(a[1]+1==b[0] and a[2]!=b[2] for a,b in zip(blocks,blocks[1:]))
        for l,h,in_range in blocks:
            for s in range(l,h+1):
                pos=o
                while pos<t:
                    pos+=s
                assert (pos<r)==in_range
    for bad in [lambda:EqualShares(2,{1:1},{1:[0,0]}),
                lambda:EqualShares(1,{1:2,2:2},{1:[0],2:[0]}).fixed(2),
                lambda:EqualShares(4,{1:1},{1:[4]}),
                lambda:EqualShares(3,{1:2},{1:[0]},order=[2]),
                lambda:list(EqualShares(2,{1:1},{1:[]}).completed(0,2)),
                lambda:next(partition(lambda p:(),0,5)).certificate(),
                lambda:list(first_hits(5,1,2,10))]:
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError('expected rejection')
    print('120 profiles,',tested,'budget checks, 500 step partitions and seven rejections passed')


if __name__=='__main__':
    main()
