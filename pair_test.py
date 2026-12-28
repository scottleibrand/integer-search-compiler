"""Compare the connected expansion against raw assignment counts and state DP."""
from itertools import product
from random import Random
from math import prod
from finite.coverage import union_counts,union_histogram
from finite.frontend import BudgetError

def reject(exc,fn):
    try:fn()
    except exc:return
    raise AssertionError('expected rejection')

def main():
    rng = Random(29788)
    for i in range(180):
        labels = [1<<j for j in rng.sample(range(256),rng.randint(2,9))]
        valid = sum(labels)
        rows = []
        for _ in range(2+i%3):
            rng.shuffle(labels)
            split = 2*rng.randint(1,len(labels)//2)
            row = {a|b:1 for a,b in zip(labels[:split:2],labels[1:split:2])}
            row.update({x:1 for x in labels[split:]})
            if rng.randrange(2):
                row[0] = rng.randint(1,9)
            rows.append(row)
        if i%2:
            rows.append({v:1 for v in labels})
        row = {rng.getrandbits(256)&valid:rng.randint(1,10) for _ in range(3)}
        if i%5==0:
            row[0]=2**90+37
        rows.append(row)
        rng.shuffle(rows)
        counted=union_histogram(iter(rows),valid)
        assert counted==union_histogram(rows,valid,method='connected')
        assert counted==union_counts(rows,valid).counts
        assert counted==union_histogram(rows,valid,method='connected',max_parts=12)
        if i<90:
            direct=[0]*(len(labels)+1)
            for choice in product(*rows):
                u=0
                for m in choice:u|=m
                direct[u.bit_count()]+=prod(row[x] for row,x in zip(rows,choice))
            assert counted==tuple(direct)
    # Everywhere identical pairs, disjoint pairs, and four-cycle.
    for pairs in [[3]*4,[3,12,48,192],[3,6,12,9]]:
        rows=[{e:1,**{1<<i:1 for i in range(8) if not (e>>i)&1}} for e in pairs]
        assert union_histogram(rows,255,method='connected')==union_counts(rows,255).counts
    for rows in [[],[{1:1}],[{3:2}]*2,[{1:1,3:1}]*2,[{3:1}]*5]:
        assert union_histogram(rows,3)==union_histogram(rows,3,method='states')
        reject(ValueError,lambda:union_histogram(rows,3,method='connected'))
    rows=[{3:1}]*2
    reject(BudgetError,lambda:union_histogram(rows,3,1,method='connected'))
    assert union_histogram(rows,3,1)==(0,0,1)
    for bad in [{},{5:1},{1:0},{-1:1},{2:False}]:
        reject(ValueError,lambda:union_histogram(rows+[bad],3))
    reject(ValueError,lambda:union_histogram([],1<<256))
    reject(ValueError,lambda:union_histogram([],1,method='unknown'))
    print('180 randomized pair histograms, 90 direct enumerations, sparse masks, duplicates, cycles, budgets and fallback passed')

if __name__=='__main__':
    assert __debug__
    main()
