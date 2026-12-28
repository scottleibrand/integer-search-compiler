"""Differential and boundary tests for exact word plans."""
from collections import Counter
from itertools import product, combinations, combinations_with_replacement
from math import comb
from random import Random

from finite import compile_sum,count_box_le,BudgetError
from finite.coverage import union_counts,union_histogram
from finite.word import compile_union, BASE

assert __debug__
rng=Random(441)


def reject(exc,f):
    try:
        f()
    except exc:
        return
    raise AssertionError("unexpected acceptance")


def small():
    for _ in range(240):
        domains=[range(rng.randrange(-4,5),12,rng.randrange(3,8))[::rng.choice((-1,1))]
                 for _ in range(rng.randint(1,5))]
        for order in ("free","strict","weak"):
            ds=domains if order=="free" else [domains[0]]*len(domains)
            if order=="strict" and len(ds)>len(ds[0]):
                continue
            choices=(product(*ds) if order=="free" else
                     (combinations if order=="strict" else combinations_with_replacement)(ds[0],len(ds)))
            exact=Counter(map(sum,choices))
            plan=compile_sum(ds,order=order,native=True)
            assert plan.arithmetic.bits==64
            for k in range(plan.minimum-2,plan.maximum+3):
                assert plan.count_eq(k)==exact[k]
    for m in range(16):
        for n in range(16):
            for k in range(-1,m*n+2):
                assert count_box_le(m,n,k)==count_box_le(m,n,k,native=True)
    print("240 signed/strided range families and all cutoffs on 256 rank shapes")


def widths():
    for m,n,path in [(8,2500,"point"),(6,17000,"point"),(8,2700,"check"),
                     (8,3000,"wide"),(5,5000,"mass"),(9,5000,"wide")]:
        ds=[range(m+n)]*m
        p=compile_sum(ds,order="strict",native=True)
        w=compile_sum(ds,order="strict",native="wide")
        assert p.arithmetic.reason==path
        assert p.arithmetic.retried==(n==3000)
        assert tuple(p.table)==tuple(w.table)
        assert p.total==comb(m+n,m)
        for k in (0,17,m*n//4,m*n//2-1,m*n//2,m*n-1,m*n):
            expected=count_box_le(m,n,k)
            assert expected==p.count_le(p.minimum+k)==count_box_le(m,n,k,native=True)
        print("rank",m,n,p.arithmetic)
    for d in (24,25,26,27,40,100):
        ds=[range(1,7)]*d
        p=compile_sum(ds,native=True)
        q=compile_sum(ds)
        assert all(p.count_le(v)==q.count_le(v) for v in range(6*d+2))
        print("dice",d,p.arithmetic)
    for d in (63,64,65,66,67,68,127,128,129):
        p=compile_sum([range(2)]*d,native=True)
        assert all(p.count_eq(i)==comb(d,i) for i in range(d+1))
    p=compile_sum([range(10**9+8)]*8,order="strict",native=True)
    assert p.arithmetic is None and p.period==840
    assert count_box_le(5000000,5000000,4,native=True)==12
    reject(ValueError,lambda:compile_sum([range(4)],native="unsafe"))
    print("whole powers of two, huge fallback, tiny tail and rejection checks passed")


def coverage():
    for i in range(240):
        labels=[1<<j for j in rng.sample(range(256),rng.randint(2,12))]
        valid=sum(labels)
        rows=[]
        for _ in range(rng.randint(2,4)):
            rng.shuffle(labels)
            s=2*rng.randint(1,len(labels)//2)
            r={x|y:1 for x,y in zip(labels[:s:2],labels[1:s:2])}
            r.update({v:1 for v in labels[s:]})
            if i%3:
                r[0]=rng.randint(1,10)
            rows.append(r)
        if i%2:
            rows.append({v:1 for v in labels})
        if i%5:
            rows.append({rng.getrandbits(256)&valid:rng.randrange(1,2**(1+i%61))
                         for _ in range(3)})
        rng.shuffle(rows)
        expected=union_counts(rows,valid).counts
        for basis in ("differences","moments"):
            assert compile_union(rows,valid,basis=basis)[0]==expected
            assert compile_union(rows,valid,wide=True,basis=basis)[0]==expected
    rows=[{3:1}]*2
    assert compile_union(rows,3)[0]==(0,0,1)
    # Same total of exactly 2^64 in both cases. One fits, one must retry.
    rows=[{3:1,0:1}]*2
    for mask in (0,3):
        data=rows+[{mask:BASE//4}]
        hist,a=compile_union(data,3)
        assert hist==union_counts(data,3).counts and a.retried==(mask==3)
    assert compile_union([{(1<<319)|1:1}]*2,(1<<319)|1)[0]==(0,0,1)
    reject(BudgetError,lambda:compile_union(rows,3,budget=1))
    reject(ValueError,lambda:compile_union(rows,1<<320))
    reject(ValueError,lambda:compile_union(rows+[{1:-1}],3))
    for mult in [2, BASE, BASE**3]:
        data=rows+[{0:mult}]
        assert union_histogram(iter(data),3,method="native")==union_counts(data,3).counts
    reject(OverflowError,lambda:compile_union(rows+[{0:BASE}],3))
    reject(OverflowError,lambda:compile_union(rows+[{0:BASE-1}]*2,3))
    print("240 weighted unions, mixed signs internally, retries and 320-bit boundary passed")


small()
widths()
coverage()

# Both dimensions may be much larger than the observed lower tail.
from unittest.mock import patch
import finite.word as word
with patch.object(word, '_prefix', wraps=word._prefix) as calls:
    assert count_box_le(8,10**9,3000,native=True) == 4239021258179515899
    assert calls.call_args.args[:2] == (8*3000,comb(3008,8))
for m,n,k in [(3,10**20,80),(101,2**90,17),(10**12,10**18,18),(18,19,17),(8,10**9,3000)]:
    expected=count_box_le(m,n,k)
    for mode in (True,'wide'):
        assert count_box_le(n,m,k,native=mode)==expected
        if m<=1000:
            assert count_box_le(m,n,m*n-1-k,native=mode)==comb(m+n,m)-expected
print("Clipped dimensions, native entry, swaps and upper-tail mass passed")
with patch.object(word, '_prefix', wraps=word._prefix) as calls:
    for k in (7559,7560,12000):
        assert count_box_le(8,10**9,k,native=True)==count_box_le(8,10**9,k)
    assert calls.call_count==1
print("Short prefix selected below 7560, periodic path preserved at and above it")

# Shared rank probabilities. Include the first score needing a double shift.
from finite import rank_batch
report = {}
cases = [(m,n,k) for m in range(3,13) for n in range(13,22)
         for k in (n, n+1, 2*n, 2*n+2, 2*n+3, 2*n+4, m*n//2, m*n-1)]
cases += [(n,m,k) for m,n,k in cases]
cases += [(0,0,0), (2,2,-1), (1,6,4), (8,10**9,5000), (8,10**9,3000),
          (20,400,803), (20,400,804), (21,10**9,399), (21,10**9,400)]
rng.shuffle(cases)
assert rank_batch(iter(cases),native=True,report=report)==[count_box_le(*c) for c in cases]
assert report['corrections'] and report['independent'] and report['builds'] > 1
varied=[(8,17000+i,33095+i) for i in range(8)]
assert rank_batch(varied, native=True, report=report)==[count_box_le(*c) for c in varied]
assert report==dict(builds=1,users=8,corrections=8,independent=0)
mixed = cases[:180]+[(m,n,k+1,v) for m,n,k in cases[:180] for v in
                      (0, count_box_le(m,n,k)-1, count_box_le(m,n,k), 2**200)]
assert rank_batch(mixed,native=True)==rank_batch(mixed)
assert rank_batch([(3,3,0,0),(3,3,10,-1),(3,3,-1)],native=True)==[0,0,0]
reject(ValueError,lambda:rank_batch([(3,4,-1,1)]))
assert rank_batch([])==[]
reject(ValueError,lambda:rank_batch([(3,-1,30)]*2,native=True))
reject(BudgetError,lambda:rank_batch([(8,17000,33095)]*2,native=True,budget=30))
print("Shared CPU prefixes, corrected tails, word widths and declines passed")
