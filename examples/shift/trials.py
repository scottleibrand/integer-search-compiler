"""Fixed workloads and an independent integer oracle. No imports from either entry."""
from itertools import combinations
from math import comb
from random import Random


def batches():
    rng = Random(472390)
    return [(m, d, rng.sample(range(lo, hi+1), size)) for m,d,lo,hi,size in [
        (3, 40, 200, 900, 64), (5, 200, 1500, 2150, 128),
        (6, 40, 200, 3200, 32), (7, 200, 4000, 6000, 256),
        (8, 200, 17000, 20000, 128), (8, 40, 800, 1600, 32)]]


def reference(m, d, ns):
    # Prefix of 1 / ((1-x) * product(1-x^j)).
    p = [1] * (m*max(ns)+1)
    for j in range(1, m+1):
        for i in range(j, len(p)):
            p[i] += p[i-j]
    out = []
    for n in ns:
        b = comb(m+n,m)//d
        factors = range(n+1, n+m+1)
        shifts = [(sum(t), (-1)**i) for i in range(m+1) for t in combinations(factors,i)]
        def count(k):
            return sum(sign*p[k-a] for a,sign in shifts if a <= k)
        lo,hi = 0,m*n
        while lo < hi:
            mid = (lo+hi)//2
            if count(mid)>b:
                hi = mid
            else:
                lo = mid+1
        assert count(lo-1) <= b < count(lo)
        out.append(lo)
    return out


def tiny():
    for m in range(5):
        jobs, ranks = [], []
        for n in range(6):
            values = sorted(sum(t)-m*(m-1)//2 for t in combinations(range(m+n),m))
            for b in range(len(values)+2):
                jobs.append((n,b))
                ranks.append(values[b] if b < len(values) else m*n+1)
        yield m,jobs,ranks
