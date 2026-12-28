"""Compare coverage compression with exact labeled unions on repeated shifts."""
from collections import Counter
from math import prod
from statistics import median
from time import perf_counter
from finite.coverage import union_counts
from finite.frontend import BudgetError


def options(k, p):
    q = p*p
    by_residue = [0]*q
    for i in range(k):
        by_residue[pow(2, i+1, q)] |= 1 << i
    return Counter(by_residue)


def labeled(rows, k, budget):
    # This control needs no witnesses and has no 64-bit input limitation.
    states = {0: 1}
    peak = 1
    for row in rows:
        new = {}
        for m, n in states.items():
            for b, w in row.items():
                key = m | b
                new[key] = new.get(key, 0) + n*w
                if len(new) > budget:
                    raise BudgetError
        states = new
        peak = max(peak, len(new))
    bins = [0]*(k+1)
    for mask, n in states.items():
        bins[mask.bit_count()] += n
    return tuple(bins), peak


def main():
    budget = 200_000
    for k in (64, 110, 111, 137, 160, 165):
        # Include exactly the repeated rows of this fixed prime list.
        ps = [p for p in (3,5,7,11,17,31,13) if any(
            m.bit_count() > 1 for m in options(k,p))]
        rows = [options(k,p) for p in ps]
        methods = {'labeled': lambda: labeled(rows,k,budget),
                   'compressed': lambda: union_counts(rows,(1<<k)-1,budget)}
        elapsed = {method: [] for method in methods}
        ref = None
        for r in range(3):
            for name in (list(methods) if r%2==0 else list(methods)[::-1]):
                if elapsed[name] is None:
                    continue
                start = perf_counter()
                try:
                    result = methods[name]()
                except BudgetError:
                    elapsed[name] = None
                    print(k, name, 'state budget exceeded', flush=True)
                    continue
                elapsed[name].append(1000*(perf_counter()-start))
                if name=='compressed':
                    counts, peak = result.counts, result.peak
                    for j, xs in enumerate(result.choices):
                        if xs is None:
                            assert counts[j]==0
                            continue
                        u = 0
                        for row, x in zip(rows,xs,strict=True):
                            assert row[x]>0
                            u |= x
                        assert u.bit_count()==j
                else:
                    counts, peak = result
                assert sum(counts)==prod(p*p for p in ps)
                if ref is None:
                    ref = counts
                assert ref==counts
                if r==2:
                    times = elapsed[name]
                    print(k,name,'peak',peak,'ms',*[round(t,3) for t in times],
                          'median',round(median(times),3),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    main()
