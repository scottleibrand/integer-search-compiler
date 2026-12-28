"""Compare complete batches from known Mann–Whitney scores, without sorting samples."""
from itertools import accumulate
from math import comb
from pathlib import Path
from statistics import median
from time import perf_counter_ns as clock
from tempfile import TemporaryDirectory
import csv
import json
import platform
import random

from examples.guarded.hot import feasible, ranks
from examples.sites.port import exceed
from finite import compile_sum, count_box_le, rank_batch
from finite.word import library
from isc import Suite

HERE = Path(__file__).resolve().parent
# The original coefficient-extraction script imports a sibling module.
import sys
sys.path.insert(0, str(HERE.parent/'exact_ranks'))
from boundaries import verify


def measure(methods, expected, rounds=7):
    rng = random.Random(209)
    times = {name: [] for name in methods}
    for j in range(rounds+1):
        for name in rng.sample(list(methods), len(methods)):
            start = clock()
            values = methods[name]()
            ns = clock()-start
            if values != expected:
                raise AssertionError((name, values[:4], expected[:4]))
            if j:
                times[name].append(ns)
    return dict(median_ms={k:median(t)/1e6 for k,t in times.items()}, raw_ns=times)


def first(stop, allowed, value):
    lo, hi = 0, stop
    while lo < hi:
        mid = (lo+hi)//2
        if value(mid)>allowed:
            hi = mid
        else:
            lo = mid+1
    return lo


def existing(queries, native):
    result = []
    for m,n,stop,budget in queries:
        plan = compile_sum([range(m+n)]*m, order='strict', native=native)
        result.append(first(stop,budget,lambda k: plan.count_le(k+plan.minimum)))
    return result


def unrestricted(queries):
    length = max(q[2] + (len(q)==3) for q in queries)
    data = [1]*length
    for w in range(1,9):
        for r in range(w):
            data[r::w] = accumulate(data[r::w])
    return data


def common(queries, data=None):
    """Specialized Python control with the same shared-row identity."""
    if data is None:
        data = unrestricted(queries)
    result = []
    for q in queries:
        m,n,limit = q[:3]
        assert m==8 and limit-(len(q)==4) <= 2*n+2
        def value(i):
            return data[i]-sum(data[max(0,i-n-m):i-n]) if i>n else data[i]
        result.append(value(limit) if len(q)==3 else first(limit,q[3],value))
    return result


def check_grid(rows, hit):
    # Verify every answer on both sides via the existing periodic evaluator.
    # An independent coefficient-halving oracle also checks a spread of sizes.
    records = []
    for i, ((m,n,stop,budget), k) in enumerate(zip(rows,hit,strict=True)):
        assert 0<k<stop
        a,b = count_box_le(m,n,k-1),count_box_le(m,n,k)
        assert a <= budget < b
        assert budget==comb(m+n,m)//200
        if i%64==0 or i==len(rows)-1:
            assert verify(m,n,k-1)==a and verify(m,n,k)==b
        records.append([n,k-1,a,b])
    assert records[0][1:]==[33094,866681278810258498930047347,866885001296553770862500684]
    return records


def run(suite):
    tail, boundary, pairs = map(suite.wrap,(ranks,exceed,feasible))
    grid = [(8,n,2*n+3,comb(n+8,8)//200) for n in range(17000,18024)]
    counts = [(8,n,n*33095//17000) for m,n,_,_ in grid]
    answers = rank_batch(grid,native=True)
    records = check_grid(grid,answers)
    r = {}
    checked = {}
    assert boundary.try_many(grid,report=checked)==answers
    assert rank_batch(grid,native=True,report=r)==answers
    assert r['users']==len(grid) and checked['rank_table']['builds']==1
    result = dict(grid_plan=r,guarded_plan=checked,tests={})
    tests = result['tests']
    for size in (4,16,128,1024):
        batch=counts[:size]
        expected = rank_batch(batch)
        ready = unrestricted(batch)
        methods = dict(periodic=lambda: [count_box_le(*q) for q in batch],
                       retained_python=lambda: common(batch,ready),
                       individual_cpp=lambda: [count_box_le(*q,native=True) for q in batch],
                       common_python=lambda: common(batch),
                       auto_cpp=lambda: rank_batch(batch,native=True))
        if size==1024:
            methods['auto_lean']=lambda:tail.try_many(batch)
        tests[f'counts_{size}']=measure(methods,expected)
    ready = unrestricted(grid)
    tests['limits_1024']=measure(dict(
        retained_python=lambda:common(grid,ready),
        periodic=lambda:existing(grid,False),
        individual_cpp=lambda:existing(grid,True),
        common_python=lambda:common(grid),
        auto_cpp=lambda:rank_batch(grid,native=True),
        auto_lean=lambda:boundary.try_many(grid)),answers,rounds=5)
    # Same packet, guards, worker and bisection on both sides.
    mixed = [(tail,counts[i]) if i%2 else (boundary,grid[i]) for i in range(16)]
    expected = [count_box_le(*q) if f is tail else answers[i] for i,(f,q) in enumerate(mixed)]
    summary = {}
    assert suite.try_many(mixed,report=summary)==expected
    result['mixed_plan'] = summary.copy()
    tests['mixed_16']=measure(dict(
        independent=lambda:suite.try_many(mixed,share=False),
        shared=lambda:suite.try_many(mixed)),expected)
    # Deliberate misses just beyond the first double shift.
    unrelated = [(8,n,2*n+3) for n in range(3000,3016)]
    expected = rank_batch(unrelated)
    assert tail.try_many(unrelated,report=summary)==expected and not summary
    tests['unrelated_16']=measure(dict(
        independent=lambda:tail.try_many(unrelated,share=False),
        shared=lambda:tail.try_many(unrelated)),expected)
    rng=random.Random(7345)
    a,b = (rng.sample(range(30_000),5000) for _ in range(2))
    batch = [(a,b,25_000+i*100) for i in range(12)]
    from bisect import bisect_right
    def hand():
        ordered=sorted(b)
        return [sum(bisect_right(ordered,k-x) for x in a) for _,_,k in batch]
    tests['pairs_12']=measure(dict(
        independent=lambda:pairs.try_many(batch,share=False),
        shared=lambda:pairs.try_many(batch),
        bisect_python=hand), hand())
    return records,result


if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as cache:
        import os
        import subprocess
        os.environ['ISC_CACHE_DIR']=cache
        t=clock()
        library()
        cpp_ns=clock()-t
        with Suite(strict=True,cache=cache) as suite:
            records, result = run(suite)
            result.update(worker_sha256=suite.report['sha256'],lean=suite.report['lean'],
                          python=platform.python_version(),host=platform.machine(), system=platform.system(),
                          compiler=subprocess.check_output(['c++','--version'],text=True).splitlines()[0],
                          cpp_cold_ns=cpp_ns,worker_cold_s=suite.build_seconds)
    with (HERE/'cutoffs.csv').open('w',newline='') as dest:
        writer=csv.writer(dest,lineterminator='\n')
        writer.writerow(['n','last_U','tail_count','next_tail_count'])
        writer.writerows(records)
    (HERE/'timings.json').write_text(json.dumps(result,indent=2)+'\n')
    for key,data in result['tests'].items():
        print(key, {k:round(v,3) for k,v in data['median_ms'].items()})
