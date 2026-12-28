"""Replay seven archived two-sided 1% untied Mann-Whitney boundaries."""
import csv
from math import comb
from pathlib import Path
from statistics import median
from time import perf_counter_ns
import json

import isc
from isc.rules.rank_limit.source import first_excess


def main():
    boundaries = Path(__file__).resolve().parents[1]/'exact_ranks/results/boundaries.csv'
    with boundaries.open() as f:
        cases = [row for row in csv.DictReader(f) if row['n']=='17000']
    rank = isc.technique('rank')
    with isc.Suite(strict=True,only=['rank_limit']) as suite:
        query = suite.wrap(first_excess)
        report = dict(build=suite.build_seconds, proofs=suite.report, cases=[])
        for case in cases:
            m,n = int(case['m']),int(case['n'])
            total = comb(m+n,m)
            assert total == int(case['total_labelings'])
            cap = total//200
            stop = m*n//2+1
            expected = int(case['last_U'])+1

            def binary():
                lo,hi = 0,stop
                while lo < hi:
                    mid = (lo+hi)//2
                    if rank(m,n,mid,native=True) > cap:
                        hi = mid
                    else:
                        lo = mid+1
                return lo

            # Include preprocessing each time. No table shared across problems.
            def table():
                p = isc.technique('sums')([range(m+n)]*m,order='strict',native=True)
                lo,hi = 0,stop
                while lo < hi:
                    mid = (lo+hi)//2
                    if p.count_le(p.minimum+mid) > cap:
                        hi = mid
                    else:
                        lo = mid+1
                return lo

            methods = dict(lean=lambda:query.try_fast(m,n,stop,cap),
                           binary=binary,table=table)
            times={name:[] for name in methods}
            for j in range(6):
                for name in (list(methods) if j%2 else list(reversed(methods))):
                    t=perf_counter_ns()
                    answer = methods[name]()
                    dt=perf_counter_ns()-t
                    if answer != expected:
                        raise ValueError((case,name,answer))
                    if j:
                        times[name].append(dt)
            report['cases'].append(dict(m=m,n=n,first_excess=expected,raw_ns=times,
                median_ns={k:median(v) for k,v in times.items()}))
        if not cases:
            raise ValueError('empty selection')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
