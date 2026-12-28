"""Independent proposal check versus direct Lean and native rank searches."""
import csv, json, random, resource, statistics
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns as now
from isc import Suite
from finite import count_box_le, compile_sum
from .port import exceed


def find(cap, stop, fn):
    lo,hi=0,stop
    while lo<hi:
        mid=(lo+hi)//2
        if fn(mid)>cap:
            hi=mid
        else:
            lo=mid+1
    return lo


def run():
    with TemporaryDirectory() as cache:
        with Suite(only=['rank_limit'], strict=True,cache=cache) as cold:
            setup=cold.build_seconds
        result={'cold_s':setup,'inputs':[]}
        with Suite(only=['rank_limit'], strict=True,cache=cache) as suite:
            result['cached_s']=suite.build_seconds
            f=suite.wrap(exceed)
            assert f.plugin=='rank_limit'
            rng=random.Random(77)
            with (Path(__file__).parents[1]/'exact_ranks/results/boundaries.csv').open() as src:
                rows=[row for row in csv.DictReader(src) if row['n']=='17000']
            assert len(rows)==7
            for row in rows:
                m,n=int(row['m']),int(row['n'])
                stop=m*n//2+1
                total=comb(m+n,m)
                cap=total//200
                expected=int(row['last_U'])+1

                def table():
                    return compile_sum([range(m+n)]*m,order='strict',native=True)

                def search(p,c):
                    return find(c,stop,lambda x:p.count_le(x+p.minimum))

                t=now()
                retained=table()
                init=now()-t
                records=[]
                for j in range(10):
                    c=cap if not j or j%2 else rng.randrange(0,cap*2)
                    ans=expected if c==cap else find(c,stop,lambda x:count_box_le(m,n,x))
                    methods={'lean':lambda:f.try_fast(m,n,stop,c),
                             'native_binary':lambda:find(c,stop,lambda x:count_box_le(m,n,x,native=True)),
                             'rebuild':lambda:search(table(),c),
                             'retained':lambda:search(retained,c),
                             'verify_only':lambda:f.check(ans,m,n,stop,c),
                             'proposal_checked':lambda:f.check(search(retained,c),m,n,stop,c),
                             'rebuild_checked':lambda:f.check(search(table(),c),m,n,stop,c)}
                    times={}
                    for name in rng.sample(list(methods),len(methods)):
                        t=now()
                        got=methods[name]()
                        times[name]=now()-t
                        if got!=ans:
                            raise AssertionError((m,n,c,name,got,ans,suite.error))
                    if j:
                        records.append([c,ans,times])
                for bad in (expected-1,expected+1,stop,-1):
                    assert f.check(bad,m,n,stop,cap) is None
                stats={k:[statistics.median(v),max(v)] for k in methods
                       for v in [[t[k] for _,_,t in records]]}
                result['inputs'].append(dict(m=m,n=n,first_excess=expected,setup_ns=init,
                    median_max_ns=stats,raw=records))
            result['site']=f.receipt(revision='examples/sites/port.py via file_sha256',
                assessment={'calls_per_shape':9,'controls':list(methods),'fallbacks':0})
    result['peak_process_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    result['peak_child_incl_build_kib']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return result


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
