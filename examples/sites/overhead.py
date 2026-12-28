"""IPC and proof reuse. Compare the same proved function on distinct requests."""
from tempfile import TemporaryDirectory
from time import perf_counter_ns as now
from statistics import median
import json
from isc import Suite
from examples.guarded.hot import crossing

with TemporaryDirectory() as tmp:
    with Suite(cache=tmp,strict=True) as cold:
        first=cold.build_seconds
    with Suite(cache=tmp,strict=True) as suite:
        assert suite.report['cache_hit']
        f=suite.wrap(crossing)
        cases=[(1000000,3,i,1818765) for i in range(1024)]
        expected=[(1818765-i+2)//3 for i in range(1024)]
        times={'single':[],'batch':[],'formula':[]}
        for j in range(12):
            for name in (list(times) if j%2 else list(reversed(times))):
                start=now()
                if name=='single':
                    result=[f.try_fast(*args) for args in cases]
                elif name=='batch':
                    result=f.try_many(cases)
                else:
                    result=[min(n,max(0,(k-b+a-1)//a)) for n,a,b,k in cases]
                elapsed=now()-start
                assert result==expected
                if j:
                    times[name].append(elapsed)
        print(json.dumps(dict(first_s=first,cached_s=suite.build_seconds,requests=len(cases),
                              raw_ns=times,medians_ns={k:median(v) for k,v in times.items()}),indent=2))
