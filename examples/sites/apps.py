"""Compare real call sites without importing unpinned ASV code."""
import bisect
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import random
from statistics import median
import sys
from time import perf_counter_ns as now

import scipy
import numpy as np
from scipy.stats import _wilcoxon as wil, wilcoxon

import isc
from isc.sites import signed_rank

ASV='23212850c16652cca6e509b3b08c157e9639009e'
DIGEST='d3915b983cafc51ec620695e8137858f207211cfc10af0cb27c5f66a11c5f5fc'
rng=random.Random(601)


def compare(methods, equal=lambda x,y:x==y, loops=1):
    expected=next(iter(methods.values()))()
    times={k:[] for k in methods}
    for round_id in range(10):
        for name in rng.sample(list(methods),len(methods)):
            f=methods[name]
            t=now()
            for _ in range(loops):
                output=f()
            elapsed=(now()-t)/loops
            if not equal(output,expected):
                raise ValueError(name)
            if round_id:
                times[name].append(elapsed)
    return {'ns':times,'medians':{k:median(v) for k,v in times.items()}}


def asv(path):
    if hashlib.sha256(Path(path).read_bytes()).hexdigest()!=DIGEST:
        raise ValueError('wrong ASV revision')
    spec=importlib.util.spec_from_file_location('stats_asv',path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    original=mod.mann_whitney_u_u
    t=now()
    wrapper=isc.Site(original)
    setup=now()-t
    report=dict(site=wrapper.receipt(ASV),setup_ns=setup,runs={})
    for rep in range(200):
        a,b=([rng.choice([0,1,-1,2.5,3.25]) for _ in range(rng.randint(24,120))] for _ in range(2))
        assert wrapper(a,b)==original(a,b)
    assert wrapper.try_fast([math.nan]*100,[1]*100) is None
    for n,levels in [(20,1000),(100,100000),(1000,100000),(1000,5),(3000,5)]:
        x,y=([rng.randrange(levels)/1000 for _ in range(n)] for _ in range(2))

        def reference():
            return mod.mann_whitney_u(x,y)

        def patched(replacement):
            mod.mann_whitney_u_u=replacement
            try:
                return reference()
            finally:
                mod.mann_whitney_u_u=original

        def sorted_control(x,y):
            ys=sorted(y)
            u=sum(bisect.bisect_left(ys,v) for v in x)
            return u,sum(bisect.bisect_right(ys,v) for v in x)-u

        def numpy_control(x,y):
            ys=np.sort(y)
            a=np.asarray(x)
            u=int(np.searchsorted(ys,a).sum())
            return u,int(np.searchsorted(ys,a,'right').sum())-u

        report['runs'][f'{n}/{levels}']=compare(dict(original=reference,sdk=lambda:patched(wrapper),
            bisect=lambda:patched(sorted_control),numpy=lambda:patched(numpy_control)))
    report['dispatch']=dict(wrapper.stats)
    return report


def scipy_site():
    original=wil._get_wilcoxon_distr
    t=now()
    wrapper=isc.Site(original)
    setup=now()-t
    report=dict(site=wrapper.receipt(scipy.__version__),setup_ns=setup,cache=wrapper.info,runs={})
    for n in [*range(101),128,197,256,500,999,1000]:
        expected=original(n)
        for out in (wrapper(n),signed_rank(n,half=False)):
            assert out.tobytes()==expected.tobytes()
    assert wrapper.try_fast(True) is None and wrapper.try_fast(1001) is None
    for n in (20,50,200,500):
        cached=original(n)
        x=np.arange(1,n+1,dtype=float)
        x[::3]*=-1
        def full():
            return wilcoxon(x,method='exact')
        def patched(replacement):
            wil._get_wilcoxon_distr=replacement
            try:
                return full()
            finally:
                wil._get_wilcoxon_distr=original
        def direct(k):
            return signed_rank(k,half=False)
        def lookup(k):
            assert k==n
            return cached.copy()
        kernel=compare(dict(original=lambda:original(n), sdk=lambda:wrapper(n),
                            full_native=lambda:direct(n),memo_copy=lambda:lookup(n)),
                       np.array_equal,loops=5 if n<=50 else 1)
        complete=compare(dict(original=full,sdk=lambda:patched(wrapper),
                              full_native=lambda:patched(direct),memo_copy=lambda:patched(lookup)))
        report['runs'][n]=dict(kernel=kernel,call=complete)
    report['dispatch']=dict(wrapper.stats)
    return report


if __name__=='__main__':
    print(json.dumps(dict(python=sys.version.split()[0],numpy=np.__version__,
                          asv=asv(sys.argv[1]),scipy=scipy_site()),indent=2))
