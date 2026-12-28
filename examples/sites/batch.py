"""Full SciPy Wilcoxon calls on heterogeneous rows with missing observations."""
from contextlib import contextmanager
import json
import random
from statistics import median
from time import perf_counter_ns as now
import numpy as np
from scipy.stats import wilcoxon, _wilcoxon as core
import isc
from isc.sites import signed_batch


@contextmanager
def scoped(replacement):
    old=core._get_wilcoxon_distr
    core._get_wilcoxon_distr=replacement
    try:
        yield
    finally:
        core._get_wilcoxon_distr=old


def shared_numpy(sizes):
    result={}
    a=np.ones(1)
    for k in range(1,max(sizes)+1):
        prev=a
        a=np.zeros(len(prev)+k)
        a[:len(prev)]=prev*0.5
        a[k:]+=prev*0.5
        if k in sizes:
            result[k]=a
    return result


def trial(sizes):
    rng=random.Random(482)
    rng.shuffle(sizes)
    data=np.full((len(sizes),max(sizes)),np.nan)
    for i,n in enumerate(sizes):
        data[i,:n]=np.arange(1,n+1)
        data[i,:n:3]*=-1
    def original():
        return wilcoxon(data,axis=1,method='exact',nan_policy='omit')

    def call(loader):
        with scoped(loader):
            return original()

    def batch(prepare):
        # Derive counts from the input every invocation. Fresh distributions.
        ns=set(map(int,np.sum(~np.isnan(data),axis=1)))
        rows=prepare(ns)
        return call(lambda n: rows[n].copy())

    wrapper=isc.Site(core._get_wilcoxon_distr)
    expected=original()
    memo=signed_batch(sizes)
    for n in sizes:
        assert np.array_equal(memo[n],core._get_wilcoxon_distr(n))
    times={}
    shared=isc.Site(core._get_wilcoxon_distr)
    def shared_call():
        counts=set(map(int,np.sum(~np.isnan(data),axis=1)))
        shared.prepare(counts)
        return call(shared)
    methods=dict(original=original,individual=lambda:call(wrapper),
                 numpy_shared=lambda:batch(shared_numpy),
                 native_shared=lambda:batch(lambda ns:signed_batch(ns,half=False)),
                 symmetric_shared=shared_call,
                 cached=lambda:call(lambda n:memo[n].copy()))
    for j in range(8):
        for key in rng.sample(list(methods),len(methods)):
            t=now()
            got=methods[key]()
            dt=now()-t
            if not np.array_equal(expected,got):
                raise AssertionError(key)
            if j:
                times.setdefault(key,[]).append(dt)
    return dict(sizes=sizes,ns=times,median_ns={k:median(v) for k,v in times.items()})


if __name__=='__main__':
    print(json.dumps([trial(list(range(n-15,n+1))) for n in (50,200,500)],indent=2))
