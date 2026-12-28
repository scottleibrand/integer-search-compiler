"""Sage library demo. Run with Sage's Python from the compiler checkout root."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
from statistics import median
from time import perf_counter_ns
import ctypes as C
import subprocess
import inspect
import json
import os
import platform
import random
import tempfile

from sage.all import ZZ, Subsets, WeightedIntegerVectors
from sage.combinat.subset import SubMultiset_s, SubMultiset_sk
from sage.version import version

from finite import BudgetError, compile_sum, weighted_counts
from finite.word import library

R = ZZ['x']
x = R.gen()
rng = random.Random(619)
ROOT = Path(__file__).parent


def measure(methods, answer, repeat=7, loops=1):
    raw = {name: [] for name in methods}
    for j in range(repeat+1):
        for name in rng.sample(list(methods),len(methods)):
            f = methods[name]
            start = perf_counter_ns()
            for _ in range(loops):
                got = f()
            ns = perf_counter_ns()-start
            if got != answer:
                raise AssertionError((name,got,answer))
            if j:
                raw[name].append(ns/loops)
    return dict(median_us={k:median(ts)/1000 for k,ts in raw.items()}, samples_ns=raw, loops=loops)


def grouped(parent):
    # For well-formed inputs, group identical factors before multiplying.
    histogram = Counter(parent._d.values())
    return R.prod(R([1]*(int(v)+1))**j for v,j in histogram.items())[parent._k]


def bounded(parent):
    if not parent._d:
        return ZZ(parent._k==0)
    return ZZ(compile_sum([range(int(v)+1) for v in parent._d.values()]).count_eq(parent._k))


def sub_case(caps, size, enumerate_small):
    parent = Subsets(dict(enumerate(caps)),ZZ(size),submultiset=True)
    methods = dict(sage_coefficient=lambda:SubMultiset_s.generating_serie(parent)[parent._k],
                   grouped_sage=lambda:grouped(parent), sdk=lambda:bounded(parent))
    if enumerate_small:
        methods['enumerate'] = parent.cardinality
    expected = grouped(parent)
    assert expected.parent() is ZZ
    return dict(count=int(expected),**measure(methods,expected,loops=1 if enumerate_small else 20))


def dp(ws,n):
    data=[1]+[0]*n
    for w in ws:
        for i in range(w,n+1):
            data[i]+=data[i-w]
    return data


def digit_poly(ws,n):
    # Low-bit extraction with the same factored denominator in every round.
    mask=R.prod(1+x**w for w in ws)
    p=R.one()
    while n:
        p=R((p*mask).truncate(n+1).list()[n%2::2])
        n//=2
    return p[0]


def native_digits(ws,targets):
    d, size = len(ws), len(targets)
    weights=(C.c_int*d)(*ws)
    queries=(C.c_uint64*size)(*targets)
    out=(C.c_uint64*(2*size))()
    if control(weights,d,queries,size,out):
        raise ArithmeticError('outside control width')
    return [out[i]+(out[i+1]<<64) for i in range(0,len(out),2)]


def shared_flint(ws,targets):
    # Sage operations only. Apply the same high-bit identity using
    # polynomial multiplication, retaining the required coefficient slice.
    total = sum(ws)
    mask = R.prod(1+x**w for w in ws)
    result = {}
    for end in reversed(targets):
        if end in result:
            continue
        p = x**(total-1)
        for b in bin(end)[2:]:
            inflated = [0]*(2*total)
            coefficients = p.list()
            inflated[:2*len(coefficients):2] = coefficients
            p = ((R(inflated)*mask) >> (total-1+int(b))).truncate(total)
        for n in targets:
            if end-total<n<=end:
                result[n] = p[total-1+n-end]
    return [result[i] for i in targets]


def actual(parents,report=None):
    # This demonstration accepts only the reviewed, finite parent family.
    first=parents[0]
    if not all(type(p) is type(first) and p._weights==first._weights for p in parents):
        raise ValueError("expected one weight sequence")
    return list(map(ZZ,weighted_counts(first._weights,(p._n for p in parents),
                                       native=True,report=report)))


def weighted_case(weights,n):
    ws=tuple(map(int,weights))
    targets=list(range(n-63,n+1))
    parents=[WeightedIntegerVectors(ZZ(k),tuple(map(ZZ,ws))) for k in targets]
    p=parents[-1]
    report={}
    data=dp(ws,n)
    expected=data[-64:]
    assert actual(parents,report)==expected
    assert all(v.parent() is ZZ for v in actual(parents))
    assert digit_poly(ws,n)==expected[-1]
    def polynomial():
        row=R.prod(1-x**w for w in ws).inverse_series_trunc(n+1)
        return [row[i] for i in targets]
    def previous():
        return compile_sum([range(0,n+1,w) for w in ws]).count_eq(n)
    try:
        assert previous()==expected[-1]
        old='fits'
    except BudgetError:
        old='budget refusal'
    one = dict(sdk_core=lambda:weighted_counts(ws,[n],native=True)[0],
               cpp_digit=lambda:native_digits(ws,[n])[0],
               sdk_native=lambda:actual([p])[0],
               sdk_python=lambda:weighted_counts(ws,[n])[0],
               sage_digit=lambda:digit_poly(ws,n))
    if old=='fits':
        one['previous']=previous
    return dict(weights=ws,n=n,previous=old,plan=report,value=expected[-1],
        single=measure(one,expected[-1],loops=10),
        batch=measure(dict(sdk_core=lambda:weighted_counts(ws,targets,native=True),
                           cpp_digits=lambda:native_digits(ws,targets),
                           shared_flint=lambda:shared_flint(ws,targets),
                           sdk_native=lambda:actual(parents),
                           sage_digits=lambda:[digit_poly(ws,i) for i in targets],
                           retained_dp=lambda:[ZZ(data[i]) for i in targets]),expected),
        dense=measure(dict(sage_flint=polynomial,
                           python_dp=lambda:dp(ws,n)[-64:]),expected,repeat=3))


def main():
    files={}
    for c in (SubMultiset_sk,WeightedIntegerVectors):
        path=Path(inspect.getfile(c))
        files[path.name]=sha256(path.read_bytes()).hexdigest()
    report=dict(sage=version,python=platform.python_version(),machine=platform.machine(),
                polynomial=type(x).__module__,files=files)
    with tempfile.TemporaryDirectory() as temp:
        global control
        binary=Path(temp)/'control.so'
        subprocess.run(['c++','-O3','-std=c++20','-shared','-fPIC',str(ROOT/'control.cpp'),
                        '-o',str(binary)],check=True)
        control=C.CDLL(str(binary)).digits
        control.argtypes=[C.c_void_p,C.c_int,C.c_void_p,C.c_int,C.c_void_p]
        control.restype=C.c_int
        os.environ['ISC_CACHE_DIR']=temp
        t=perf_counter_ns()
        library()
        report['build_ns']=perf_counter_ns()-t
    sub=weighted=0
    for size in range(4):
        for caps in product((1,2,3),repeat=size):
            for k in range(-1,sum(caps)+2):
                value=Subsets(dict(enumerate(caps)),ZZ(k),submultiset=True)
                assert value.cardinality()==bounded(value)==grouped(value)==len(list(value))
                sub+=1
            for n in range(9):
                value=WeightedIntegerVectors(ZZ(n),tuple(map(ZZ,caps)))
                assert actual([value])[0]==value.cardinality()==len(list(value))
                weighted+=1
    report.update(small_multisets=sub,small_weighted=weighted)
    report['subsets']=[sub_case([2]*8,8,True),sub_case([2]*30,30,False),
                       sub_case([1+i%6 for i in range(100)],173,False)]
    assert report['subsets'][1]['count']==sum(comb(30,i)*comb(30-i,i) for i in range(16))
    p=WeightedIntegerVectors(ZZ(100),[1,2,3,4,5])
    report['small']=measure(dict(enumerate=p.cardinality,sdk=lambda:actual([p])[0],
                                 python_dp=lambda:dp((1,2,3,4,5),100)[-1]),46262,repeat=3)
    report['large']=[weighted_case(ws,1_000_000) for ws in
                     [(1,2,3,4,5),(7,11,13,17,19),(37,41,43,47,53)]]
    (ROOT/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print('small cases',sub,weighted,'build ms',report['build_ns']/1e6)
    for result in [*report['subsets'],report['small']]:
        print(result.get('count'),result['median_us'])
    for result in report['large']:
        print(result['weights'],result['plan'],result['single']['median_us'],
              result['batch']['median_us'],result['dense']['median_us'])


if __name__=='__main__':
    main()
