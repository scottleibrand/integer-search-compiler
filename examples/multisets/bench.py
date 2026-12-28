"""Benchmark SymPy batch discovery on public class totals. See README."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns
import json
import platform
import sys
import zipfile

import flint
from flint import fmpz_poly as Poly
import sklearn
from sklearn.datasets import load_digits
import sympy
from sympy.functions.combinatorial.numbers import _AOP_product

import isc
from isc.multisets import counts, flint_row
from .source import inventory_counts


def fixtures(path):
    digits = Counter(map(int, load_digits().target))
    with zipfile.ZipFile(path) as z:
        raw = z.read('letter-recognition.data')
    assert sha256(raw).hexdigest() == '2b89f3602cf768d3c8355267d2f13f2417809e101fc2b5ceee10db19a60de6e2'
    letters = Counter(chr(line[0]) for line in raw.splitlines())
    assert len(letters) == 26 and sum(letters.values()) == 20000
    return [('digits', digits, 1, 800), ('digits30', digits, 30, 800),
            ('letters', letters, 1, 4000)]


def workload(c, steps, k):
    edits = [(i,j,s) for i in c for j in c if i != j for s in range(1,steps+1)]
    Random(751).shuffle(edits)
    q = [(dict(c) | {i:c[i]-s, j:c[j]+s}, k) for i,j,s in edits]
    return q, edits


def dp(caps, k):
    # Rolling window with a fresh list. Exact, no FLINT dependency.
    a = [1] + [0]*k
    for cap in caps:
        h = cap+1
        b = a.copy()
        for i in range(1,min(h,k+1)):
            b[i] += b[i-1]
        for i in range(h,k+1):
            b[i] += b[i-1] - a[i-h]
        a = b
    return a


def oracle(c, edits, k):
    # Handwritten sensitivity calculation with privileged access to the
    # unchanged margin and the edit log. It does no structure discovery.
    p = dp(c.values(), k)
    memo, out = {}, []
    for i,j,s in edits:
        a, b = c[i]+1, c[j]+1
        key = a,b,s
        if key not in memo:
            # Divide out both old numerator factors, apply the two new ones.
            u,v = a-s,b+s
            total = 0
            for z in range(k,-1,-a):
                for t in range(z,-1,-b):
                    total += p[t]
                    if t >= u:
                        total -= p[t-u]
                    if t >= v:
                        total -= p[t-v]
                    if t >= u+v:
                        total += p[t-u-v]
            memo[key] = total
        out.append(memo[key])
    return out


def independent(q, method):
    # Even the controls canonicalize and cache histogram shapes.
    memo, out = {}, []
    for inv, k in q:
        key = tuple(sorted(inv.values())), k
        if key not in memo:
            caps = key[0]
            if method == 'flint':
                row = Poly([1])
                for c, n in Counter(caps).items():
                    row = row.mul_low(Poly([1]*(c+1)).pow_trunc(n,k+1),k+1)
                value = int(row[k])
            elif method == 'inclusion':
                d = len(caps)
                terms = {0:1}
                for c in caps:
                    for x,p in list(terms.items()):
                        y = x+c+1
                        if y <= k:
                            terms[y] = terms.get(y,0)-p
                value = sum(w*comb(k-x+d-1,d-1) for x,w in terms.items() if w)
            else:
                value = dp(caps,k)[k]
            memo[key] = value
        out.append(memo[key])
    return out


def run(case, c, steps, k):
    q, edits = workload(c,steps,k)
    site = isc.Site(inventory_counts)
    expected = oracle(c,edits,k)
    assert site(q) == expected
    print(case, len(q), site.plan['distinct'], len(site.plan['plans']), site.plan['plans'][:1], flush=True)
    digest = sha256(json.dumps(expected).encode()).hexdigest()
    def sympy_fresh():
        _AOP_product.cache_clear()
        return inventory_counts(q)
    def model(backend):
        return counts([(tuple(caps.values()),t) for caps,t in q],propose=backend)
    methods = dict(sympy=sympy_fresh, flint=lambda:independent(q,'flint'),
                   dp=lambda:independent(q,'dp'), inclusion=lambda:independent(q,'inclusion'),
                   known_edits=lambda:oracle(c,edits,k), sdk=lambda:site(q),
                   shared_dp=lambda:model(None), shared_checked=lambda:model(flint_row))
    samples = {m:[] for m in methods}
    rng = Random(256)
    for i in range(7):
        for name in rng.sample(list(methods),len(methods)):
            if i >= 3 and name not in ('sdk','known_edits','shared_dp','shared_checked'):
                continue
            start = perf_counter_ns()
            ans = methods[name]()
            ns = perf_counter_ns()-start
            assert ans == expected, name
            samples[name].append(ns)
            if i == 0:
                print(case,name,round(ns/1e6,2),'ms',flush=True)
    assert not site.stats['fallback']
    medians = {m:round(median(v)/1e6,4) for m,v in samples.items()}
    print(case,medians,flush=True)
    return dict(plan=site.plan, answer_sha256=digest, median_ms=medians, samples_ns=samples)


def repeated():
    # A separate synthetic high-multiplicity control, including both the
    # delegated polynomial and its deterministic verification cost.
    q = [([1,2,3]*24+[j,j+2],72+j%5) for j in range(1,9)]
    expected = [dp(c,k)[k] for c,k in q]
    info = {}
    methods = dict(auto=lambda:counts(q,report=info), shared_dp=lambda:counts(q,propose=None),
                   shared_checked=lambda:counts(q,propose=flint_row),
                   flint=lambda:independent([(dict(enumerate(c)),k) for c,k in q],'flint'))
    rng = Random(418)
    samples = {m:[] for m in methods}
    for _ in range(15):
        for m in rng.sample(list(methods),len(methods)):
            start = perf_counter_ns()
            for _ in range(10):
                v = methods[m]()
            samples[m].append((perf_counter_ns()-start)/10)
            assert v == expected
    assert info['checked-flint'] == 1
    medians = {m:round(median(v)/1e6,4) for m,v in samples.items()}
    print('repeated',medians,flush=True)
    return dict(plan=info,median_ms=medians,samples_ns=samples)


if __name__ == '__main__':
    result = dict(python=platform.python_version(),machine=platform.machine(),
                  sympy=sympy.__version__,flint=flint.__version__,sklearn=sklearn.__version__,
                  gmpy2=getattr(sys.modules.get('gmpy2'),'__version__',None))
    path = Path(__file__).with_name('results.json')
    result['repeated'] = repeated()
    for args in fixtures(sys.argv[1]):
        result[args[0]] = run(*args)
        path.write_text(json.dumps(result,indent=2)+'\n')
