"""Interleave the archived pre-clipping implementation with current native=True."""
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

from finite.sums import count_box_le
from finite.word import library

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'examples/exact_ranks'))
from boundaries import verify

# Run only in a trusted checkout. The older module resolves its relative
# imports against the same finite package and uses the same native library.
REV = 'acf222ddf264008c7addf2fbc1c5c891efeea190'
source = subprocess.check_output(['git','show',REV+':finite/sums.py'],cwd=ROOT)
prior = {'__name__':'finite.previous_sums','__package__':'finite'}
exec(compile(source,'previous_sums.py','exec'),prior)
old = prior['count_box_le']
library()
results=[]
for m,n,k in [(8,2500,5118),(8,17000,3000),(8,10**9,3000),(8,10**9,12000)]:
    expected=verify(m,n,k)
    times={'previous':[], 'clipped':[]}
    order=[('previous',old),('clipped',count_box_le)]
    for j in range(32):
        for name,f in order:
            t=perf_counter_ns()
            actual=f(m,n,k,native=True)
            dt=perf_counter_ns()-t
            if actual!=expected:
                raise ValueError((m,n,k,name,actual,expected))
            if j:
                times[name].append(dt)
        order.reverse()
    med={name:median(values) for name,values in times.items()}
    results.append(dict(args=[m,n,k],count=expected,median_ns=med,
                        ratio=med['previous']/med['clipped'],samples_ns=times))
print(json.dumps(results,indent=2))
