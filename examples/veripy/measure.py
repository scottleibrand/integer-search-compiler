"""Python 3.12, single long-lived compiled Lean process. Input IPC timed separately."""
import itertools
import json
import platform
import random
import statistics
import subprocess
import sys
from bisect import bisect_right
from time import perf_counter_ns as now

from delayed import delayed


def bisect_count(xs, ys, limit):
    row = sorted(ys)
    return sum(bisect_right(row, limit - 7 - x) for x in xs)


def run(process, mode, xs, ys, k, expected):
    start = now()
    process.stdin.write(' '.join(map(str, [mode, k, len(xs), *xs, *ys]))+'\n')
    process.stdin.flush()
    value, ns = map(int, process.stdout.readline().split())
    elapsed = now()-start
    if value != expected:
        raise ValueError((mode, xs[:3], ys[:3], k, value, expected))
    return ns, elapsed


def measure(process):
    rng = random.Random(219510)
    vectors = [list(t) for n in range(3)
               for t in itertools.product((-1, 0, 1), repeat=n)]
    checked = 0
    for xs, ys, k in itertools.product(vectors, vectors, range(4,11)):
        answer = delayed(xs, ys, k)
        for mode in range(3):
            run(process, mode, xs, ys, k, answer)
        checked += 1
    data = dict(python=platform.python_version(), machine=platform.machine(),
                exhaustive_inputs=checked, cases={})
    names = ['lean_loop','guarded','sweep','python_loop','python_bisect']
    for label in ['constant','mixed']:
        xs = [3]*2048 if label == 'constant' else rng.choices(range(-3000,3001), k=2048)
        ys = rng.choices(range(-3000,3001), k=2048)
        k = 79
        expected = delayed(xs,ys,k)
        samples = {s:[] for s in names+[s+'_ipc' for s in names[:3]]}
        for i in range(8):
            for mode in rng.sample(range(5),5):
                if mode < 3:
                    inner, full = run(process,mode,xs,ys,k,expected)
                    if i:
                        samples[names[mode]+'_ipc'].append(full)
                else:
                    start = now()
                    got = (delayed if mode == 3 else bisect_count)(xs,ys,k)
                    inner = now()-start
                    if got != expected:
                        raise ValueError(mode)
                if i:
                    samples[names[mode]].append(inner)
        data['cases'][label] = dict(answer=expected, samples_ns=samples,
                                   median_ns={k:statistics.median(v) for k,v in samples.items()})
    return data


if __name__ == '__main__':
    with subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        result=measure(proc)
    if proc.returncode:
        raise SystemExit(proc.returncode)
    print(json.dumps(result,indent=2))
