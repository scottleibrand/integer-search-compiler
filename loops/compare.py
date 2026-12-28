"""Summarize paired search wall times. Keep cutoff and partition fixed per report."""
from statistics import median
from pathlib import Path
import sys
names=['manual CPU','manual Metal across','manual Metal within','generated CPU',
       'generated Metal across','generated Metal within','direct-only generated CPU',
       'direct-only generated Metal across','direct-only generated Metal within']

def summarize(paths):
    ids=set()
    data=[[] for _ in names]
    seen=set()
    for path in paths:
        lines=Path(path).read_text().splitlines()
        if lines[-1]!='all counters, outputs and audited masks match':
            raise ValueError(f'incomplete benchmark {path}')
        config=next(x.split(' setup ms')[0] for x in lines if ' workers ' in x)
        counts=next(x for x in lines if x.startswith('counts '))
        ids.add((config,counts))
        for row in lines:
            if not row.startswith('time '):continue
            _,rep,m,ms=row.split()
            key=(path,rep,m)
            if key in seen:raise ValueError('duplicate row')
            seen.add(key)
            data[int(m)].append(float(ms))
    if len(ids)!=1:raise ValueError('incompatible coverage or parameters')
    print(next(iter(ids))[0])
    print('Median ms, range, runs, speed relative to matching manual backend')
    for j,items in enumerate(data):
        if not items:continue
        factor=median(data[j%3])/median(items) if data[j%3] else 0
        print(f'{names[j]:38} {median(items):10.3f} [{min(items):10.3f}, {max(items):10.3f}] {len(items):2}  {factor:.3f}x')
if __name__=='__main__':summarize(sys.argv[1:])
