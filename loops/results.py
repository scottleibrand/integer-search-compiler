"""Render full-shard medians from the archived raw outputs without discarding outliers."""
from pathlib import Path
from statistics import median
from compare import summarize

def times(log):
    runs={}
    for line in Path(log).read_text().splitlines():
        if line.startswith('time '):
            _,r,m,ms=line.split()
            runs.setdefault(int(r),{})[int(m)]=float(ms)/1000
    return [runs[i] for i in sorted(runs)]
if __name__=='__main__':
    logs=['production48.txt','repeat48.txt']
    summarize(logs)
    rows=times(logs[0])+times(logs[1])
    assert len(rows)==3 and all(set(r)==set(range(6)) for r in rows)
    for i in range(3):
        a=median(row[i] for row in rows)
        b=median(row[i+3] for row in rows)
        print(f'{i}: medians {a:.4f} {b:.4f}, elapsed change {100*(b/a-1):+.2f}%')
        print('generated/manual ratios',*[round(r[i+3]/r[i],4) for r in rows])
