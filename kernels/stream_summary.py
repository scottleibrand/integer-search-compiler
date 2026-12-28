"""Recompute strategy outcomes from each raw held-out timing record."""
from pathlib import Path
from statistics import median
import sys


def compare(path):
    print(path.name)
    count = hits = near = outputs = 0
    for line in path.read_text().splitlines():
        row = line.split()
        if not row:
            continue
        if row[0] == 'family':
            task = row[1]+'-'+row[2]
            samples = []
        if row[0] == 'test':
            assert int(row[1]) == len(samples)
            samples.append({k:float(v) for k,v in (entry.split('=') for entry in row[2:])})
        if row[0] == 'summary':
            assert len(samples) == int(row[1])
            outputs += len(samples)*int(row[2])
            selected = row[3].split('=')[1]
            times = {k:median(s[k] for s in samples) for k in samples[0] if k not in ('dirty','check')}
            if 'reuse' in times:
                assert all(s['dirty']==(1 if i and task.endswith('sparse') else int(row[2]))
                           for i,s in enumerate(samples))
            best = min(times,key=times.get)
            ratio = times[selected]/times[best]
            count += 1
            hits += best == selected
            near += ratio <= 1.05
            print(f'{task:<22} chosen={selected:<6} best={best:<6} ms={times[selected]:.4f} cost/best={ratio:.3f}')
    assert count
    print('outputs', outputs, 'fastest', hits, 'within_5_percent', near, 'comparisons', count)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    for name in sys.argv[1:] or ('stream1.txt', 'stream2.txt', 'stream3.txt'):
        compare(Path(name))
