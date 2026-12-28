"""Recover per-run medians from the raw rotating-order benchmark records."""
from pathlib import Path
from statistics import median
import sys


def summarize(path):
    print(path.name, '   milliseconds       hand      cpu    metal  hand/cpu hand/metal')
    seen = set()
    active = None
    for line in path.read_text().splitlines():
        row = line.split()
        if not row:
            continue
        if row[0] == 'build':
            assert active is None and row[1] not in seen
            active = row[1]
            modes = set(range(6 if active.startswith('charge') else 3))
            records = {}
        elif row[:3] == ['device', 'CPU', 'workers']:
            modes.remove(2)
        elif row[0] == 'time':
            key = int(row[1]), int(row[2])
            assert active and key not in records
            records[key] = float(row[3])
        elif row[0] == 'matched':
            assert active and row[2] == 'answers;'
            rounds = len(records) // len(modes)
            assert rounds >= 3 and rounds*len(modes) == len(records)
            times = {k:median(records[i, k] for i in range(rounds)) for k in modes}
            hand, cpu = times.get(5, times[0]), times[1]
            gpu = f'{times[2]:.4f}' if 2 in times else 'n/a'
            speed = f'{hand/times[2]:.2f}' if 2 in times else 'n/a'
            print(f'{active:<15} {rounds:2}   {hand:8.4f} {cpu:8.4f} {gpu:>8} {hand/cpu:8.2f} {speed:>8}')
            seen.add(active)
            active = None
    assert seen and active is None


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    for filename in sys.argv[1:] or ['all.txt', 'repeat.txt', 'noalias.txt', 'final.txt']:
        summarize(Path(filename))
