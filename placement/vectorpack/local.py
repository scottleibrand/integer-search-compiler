"""Reproduce the move/swap search. Input is bench_large.py --export."""
import subprocess
import sys

rows = {}
for line in sys.stdin:
    fields = line.split()
    group, name, n = fields[:3]
    if group == "New" and int(n) <= 60:
        continue
    rows[group, name] = fields


def search(targets, steps, seed):
    data = []
    for key, k in targets.items():
        row = rows[key].copy()
        row[4] = str(k)
        data.append(" ".join(row))
    found = {}
    output = subprocess.check_output([sys.argv[1], str(steps), str(seed)],
                                     input="\n".join(data)+"\n", text=True)
    for line in output.splitlines():
        g, name, k, *bins = line.split()
        if int(k) != targets[g, name] or len(bins) != int(rows[g, name][2]):
            raise ValueError(line)
        found[g, name] = line
    return found


small = {key for key in rows if key[0] == "Panigrahy" and not key[1].startswith("class1_")}
best = {}
for extra, steps, seed in [(0, 600, 123), (0, 9000, 73), (1, 4000, 88),
                            (2, 2000, 50), (3, 2000, 78)]:
    asks = {key: int(rows[key][4])+extra for key in small-best.keys()
            if not extra or int(rows[key][4])+extra < int(rows[key][6])}
    best.update(search(asks, steps, seed))

# Binary search here is only a way to choose heuristic targets.
lo = {key: int(row[5]) for key, row in rows.items() if key not in small}
hi = {key: int(rows[key][6]) for key in lo}
for iteration in range(9):
    asks = {key: (lo[key]+hi[key])//2 if iteration else hi[key]-1
            for key in lo if lo[key] < hi[key]}
    if not asks:
        break
    plans = search(asks, 500, 73)
    for key, target in asks.items():
        if key in plans:
            hi[key] = target
        else:
            lo[key] = target+1
    best.update(plans)
for key in sorted(best):
    print(best[key])
