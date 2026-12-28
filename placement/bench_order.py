"""Synthetic independent exchanges. Run in placement or on stdin in another revision."""
from statistics import median
from time import perf_counter

from isc_placement import check_sequence, order
from isc_placement.solve import propose


def fleet(n, blocked):
    snapshot, plan = dict(hosts={}, vms={}), dict(assign={}, retired=[])
    for i in range(n):
        a, b = f"{i:04}a", f"{i:04}b"
        for src, dst in ((a, b), (b, a)):
            snapshot["hosts"][src] = dict(cpu=1 if blocked and i == n-1 else 2)
            snapshot["vms"][src] = dict(current=src, demand=dict(cpu=1), service="api", eligible=[dst])
            plan["assign"][src] = dst
    return snapshot, plan


def bench(n, blocked, search=False, repeats=5):
    s, p = fleet(n, blocked)
    times, results = [], set()
    for _ in range(repeats):
        start = perf_counter()
        try:
            if search:
                r = propose(s, seconds=5, executable=True)
                result = r.get("reason", r["status"])
            else:
                steps = order(s, p)
                result = "no direct order" if steps is None else f"{len(steps)} moves"
        except TimeoutError:
            result = "order budget exhausted"
        times.append(1000*(perf_counter()-start))
        results.add(result)
        if not search and result.endswith(" moves"):
            assert not blocked and check_sequence(s, steps)["sequence_moves"] == 2*n
    print(f"{n:>3} pairs  blocked={blocked!s:5}  search={search!s:5}  {median(times):8.2f} ms  {sorted(results)}")


if __name__ == "__main__":
    for n in (9, 15):
        bench(n, True)
    bench(600, False)
    try:
        import ortools.sat.python.cp_model
    except ImportError:
        print("Install the solve extra for the full search comparison")
    else:
        bench(15, True, search=True)
