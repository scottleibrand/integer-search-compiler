"""Short-budget explanation on a synthetic fleet. Run from the placement directory."""
from copy import deepcopy
from decimal import Decimal
from time import monotonic

from ortools.sat.python import cp_model  # Exclude import latency from both versions.

from isc_placement import check
from isc_placement.solve import explain


def run(seconds=0.2, repeats=3):
    snapshot = dict(
        hosts={str(i): dict(cpu=20, ram=50) for i in range(60)},
        vms={str(i): dict(current=str(i % 60), service="s", demand=dict(cpu=2, ram=4)) for i in range(600)}
            | {f"new-{i}": dict(service="s", demand=dict(cpu=1, ram=1)) for i in range(24)},
        existing_violations="no_worse", departure_credit=dict(cpu="0.5"), objective=dict(peak_resources=["cpu"]))
    print("seconds status limits moves fewest")
    for _ in range(repeats):
        start = monotonic()
        r = explain(snapshot, seconds)
        elapsed = monotonic() - start
        if "plan" not in r:
            print(f"{elapsed:.3f}", r["status"], "-", "-", "-")
            continue
        revised = deepcopy(snapshot)
        for change in r["raise_limits"]:
            assert change["limit"] == "capacity"
            row = revised["hosts"][change["host"]]
            key = change["resource"]
            row[key] = str(Decimal(row[key]) + Decimal(change["increase"]))
        assert r["receipt"] == check(revised, r["plan"])
        print(f"{elapsed:.3f}", r["status"], len(r["raise_limits"]), r["receipt"]["moves"], r["fewest"])


if __name__ == "__main__":
    run()
