"""Check Vectorpack bin counts with exact integers. See BENCHMARKS.md for sources.

Default replay needs only Python and the placement checker. --solve asks OR-Tools
for fresh weight proposals and assignments. Neither solver status is a premise.
"""
import argparse
from fractions import Fraction
import hashlib
import io
from math import lcm
from pathlib import Path
import tarfile
from urllib.request import urlopen

from isc_placement import check

PIN = "6e701472da35e08609fa2e1f34aee1c4cdf2c85d"
ROOT = f"https://raw.githubusercontent.com/Vectorpack/Benchmark_instances/{PIN}/multi_dimensions"
HASHES = {
    "New": "a7dd285293930394d5144553410120321579d05aa066429d89335744c98b8641",
    "Panigrahy": "956cc61450b3daae86567c354634ed8492939e947436960355997c4af698ed5d",
}

# Each pair is our assignment (zero-based bin IDs) and integer item weights,
# both in VBP file order. None selects the elementary volume bound.
CERTIFICATES = {
    ("New", "class1_20_3_0"): (
        [9, 5, 8, 2, 1, 0, 10, 7, 0, 3, 4, 6, 4, 3, 8, 6, 7, 5, 10, 1],
        [2, 0, 1, 2, 1, 1, 1, 0, 1, 0, 0, 2, 2, 2, 0, 0, 2, 2, 1, 1]),
    ("Panigrahy", "class4_20_3_0"): (
        [2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 1, 2, 0, 2, 1, 0, 2], None),
    ("New", "class6_20_10_0"): (
        [5, 4, 4, 4, 2, 1, 2, 4, 1, 3, 2, 1, 5, 1, 5, 0, 0, 3, 5, 3],
        [18, 8, 8, 14, 8, 5, 10, 6, 8, 14, 18, 14, 10, 5, 6, 4, 33, 10, 4, 18]),
    ("New", "class6_20_10_1"): (
        [6, 5, 1, 0, 1, 0, 0, 3, 4, 6, 5, 3, 5, 5, 4, 2, 1, 2, 4, 6],
        [1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 3, 1, 0, 1, 1, 1, 3, 1, 1]),
    ("New", "class6_20_10_2"): (
        [8, 0, 2, 5, 7, 3, 6, 4, 5, 7, 1, 1, 4, 6, 8, 0, 7, 8, 8, 2],
        [1, 4, 2, 4, 0, 4, 4, 2, 0, 2, 2, 2, 2, 0, 2, 0, 1, 1, 0, 2]),
    ("New", "class6_20_10_3"): (
        [6, 6, 3, 0, 3, 5, 3, 6, 1, 3, 3, 0, 2, 1, 5, 4, 1, 2, 5, 4],
        [2, 1, 0, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 1, 2]),
    ("New", "class6_20_10_4"): (
        [7, 0, 3, 4, 6, 2, 1, 5, 4, 7, 5, 1, 6, 5, 0, 3, 2, 7, 2, 3],
        [1, 2, 1, 1, 5, 2, 4, 2, 4, 4, 1, 1, 0, 1, 1, 0, 1, 0, 2, 4]),
    ("New", "class6_20_10_5"): (
        [6, 4, 5, 2, 1, 3, 6, 5, 1, 6, 4, 5, 3, 4, 0, 2, 2, 0, 4, 2],
        [1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 1, 2, 1, 2, 0, 1, 1, 0, 1]),
    ("New", "class6_20_10_6"): (
        [6, 0, 5, 3, 6, 1, 2, 0, 5, 4, 2, 1, 4, 6, 5, 3, 4, 0, 4, 1],
        [1, 1, 2, 1, 2, 1, 3, 2, 1, 1, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1]),
    ("New", "class6_20_10_7"): (
        [7, 1, 0, 4, 0, 1, 4, 2, 7, 5, 2, 4, 6, 6, 5, 3, 5, 0, 6, 3],
        [1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 2, 2, 0, 1, 0]),
    ("New", "class6_20_10_8"): (
        [6, 6, 6, 4, 0, 0, 3, 5, 4, 3, 3, 1, 2, 0, 5, 1, 2, 4, 5, 5],
        [24, 20, 20, 33, 14, 12, 16, 12, 10, 43, 16, 40, 40, 36, 12, 31, 36, 33, 12, 26]),
    ("New", "class6_20_10_9"): (
        [8, 7, 2, 6, 6, 1, 2, 5, 1, 4, 5, 5, 8, 0, 2, 3, 3, 0, 4, 7],
        [2, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 0, 1, 2, 2, 1, 2, 1, 2, 1]),
}


def archive(family, directory):
    name = f"{family}_instances.tar.gz"
    if directory is None:
        with urlopen(f"{ROOT}/{name}", timeout=30) as stream:
            raw = stream.read(4_000_000)
    else:
        raw = (directory / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != HASHES[family]:
        raise ValueError(f"unexpected archive checksum for {name}")
    return tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz")


def instance(bundle, family, name, size=20):
    group = name.split("_")[0]
    with bundle.extractfile(f"{family}_instances_multidim/{group}/{name}.vbp") as stream:
        dim, cap, count, *rows = stream.read().splitlines()
    cap = tuple(map(int, cap.split()))
    items = [tuple(map(int, row.split())) for row in rows]
    if not (len(cap) == int(dim) and min(cap) > 0 and len(items) == int(count) == size
            and all(len(row) == len(cap)+1 and row[-1] == 1 and min(row) >= 0 for row in items)):
        raise ValueError("expected requested number of nonnegative unit-multiplicity vectors")
    return cap, [row[:-1] for row in items]


def patterns(items, room, chosen=(), start=0):
    """All feasible single-bin subsets, including the empty set, once each."""
    yield chosen
    for i in range(start, len(items)):
        left = tuple(c-x for c, x in zip(room, items[i]))
        if min(left) >= 0:
            yield from patterns(items, left, chosen+(i,), i+1)


def suggest_weights(items, cap):
    """Propose item prices with a floating-point LP. Recheck all subsets below."""
    from ortools.linear_solver import pywraplp
    lp = pywraplp.Solver.CreateSolver("GLOP")
    x = [lp.NumVar(0, 1, "") for _ in items]
    for subset in patterns(items, cap):
        if subset:
            lp.Add(sum(x[i] for i in subset) <= 1)
    lp.Maximize(sum(x))
    if lp.Solve() != lp.OPTIMAL:
        raise RuntimeError("no LP proposal")
    values = [Fraction(v.solution_value()).limit_denominator(10_000) for v in x]
    scale = lcm(*(v.denominator for v in values))
    return [int(v*scale) for v in values]


def lower(items, cap, weights):
    if weights is None:
        return max((sum(col)+c-1)//c for col, c in zip(zip(*items), cap)), "volume"
    if len(weights) != len(items) or any(type(w) is not int or w < 0 for w in weights):
        raise ValueError("invalid certificate weights")
    total = sum(weights)
    most = max(sum(weights[i] for i in group) for group in patterns(items, cap))
    if most <= 0:
        raise ValueError("empty weight bound")
    return (total+most-1)//most, f"{total}/{most}"


def snapshot(items, cap, k):
    labels = [f"r{j}" for j in range(len(cap))]
    return dict(hosts={str(h): dict(zip(labels, cap)) for h in range(k)},
                vms={str(i): dict(service="item", demand=dict(zip(labels, row)))
                     for i, row in enumerate(items)})


def verify(items, cap, bins, k):
    if len(bins) != len(items) or any(type(h) is not int or not 0 <= h < k for h in bins):
        raise ValueError("invalid assignment")
    for h in range(k):
        for j, c in enumerate(cap):
            if sum(row[j] for row, b in zip(items, bins) if b == h) > c:
                raise ValueError(f"bin {h} exceeds capacity {j}")
    plan = dict(assign={str(i): str(b) for i, b in enumerate(bins)}, retired=[])
    check(snapshot(items, cap, k), plan)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archives", type=Path, help="read both pinned .tar.gz files locally")
    p.add_argument("--solve", action="store_true", help="regenerate proposals using the solve extra")
    p.add_argument("--seconds", type=float, default=5, help="per placement search with --solve")
    args = p.parse_args()
    for family in HASHES:
        with archive(family, args.archives) as bundle:
            for (dataset, name), (bins, weights) in CERTIFICATES.items():
                if dataset != family:
                    continue
                cap, items = instance(bundle, family, name)
                if args.solve and weights is not None:
                    weights = suggest_weights(items, cap)
                k, bound = lower(items, cap, weights)
                if args.solve:
                    from isc_placement.solve import propose
                    answer = propose(snapshot(items, cap, k), seconds=args.seconds)
                    if answer["status"] != "feasible":
                        raise RuntimeError(f"{name}: no checked witness in {k} bins ({answer['status']})")
                    bins = [int(answer["plan"]["assign"][str(i)]) for i in range(len(items))]
                verify(items, cap, bins, k)
                print(f"{family} {name}  bound={bound}  minimum={k}")


if __name__ == "__main__":
    main()
