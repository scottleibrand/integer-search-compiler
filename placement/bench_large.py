"""Replay larger exact and bounded vector packing results from pinned inputs."""
import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

from bench_vectorpack import archive, instance, lower, snapshot, verify
from isc_placement.packing import weighted, paired, paired_proof

ROOT = ("https://raw.githubusercontent.com/Vectorpack/experiments_vector_paper/"
        "381d09e3340a0598c33ea671545a6b9f87d46837/results_data")
HASH = {
    "New": "da7003b21526dd3128177a12b40dbc785f952e89a197ef6961c1a53882fb4662",
    "Panigrahy": "db521b9dc9015c853e4cf36581db3b80519bf1b37f4d9dfacd62562973dde880",
}
HERE = Path(__file__).parent


def table(group, directory):
    if directory:
        data = (directory/f"{group}.csv").read_bytes()
    else:
        with urlopen(f"{ROOT}/{group}_summary_known.csv", timeout=30) as f:
            data = f.read(1_000_000)
    if hashlib.sha256(data).hexdigest() != HASH[group]:
        raise ValueError("unexpected summary")
    for row in data.decode().splitlines()[1:]:
        name, lb, opt, best, *_ = row.split()
        n = int(name.split("_")[1])
        if opt == "-1" and n > 20:
            yield name, n, int(lb), int(best)


def chunks(rows, cap, maximum, threshold):
    """Separate kernel declarations bound peak memory. Splitting is untrusted."""
    decls = []

    def visit(i, room, limit):
        attempts = 0

        def count(j, left):
            nonlocal attempts
            for idx in range(j, len(rows)):
                attempts += 1
                if attempts > threshold:
                    break
                rest = [a-b for a, b in zip(left, rows[idx][1])]
                if min(rest) >= 0:
                    count(idx+1, rest)

        count(i, room)
        proof = "by decide +kernel"
        if attempts > threshold:
            w, demand = rows[i]
            rest = [a-b for a, b in zip(room, demand)]
            skip = visit(i+1, room, limit)
            args = f"(i := {rows[i]}) (is := xs.drop {i+1})"
            if min(rest) < 0:
                proof = f"skipItem {args} (by decide +kernel) {skip}"
            else:
                take = visit(i+1, rest, limit-w)
                proof = (f"fork {args} (r := {rest}) (t := {limit-w}) "
                         f"(by decide +kernel) (by decide +kernel) {skip} {take}")
        name = f"branch{len(decls)}"
        decls.append(f"theorem {name} : maxPrice (xs.drop {i}) {room} ≤ {limit} := {proof}")
        return name

    root = visit(0, list(cap), maximum)
    return "\n".join(decls), f"boundedMinimum {root}"


def proof(label, items, cap, weights, bins, lb, k, rule=None, maximum=None):
    branches = ""
    rows = list(zip(weights or [0]*len(items), map(list, items)))
    # Put large items first to prune infeasible branches early in the kernel.
    if weights and len(items) > 40:
        order = sorted(range(len(items)), key=lambda i: -sum(items[i]))
        rows = [rows[i] for i in order]
        bins = [bins[i] for i in order]
    if weights:
        rule = rule or "minimum"
        if len(rows) > 40:
            branches, rule = chunks(rows, cap, maximum, 16000)
    else:
        j = next(j for j, c in enumerate(cap) if sum(x[j] for x in items) > (lb-1)*c)
        groups = [[row for row, h in zip(rows, bins) if h == i] for i in range(k)]
        return f"""
namespace {label}
def groups : List (List Item) := {groups}
def cap : List Nat := {list(cap)}
theorem feasible : Fits groups.flatten cap groups ∧ groups.length = {k} :=
  ⟨grouped (by decide +kernel), rfl⟩
theorem bound {{bs}} (ok : Fits groups.flatten cap bs) : {lb} ≤ bs.length :=
  volume_minimum {j} (by decide +kernel) ok
end {label}
"""

    return f"""
namespace {label}
def xs : List Item := {rows}
def cap : List Nat := {list(cap)}
def assignment : List Nat := {bins}
theorem feasible : ∃ bs, Fits xs cap bs ∧ bs.length = {k} :=
  witness (labels := assignment) (by decide +kernel)
{branches}
theorem bound {{bs}} (ok : Fits xs cap bs) : {lb} ≤ bs.length :=
  {rule} (by decide +kernel) ok
end {label}
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archives", type=Path)
    p.add_argument("--export", action="store_true", help="emit search inputs instead of replay")
    p.add_argument("--lean", type=Path, help="fresh directory for proof batches")
    args = p.parse_args()
    results = json.loads((HERE/"vectorpack/results.json").read_text())
    if args.lean:
        args.lean.mkdir()
    batch = []
    preamble = (HERE/"isc_placement/Packing.lean").read_text() + """
open Packing
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
"""
    for g in HASH:
        with archive(g, args.archives) as a:
            for name, n, old, best in table(g, args.archives):
                label = g+"_"+name
                if not args.export and label not in results:
                    continue
                cap, items = instance(a, g, name, n)
                lb, _ = lower(items, cap, None)
                if args.export:
                    print(g, name, n, len(cap), lb, old, best, *cap, *(t for x in items for t in x))
                    continue
                weights, bins = results.pop(label)
                k = max(bins)+1
                verify(items, cap, bins, k)
                rule = None
                if weights and isinstance(weights[0], list):
                    a1, a2 = weights
                    prices = [{str(i): w for i, w in enumerate(row)} for row in weights]
                    c = paired(snapshot(items, cap, k), *prices)
                    weights, rule = paired_proof(list(zip(a1, a2)), c)
                    lb = c["minimum_hosts_lower"]
                elif weights is not None:
                    if len(weights) != n:
                        raise ValueError(label)
                    prices = {str(i): w for i, w in enumerate(weights)}
                    c = weighted(snapshot(items, cap, k), prices, budget=10_000_000)
                    lb = c["minimum_hosts_lower"]
                if not old <= lb <= k <= best:
                    raise ValueError(label)
                print(label, old, best, lb, k, flush=True)
                batch.append(proof(label, items, cap, weights, bins, lb, k, rule,
                                   c["per_host"] if weights else None))
    if not args.export and results:
        raise ValueError("unexpected cases")
    if args.lean:
        for src in batch:
            name = src.splitlines()[1].split()[1]
            (args.lean/f"{name}.lean").write_text(preamble+src)


if __name__ == "__main__":
    main()
