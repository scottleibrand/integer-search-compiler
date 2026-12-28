"""Replay every 20-item missing OPT row in two pinned Vectorpack tables."""
import argparse
import hashlib
from pathlib import Path
from urllib.request import urlopen

from bench_vectorpack import CERTIFICATES, ROOT, archive, instance, lower, snapshot, verify
from isc_placement.certify import certify

TABLES = {
    "New": "9cd7b03f984f22abc3e4c3d243346eb0039d3be995bf827160952b56183fccdf",
    "Panigrahy": "a825773e9b989c62ff734dd25ec7bc4e7aadd410e855172a2553e36dad5222d0",
}


def missing(family, directory):
    name = f"OPT_solutions_{family}.csv"
    if directory is None:
        with urlopen(f"{ROOT}/{name}", timeout=30) as stream:
            data = stream.read(1_000_000)
    else:
        data = (directory / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != TABLES[family]:
        raise ValueError(f"unexpected checksum for {name}")
    for row in data.decode().splitlines()[1:]:
        name, lb, opt = row.split()
        if opt == "-1" and name.split("_")[1] == "20":
            yield name, int(lb)


def pack(items, cap, k):
    order = sorted(range(len(items)), key=lambda i: (max(items[i]), sum(items[i])), reverse=True)
    room, bins = [cap]*k, [None]*len(items)

    def visit(idx):
        if idx == len(order):
            return True
        i = order[idx]
        seen = set()
        for h, free in enumerate(room):
            if free in seen:
                continue
            seen.add(free)
            rest = tuple(c-d for c, d in zip(free, items[i]))
            if min(rest) >= 0:
                room[h], bins[i] = rest, h
                if visit(idx+1):
                    return True
                room[h] = free
        return False

    if not visit(0):
        raise ValueError("no witness at volume bound")
    return bins


def proof(name, items, cap, weights, bins, k):
    rows = list(zip(weights or [0]*len(items), map(list, items)))
    parts = [f"namespace {name}", f"def xs : List Item := {rows}",
             f"def cap : List Nat := {list(cap)}"]
    groups = [[r for r, b in zip(rows, bins) if b == h] for h in range(k)]
    parts += [f"def plan : List (List Item) := {groups}",
              f"theorem feasible : Fits xs cap plan ∧ plan.length = {k} := by",
              "  refine ⟨⟨by decide +kernel, ?_⟩, rfl⟩", "  unfold plan"]
    for h in range(k):
        mask = ", ".join("true" if b == h else "false" for b in bins)
        parts.append(f"  refine consOK (selected (bs := [{mask}]) (by decide +kernel)) ?_")
    parts += ["  simp", f"theorem bound {{bs}} (ok : Fits xs cap bs) : {k} ≤ bs.length :="]
    if weights is None:
        j = next(j for j, c in enumerate(cap) if sum(x[j] for x in items) > (k-1)*c)
        parts.append(f"  volume_minimum {j} (by decide +kernel) ok")
    else:
        parts.append("  minimum (by decide +kernel) ok")
    return "\n".join(parts + [f"end {name}"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path)
    parser.add_argument("--lean", type=Path, help="write full proof to a fresh file")
    args = parser.parse_args()
    sources = [(Path(__file__).parent/"isc_placement"/"Packing.lean").read_text(), "open Packing",
               "set_option maxHeartbeats 10000000"]
    for family in TABLES:
        count = improved = 0
        with archive(family, args.archives) as bundle:
            for name, lb in missing(family, args.archives):
                cap, items = instance(bundle, family, name)
                if family == "New":
                    bins, weights = CERTIFICATES[family, name]
                    k, _ = lower(items, cap, weights)
                else:
                    weights = None
                    k, _ = lower(items, cap, None)
                    bins = pack(items, cap, k)
                    if certify(snapshot(items, cap, k-1))["status"] != "infeasible":
                        raise ValueError("missing independent capacity contradiction")
                verify(items, cap, bins, k)
                sources.append(proof(family+"_"+name, items, cap, weights, bins, k))
                print(f"{family} {name} listed={lb} minimum={k} bins={bins}")
                improved += k > lb
                count += 1
        print(f"{family}: {count} checked, {improved} stronger bounds")
    if args.lean:
        with args.lean.open("x", encoding="utf-8") as f:
            f.write("\n".join(sources)+"\n")


if __name__ == "__main__":
    main()
