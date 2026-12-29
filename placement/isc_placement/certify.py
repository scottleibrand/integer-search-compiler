"""Necessary conditions on all final placements, independent of the solver."""
from fractions import Fraction
from math import lcm
from . import Model, check, digest, require


def _departure(m, domains, pinned, weights):
    """Charge forced departures once, then the cheapest possible retirements."""
    forced = []
    residents = {h: 0 for h in m.hosts if h not in pinned}
    for v, hosts in domains.items():
        src = m.current[v]
        if src is None:
            continue
        if src not in hosts:
            forced.append(v)
        elif src in residents:
            residents[src] += weights[v]
    base = sum(weights[v] for v in forced)
    t = sorted(residents.values())[m.retire-1] if m.retire else 0
    discount = sum(max(0, t-w) for w in residents.values())
    return dict(forced=forced, base=base, residents=residents, retire=m.retire,
                threshold=t, discount=discount, lower=base + m.retire*t - discount)


def certify(snapshot, plan=None):
    """Recompute a witness or partial bounds. Never consult the solver."""
    m = Model(snapshot)
    receipt = None if plan is None else check(snapshot, plan)
    out = dict(schema=1, snapshot_sha256=digest(snapshot), status="unknown")

    def impossible(kind, **why):
        require(receipt is None, "certificate contradicts a checked plan")
        return dict(out, status="infeasible", contradiction=dict(kind=kind, **why))

    # What a VM's current host keeps whether or not it leaves.
    kept = {v: {r: x*m.keep[r] for r, x in m.before[v].items()} for v in m.vms}
    # Whole units per resource, so that every VM can be tried on every host quickly.
    unit = {r: lcm(*(row[r].denominator for rows in (m.start, m.demand, m.limit, kept) for row in rows.values()))
            for r in m.resources}

    def whole(rows):
        return {k: {r: int(x*unit[r]) for r, x in row.items()} for k, row in rows.items()}

    demand, limit, kept = whole(m.demand), whole(m.limit), whole(kept)
    loads = {h: dict.fromkeys(m.resources, 0) for h in m.hosts}
    for v, h in m.current.items():
        for r, x in kept[v].items() if h in loads else ():
            loads[h][r] += x
    counts, fixed, pinned = {}, {}, set()
    adjacent = {v: [] for v in m.vms}
    for a, b in m.apart:
        adjacent[a].append((a, b, b))
        adjacent[b].append((a, b, a))

    def added(v, h, r):
        return demand[v][r]-(kept[v][r] if m.current[v] == h else 0)

    def fits(v, h):
        service = m.service[v]
        if service in m.caps and counts.get((h, service), 0) >= m.slots(h, service):
            return False
        if any(fixed.get(u) == h and m.conflict(a, b, h) for a, b, u in adjacent[v]):
            return False
        load, most, need = loads[h], limit[h], demand[v]
        stays = m.current[v] == h
        for r in m.resources:
            if load[r] + need[r] - (kept[v][r] if stays else 0) > most[r]:
                return False
        return True

    # Dropping all optional and potentially removed jobs weakens the bounds.
    domains = {v: m.allowed[v] for v in m.vms if v not in m.optional and v not in m.removable}
    remaining = len(m.hosts)-m.retire
    out["forced_destinations"] = fixed
    # Stopping propagation early retains a superset of legal destinations.
    for _ in range(4):
        before = len(fixed)
        for v, hosts in domains.items():
            if v in fixed:
                continue
            choices = [h for h in hosts if (len(pinned) < remaining or h in pinned) and fits(v, h)]
            domains[v] = choices
            if not choices:
                return impossible("no_destination", vm=v, eligible=m.allowed[v])
            if len(choices) == 1:
                h = fixed[v] = choices[0]
                pinned.add(h)
                key = h, m.service[v]
                counts[key] = counts.get(key, 0)+1
                for r in m.resources:
                    loads[h][r] += added(v, h, r)
        if before == len(fixed):
            break
    for row in m.forbidden:
        if all(fixed.get(v) == h for v, h in row.items()):
            return impossible("forbidden_assignment", assignment=row)
    must_close = {h for h in m.hosts if any(loads[h][r] > limit[h][r] for r in m.sticky)}
    if len(must_close) > m.retire:
        return impossible("retained_load", hosts=sorted(must_close), retire=m.retire)
    moves = out["moves"] = _departure(m, domains, pinned, dict.fromkeys(domains, 1))
    cost = out["cost"] = _departure(m, domains, pinned, m.cost)
    if m.max_moves is not None and moves["lower"] > m.max_moves:
        return impossible("move_limit", limit=m.max_moves, required=moves["lower"])

    for s, n in m.move_caps.items():
        some = _departure(m, domains, pinned, {v: int(m.service[v] == s) for v in domains})
        if some["lower"] > n:
            return impossible("move_limit", service=s, limit=n, required=some["lower"])

    if receipt is None:
        # Retain the existing restricted-pool inequalities. No OR-Tools import.
        from .solve import shortage
        evidence = shortage(snapshot)
        if evidence:
            return impossible("shortage", witness=evidence)

    peak = Fraction(0)
    for r in m.resources:
        need = sum((m.demand[v][r] for v in domains), Fraction(0))
        capacity = sum(sorted((m.limit[h][r] for h in m.hosts), reverse=True)[:remaining])
        if need > capacity:
            return impossible("capacity", resource=r, need=str(need), available=str(capacity))
        if not m.changed_only and r in m.peak_resources:
            total = sum(sorted((m.capacity[h][r] for h in m.hosts), reverse=True)[:remaining])
            if total:
                peak = max(peak, need/total)
            for h in pinned:
                if m.capacity[h][r]:
                    peak = max(peak, Fraction(loads[h][r], unit[r])/m.capacity[h][r])
    out["peak_lower"] = str(peak)
    if receipt is not None:
        actual = receipt.get("cost", receipt["moves"])
        require(moves["lower"] <= receipt["moves"] and cost["lower"] <= actual and
                peak <= Fraction(receipt["peak"]), "bound contradicts checked plan")
        out.update(status="feasible", receipt=receipt,
                   minimum_cost=actual == cost["lower"], minimum_moves=receipt["moves"] == moves["lower"],
                   optimal=not receipt.get("unplaced") and actual == cost["lower"] and
                   Fraction(receipt["peak"]) == peak)
    return out


def verify(snapshot, certificate, plan=None):
    """Recompute all evidence from the original inputs, including hashes."""
    require(digest(certificate) == digest(certify(snapshot, plan)), "certificate mismatch")
    return True


def bound_replay(snapshot, plan=None):
    """Replay the retirement inequalities. Python supplies the normalized weights."""
    from pathlib import Path
    c = certify(snapshot, plan)
    require("moves" in c, "no retirement calculation in this certificate")
    parts = [Path(__file__).with_name("Bounds.lean").read_text(encoding="utf-8"),
             "open Placement", "-- snapshot " + c["snapshot_sha256"]]
    for label in ("moves", "cost"):
        row = c[label]
        weights = list(row["residents"].values())
        args = f'{weights} {row["retire"]} {row["base"]}'
        t, lower = row["threshold"], row["lower"]
        parts.append(f"example : lowerBound {args} {t} = {lower} := by decide +kernel")
        if lower:
            parts.append(f"theorem {label}Bound : ¬ CanRetire {args} {lower-1} :=\n"
                         f"  retirement_impossible {args} {lower-1} {t} (by decide +kernel)\n"
                         f"#print axioms {label}Bound")
    return "\n".join(parts)+"\n"


def main():
    import argparse
    import json
    from . import read
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("snapshot")
    p.add_argument("plan", nargs="?")
    p.add_argument("--verify", help="compare an existing JSON certificate with a fresh calculation")
    p.add_argument("--lean", help="write the retirement inequalities to a fresh Lean file")
    args = p.parse_args()
    try:
        s, plan = read(args.snapshot), read(args.plan) if args.plan else None
        if args.verify:
            verify(s, read(args.verify), plan)
        if args.lean:
            source = bound_replay(s, plan)
            with open(args.lean, "x", encoding="utf-8") as f:
                f.write(source)
        print(json.dumps(certify(s, plan), sort_keys=True))
    except (ValueError, OSError) as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
