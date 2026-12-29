"""Independent weighted packing lower bounds for mandatory workloads."""
from math import lcm
from pathlib import Path

from . import Model, digest, require


def patterns(items, room, *, budget=2_000_000):
    """Enumerate every feasible single-host subset, or raise on incomplete search."""
    require(type(budget) is int and budget > 0, "invalid budget")
    require(len(items) <= 512 and room and all(type(v) is int and v >= 0 for v in room)
            and all(len(row) == len(room) and all(type(v) is int and v >= 0 for v in row)
                    for row in items), "expected at most 512 nonnegative integer vectors")

    def visit(left, selected, start):
        nonlocal budget
        yield selected
        for i in range(start, len(items)):
            budget -= 1
            if budget < 0:
                raise TimeoutError("pattern budget exhausted, no certificate")
            rest = tuple(c-x for c, x in zip(left, items[i]))
            if min(rest) >= 0:
                yield from visit(rest, selected+(i,), i+1)
    yield from visit(room, (), 0)


def problem(snapshot, weights):
    m = Model(snapshot)
    require(type(weights) is dict and weights and
            all(v in m.demand and v not in m.optional and v not in m.removable
                and type(w) is int and w >= 0 for v, w in weights.items()),
            "expected nonnegative integer prices on mandatory, non-shrinking VMs")
    ids = sorted(v for v, w in weights.items() if w)
    require(ids and len(ids) <= 512, "select 1 to 512 positive prices")
    pool = sorted({h for v in ids for h in m.allowed[v]})
    require(pool, "no eligible hosts, use certify")
    # Relax the pool to identical hosts with each coordinate set to its maximum.
    rows = [[m.demand[v][r] for r in m.resources] for v in ids]
    cap = [max(m.limit[h][r] for h in pool) for r in m.resources]
    units = [lcm(*(x.denominator for x in col)) for col in zip(cap, *rows)]
    def scale(row):
        return [int(x*u) for x, u in zip(row, units)]
    return ids, pool, min(len(pool), len(m.hosts)-m.retire), scale(cap), list(map(scale, rows))


def weighted(snapshot, weights, *, budget=2_000_000):
    """Check prices without a solver. A surviving relaxation gives no feasibility claim."""
    ids, pool, slots, cap, rows = problem(snapshot, weights)
    prices = [weights[v] for v in ids]
    maximum = max(sum(prices[i] for i in p) for p in patterns(rows, cap, budget=budget))
    total = sum(prices)
    return dict(schema=1, snapshot_sha256=digest(snapshot), weights=weights.copy(),
                pool=pool, slots=slots, total=total, per_host=maximum,
                minimum_hosts_lower=(total+maximum-1)//maximum if maximum else None,
                status="infeasible" if total > maximum*slots else "unknown")


def verify(snapshot, certificate, *, budget=2_000_000):
    require(type(certificate) is dict and "weights" in certificate, "invalid certificate")
    require(digest(weighted(snapshot, certificate["weights"], budget=budget)) ==
            digest(certificate), "certificate mismatch")
    return True


def replay(snapshot, certificate, *, budget=2_000_000):
    """Prove the relaxation bound in Lean, with normalized inputs supplied by Python."""
    verify(snapshot, certificate, budget=budget)
    weights = certificate["weights"]
    ids, _, slots, cap, rows = problem(snapshot, weights)
    k = certificate["minimum_hosts_lower"] or slots+1
    values = [(weights[v], row) for v, row in zip(ids, rows)]
    return Path(__file__).with_name("Packing.lean").read_text() + f"""
open Packing
-- snapshot {digest(snapshot)}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
def items : List Item := {values}
theorem hostBound {{bs}} (h : Fits items {cap} bs) : {k} ≤ bs.length :=
  minimum (by decide +kernel) h
#print axioms hostBound
"""


def suggest(snapshot, ids=None, *, budget=100_000, seconds=5):
    """Optional LP price proposal. Pass the returned prices to weighted for evidence."""
    from ortools.linear_solver import pywraplp
    from fractions import Fraction
    from math import isfinite

    require(type(seconds) in (int, float) and isfinite(seconds) and 0 < seconds <= 86400,
            "invalid LP time limit")
    if ids is None:
        m = Model(snapshot)
        ids = [v for v in m.vms if v not in m.optional and v not in m.removable]
    ids, _, _, cap, rows = problem(snapshot, dict.fromkeys(ids, 1))
    solver = pywraplp.Solver.CreateSolver("GLOP")
    if solver is None:
        raise RuntimeError("GLOP unavailable")
    solver.SetTimeLimit(max(1, int(seconds*1000)))
    variables = [solver.NumVar(0, 1, "") for v in ids]
    for p in patterns(rows, cap, budget=budget):
        if len(p) > 1:
            constraint = solver.RowConstraint(0, 1, "")
            for i in p:
                constraint.SetCoefficient(variables[i], 1)
    solver.Maximize(sum(variables))
    if solver.Solve() not in (solver.OPTIMAL, solver.FEASIBLE):
        raise RuntimeError("no LP proposal")
    values = [Fraction(v.solution_value()).limit_denominator(1000) for v in variables]
    scale = lcm(*(v.denominator for v in values))
    if scale > 10**9:
        return {v: max(0, round(x.solution_value()*10**7)) for v, x in zip(ids, variables)}
    return {v: max(0, int(x*scale)) for v, x in zip(ids, values)}


def paired(snapshot, first, second, *, budget=2_000_000):
    """Tighten a host bound by measuring how much first-price slack is available."""
    require(type(first) is dict and type(second) is dict and first.keys() == second.keys()
            and all(type(i) is int and i >= 0 for i in (*first.values(), *second.values())),
            "expected two nonnegative price maps on the same VMs")
    ids, pool, slots, cap, rows = problem(snapshot, {v: first[v]+second[v] for v in first})
    a = [first[v] for v in ids]
    b = [second[v] for v in ids]
    frontier = {}
    for p in patterns(rows, cap, budget=budget):
        x = sum(a[i] for i in p)
        y = sum(b[i] for i in p)
        frontier[x] = max(frontier.get(x, 0), y)
    limit = max(frontier)
    require(limit > 0, "need positive attainable first price")
    target = (sum(a)+limit-1)//limit
    slack = target*limit-sum(a)
    other = max(y for x, y in frontier.items() if x+slack >= limit)
    lower = target + int(sum(b) > target*other)
    return dict(schema=1, snapshot_sha256=digest(snapshot), first=first.copy(), second=second.copy(),
                pool=pool, slots=slots, total=sum(a), second_total=sum(b), per_host=limit,
                slack=slack, second_limit=other, minimum_hosts_lower=lower,
                status="infeasible" if lower > slots else "unknown")


def paired_proof(values, certificate):
    """Return the Lean item tags and proof rule for a strict paired improvement."""
    a = certificate["per_host"]
    b = certificate["second_limit"]
    gap = certificate["slack"]+1
    require((certificate["minimum_hosts_lower"]-1)*a >= certificate["total"],
            "no paired improvement, replay first prices with weighted")
    base = 1+max(y for _, y in values)
    tags = [x*base+y for x, y in values]
    rule = (f"dualMinimum (base := {base}) (a := {a}) (b := {b}) (gap := {gap}) "
            "(by decide +kernel) (by decide +kernel)")
    return tags, rule


def paired_replay(snapshot, certificate, *, budget=2_000_000):
    first, second = certificate["first"], certificate["second"]
    require(digest(paired(snapshot, first, second, budget=budget)) == digest(certificate),
            "certificate mismatch")
    ids, _, _, cap, rows = problem(snapshot, {v: first[v]+second[v] for v in first})
    tags, rule = paired_proof([(first[v], second[v]) for v in ids], certificate)
    return Path(__file__).with_name("Packing.lean").read_text() + f"""
open Packing
-- snapshot {digest(snapshot)}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
def items : List Item := {list(zip(tags, rows))}
theorem hostBound {{bs}} (h : Fits items {cap} bs) : {certificate["minimum_hosts_lower"]} ≤ bs.length :=
  {rule} (by decide +kernel) h
#print axioms hostBound
"""


def suggest_pair(snapshot, ids=None, *, budget=100_000, seconds=10, max_pairs=100):
    """Try LP pricing either side of a co-location decision. Return checked evidence or None.

    The wall-clock limit is for LP discovery after enumeration. The pattern budget
    bounds each traversal independently. Exhaustion never establishes feasibility.
    """
    from itertools import combinations
    from math import isfinite
    from time import monotonic
    from ortools.linear_solver import pywraplp

    require(type(seconds) in (int, float) and isfinite(seconds) and 0 < seconds <= 86400,
            "invalid LP time limit")
    require(type(max_pairs) is int and max_pairs > 0, "invalid pair limit")
    if ids is None:
        m = Model(snapshot)
        ids = [v for v in m.vms if v not in m.optional and v not in m.removable]
    ids, _, slots, cap, rows = problem(snapshot, dict.fromkeys(ids, 1))
    subsets = list(patterns(rows, cap, budget=budget))
    deadline = monotonic()+seconds

    def propose(pair, together):
        solver = pywraplp.Solver.CreateSolver("GLOP")
        if solver is None:
            raise RuntimeError("GLOP unavailable")
        prices = [solver.NumVar(0, 1, "") for _ in ids]
        bonus = solver.NumVar(0, 1, "")
        for subset in subsets:
            if len(subset) < 2:
                continue
            both = pair[0] in subset and pair[1] in subset
            if both and not together:
                continue
            r = solver.RowConstraint(0, 1, "")
            for i in subset:
                r.SetCoefficient(prices[i], 1)
            if both:
                r.SetCoefficient(bonus, 1)
        solver.Maximize(sum(prices)+(bonus if together else 0))
        left = deadline-monotonic()
        if left <= 0:
            return None
        solver.SetTimeLimit(max(1, int(left*1000)))
        if solver.Solve() not in (solver.OPTIMAL, solver.FEASIBLE):
            return None
        if solver.Objective().Value() <= slots+1e-7:
            return None
        return {v: max(0, round(x.solution_value()*10**7)) for v, x in zip(ids, prices)}

    for index, pair in enumerate(combinations(range(len(ids)), 2)):
        if index >= max_pairs or monotonic() >= deadline:
            break
        # First exclude packings where the pair must be separated. Then seek
        # a first-price bound that makes every co-located pattern too costly.
        second = propose(pair, False)
        if second is None:
            continue
        first = propose(pair, True)
        if first is None or not any(first.values()):
            continue
        c = paired(snapshot, first, second, budget=budget)
        if c["status"] == "infeasible" and c["total"] <= slots*c["per_host"]:
            return c
    return None
