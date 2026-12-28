"""CP-SAT is an untrusted proposer. Each returned witness passes check()."""
from fractions import Fraction
from math import isfinite, lcm
from time import monotonic
from . import Model, check, digest, require


def shortage(snapshot):
    """Necessary aggregate inequalities, also for groups forced into a host pool."""
    m = Model(snapshot)
    for pool in sorted({tuple(m.hosts)} | {tuple(a) for a in m.allowed.values()}):
        forced = [v for v in m.vms if set(m.allowed[v]).issubset(pool)]
        slots = min(len(pool), len(m.hosts) - m.retire)
        for service, limit in sorted(m.caps.items()):
            vs = [v for v in forced if m.service[v] == service]
            if len(vs) > slots * limit:
                return dict(kind="service", service=service, hosts=list(pool), vms=vs,
                            need=len(vs), available=slots*limit)
        for r in m.resources:
            available = sum(sorted((m.capacity[h][r] for h in pool), reverse=True)[:slots])
            need = sum(m.demand[v][r] for v in forced)
            if need > available:
                return dict(kind="capacity", resource=r, hosts=list(pool), vms=forced,
                            need=str(need), available=str(available))
        if forced and not slots:
            return dict(kind="no_destination", hosts=list(pool), vms=forced)
    return None


def propose(snapshot, seconds=5):
    from ortools.sat.python import cp_model
    require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, "bad seconds")
    deadline = monotonic() + seconds
    m = Model(snapshot)
    result = dict(status="unknown", snapshot_sha256=digest(snapshot))
    cert = shortage(snapshot)
    if cert:
        return dict(result, status="infeasible", shortage=cert)
    if monotonic() >= deadline:
        return result
    model = cp_model.CpModel()
    off = {h: model.new_bool_var("") for h in m.hosts}
    model.add(sum(off.values()) == m.retire)
    x = {(v,h): model.new_bool_var("") for v in m.vms for h in m.allowed[v]}
    for v in m.vms:
        model.add_exactly_one(x[v,h] for h in m.allowed[v])
    for (v,h), var in x.items():
        model.add(var + off[h] <= 1)
    for h in m.hosts:
        for service, limit in m.caps.items():
            model.add(sum(x.get((v,h), 0) for v in m.vms if m.service[v] == service)
                      <= min(limit, len(m.vms)))
        for a,b in m.apart:
            model.add(x.get((a,h), 0) + x.get((b,h), 0) <= 1)
    moves = sum(var for (v,h), var in x.items() if m.current[v] not in (None,h))
    # Each newly retired host loses every current resident.
    residents = [sum(src == h for src in m.current.values()) for h in m.hosts]
    forced = sum(src in m.offline for src in m.current.values())
    model.add(moves >= forced + sum(sorted(residents)[:m.retire]))
    # Common exact utilization denominator. Reject unsupported coefficient sizes.
    rows = []
    scale = 1
    for h in m.hosts:
        for r in m.resources:
            cap = m.capacity[h][r]
            row = []
            for v in m.vms:
                if (v,h) not in x:
                    continue
                qty = m.demand[v][r]
                if qty > cap:
                    model.add(x[v,h] == 0)
                elif qty:
                    q = qty / cap
                    scale = lcm(scale, q.denominator)
                    row.append((q, x[v,h]))
            if row:
                rows.append(row)
    require(scale * (len(m.vms)+2) < 2**61, "exact CP-SAT scaling too large")
    peak = model.new_int_var(0, scale, "peak")
    for row in rows:
        model.add(sum(int(q * scale) * var for q,var in row) <= peak)
    model.minimize(moves * (scale + 1) + peak)
    err = model.validate()
    require(not err, err)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    remaining = deadline - monotonic()
    if remaining <= 0:
        return result
    solver.parameters.max_time_in_seconds = remaining
    status = solver.solve(model)
    result.update(solver_status=solver.status_name(status), scale=scale)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        plan = dict(assign={v:h for (v,h), var in x.items() if solver.value(var)},
                    retired=[h for h in m.hosts if solver.value(off[h])])
        receipt = check(snapshot, plan)
        result.update(status="feasible", plan=plan, receipt=receipt,
                      score=receipt["moves"]*(scale+1)+int(Fraction(receipt["peak"])*scale),
                      solver_lower_bound=solver.best_objective_bound)
    return result
