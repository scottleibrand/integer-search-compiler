"""CP-SAT is an untrusted proposer. Each returned witness passes check()."""
from fractions import Fraction
from math import gcd, isfinite, lcm
from time import monotonic
from . import Model, check, digest, order, require

BIG = 2**61
ROUNDED = 1_000_000


def shortage(snapshot):
    """Necessary aggregate inequalities, also for groups forced into a host pool."""
    m = Model(snapshot)
    for pool in sorted({tuple(m.hosts)} | {tuple(a) for a in m.allowed.values()}):
        forced = [v for v in m.vms if set(m.allowed[v]).issubset(pool)]
        slots = min(len(pool), len(m.hosts) - m.retire)
        for service in sorted(m.caps):
            vs = [v for v in forced if m.service[v] == service]
            available = sum(sorted((m.slots(h, service) for h in pool), reverse=True)[:slots])
            if len(vs) > available:
                return dict(kind="service", service=service, hosts=list(pool), vms=vs,
                            need=len(vs), available=available)
        for r in m.resources:
            available = sum(sorted((m.limit[h][r] for h in pool), reverse=True)[:slots])
            need = sum(m.demand[v][r] for v in forced)
            if need > available:
                return dict(kind="capacity", resource=r, hosts=list(pool), vms=forced,
                            need=str(need), available=str(available))
        if forced and not slots:
            return dict(kind="no_destination", hosts=list(pool), vms=forced)
    return None


def ceil_div(a, b):
    return -(-a // b)


class Search:
    """Exact integer limits, plus utilization in units of 1/scale."""
    def __init__(self, m, peak_scale=None):
        self.m = m
        unit = {r: lcm(*(x[r].denominator for x in [*m.capacity.values(), *m.demand.values()]))
                for r in m.resources}
        self.demand = {v: [int(m.demand[v][r]*unit[r]) for r in m.resources] for v in m.vms}
        self.capacity = {h: [int(m.capacity[h][r]*unit[r]) for r in m.resources] for h in m.hosts}
        self.limit = {h: [int(m.limit[h][r]*unit[r]) for r in m.resources] for h in m.hosts}
        # Hosts where each VM fits on its own.
        self.fits = {v: [h for h in m.allowed[v]
                         if all(d <= c for d, c in zip(self.demand[v], self.limit[h]))
                         and (m.service[v] not in m.caps or m.slots(h, m.service[v]))] for v in m.vms}
        self.scale = peak_scale or self.exact_scale()
        self.exact = self.scale is not None and peak_scale is None
        self.scale = self.scale or ROUNDED

    def exact_scale(self):
        """Common denominator of every possible utilization, or None if too large for CP-SAT."""
        m, scale, sizes = self.m, 1, {}
        for i in range(len(m.resources)):
            sizes[i] = {d[i] for d in self.demand.values() if d[i]}
        for i, cap in {(i, c) for row in self.capacity.values() for i, c in enumerate(row) if c}:
            for d in sizes[i]:
                scale = lcm(scale, cap // gcd(d, cap))
            if scale * (len(m.vms)+2) >= BIG:
                return None
        return scale

    def voluntary(self, v):
        """A placed VM that may stay where it is and has a cost to move."""
        return self.m.cost[v] and self.m.current[v] in self.fits[v]

    def build(self, options, cuts):
        """A model over the given destinations. VMs with one option become constants."""
        from ortools.sat.python import cp_model
        m, model = self.m, cp_model.CpModel()
        total = cp_model.LinearExpr.weighted_sum
        impossible = lambda: model.add_bool_or([])
        where = {h: [] for h in m.hosts}
        x, fixed = {}, {}
        for v in m.vms:
            if not options[v]:
                impossible()
            elif len(options[v]) == 1:
                fixed[v] = options[v][0]
            else:
                for h in options[v]:
                    x[v, h] = model.new_bool_var("")
                    where[h].append(v)
                model.add_exactly_one(x[v, h] for h in options[v])
        held = {h: [] for h in m.hosts}
        for v, h in fixed.items():
            held[h].append(v)
        off = {}
        if m.retire:
            off = {h: model.new_bool_var("") for h in m.hosts}
            model.add(sum(off.values()) == m.retire)
            for h in m.hosts:
                if held[h]:
                    model.add(off[h] == 0)
                for v in where[h]:
                    model.add_implication(x[v, h], off[h].negated())

        def at_most(pairs, bound):
            pairs = [(c, var) for c, var in pairs if c]
            if bound < 0:
                return impossible()
            size = sum(c for c, _ in pairs)
            if size > bound:
                g = gcd(*(c for c, _ in pairs))
                require(size // g < BIG, "one host's total demand is too large for CP-SAT")
                model.add(total([var for _, var in pairs], [c // g for c, _ in pairs]) <= bound // g)

        rows, floor, top = [], 0, 0
        for h in m.hosts:
            for i in range(len(m.resources)):
                base = sum(self.demand[v][i] for v in held[h])
                pairs = [(self.demand[v][i], x[v, h]) for v in where[h] if self.demand[v][i]]
                at_most(pairs, self.limit[h][i]-base)
                cap = self.capacity[h][i]
                if cap:
                    start = ceil_div(base*self.scale, cap)
                    pairs = [(ceil_div(d*self.scale, cap), var) for d, var in pairs]
                    high = start+sum(c for c, _ in pairs)
                    require(high < BIG, "peak_scale is too large")
                    floor, top = max(floor, start), max(top, high)
                    if pairs:
                        rows.append((high, start, pairs))
            groups = {}
            for v in where[h]:
                if m.service[v] in m.caps:
                    groups.setdefault(m.service[v], []).append((1, x[v, h]))
            used = {}
            for v in held[h]:
                if m.service[v] in m.caps:
                    used[m.service[v]] = used.get(m.service[v], 0)+1
            for s in groups.keys() | used.keys():
                at_most(groups.get(s, []), m.slots(h, s)-used.get(s, 0))

        def exclude(row):
            """Not every VM of row on its given host."""
            lits = []
            for v, h in row.items():
                if v in fixed:
                    if fixed[v] != h:
                        return
                elif (v, h) not in x:
                    return
                else:
                    lits.append(x[v, h].negated())
            model.add_bool_or(lits)
        for a, b in m.apart:
            for h in set(options[a]) & set(options[b]):
                if m.conflict(a, b, h):
                    exclude({a: h, b: h})
        for row in [*m.forbidden, *cuts]:
            exclude(row)

        moved = [v for v, h in fixed.items() if m.current[v] not in (None, h)]
        going = [(v, var) for (v, h), var in x.items() if m.current[v] not in (None, h)]
        cost = sum(m.cost[v] for v in moved) + total([var for _, var in going], [m.cost[v] for v, _ in going])
        require(sum(m.cost.values()) < BIG, "move costs are too large")
        if m.max_moves is not None:
            at_most([(1, var) for _, var in going], m.max_moves-len(moved))
        if m.retire:     # Each newly retired host loses every current resident.
            leave, gone = dict.fromkeys(m.hosts, 0), 0
            for v, h in m.current.items():
                if h in leave:
                    leave[h] += m.cost[v]
                elif h is not None:
                    gone += m.cost[v]
            model.add(cost >= gone+sum(sorted(leave.values())[:m.retire]))
        peak = model.new_int_var(floor, max(floor, top), "peak")
        for high, start, pairs in rows:
            if high > floor:
                model.add(total([var for _, var in pairs], [c for c, _ in pairs]) + start <= peak)
        return model, x, fixed, off, cost, peak

    def run(self, cuts, deadline, workers):
        """Return (CP-SAT status name, plan or None, bounds)."""
        from ortools.sat.python import cp_model

        def solve(model, until):
            left = until-monotonic()
            if left <= 0:
                return None, "UNKNOWN"
            err = model.validate()
            require(not err, err)
            solver = cp_model.CpSolver()
            solver.parameters.num_workers = workers
            solver.parameters.max_time_in_seconds = left
            return solver, solver.status_name(solver.solve(model))

        def plan(solver, x, fixed, off):
            assign = dict(fixed)
            assign.update({v: h for (v, h), var in x.items() if solver.value(var)})
            return dict(assign=assign, retired=[h for h in off if solver.value(off[h])])

        found = ("OPTIMAL", "FEASIBLE")
        m = self.m
        # First keep every VM that can stay. Any answer then has the least
        # possible move cost, and only new or displaced VMs are variables.
        stay = {v: [m.current[v]] if self.voluntary(v) else self.fits[v] for v in m.vms}
        if any(len(self.fits[v]) > 1 and len(stay[v]) == 1 for v in m.vms):
            model, x, fixed, off, cost, peak = self.build(stay, cuts)
            model.minimize(peak)
            now = monotonic()
            solver, status = solve(model, now+(deadline-now)/2)
            if status in found:
                return status, plan(solver, x, fixed, off), dict(
                    cost=solver.value(cost), peak=round(solver.best_objective_bound))
            if monotonic() >= deadline:
                return "UNKNOWN", None, {}

        def two_pass(options, until, hint, known=None):
            """Least cost, then least peak at that cost. known is a proved lower bound on cost."""
            model, x, fixed, off, cost, peak = self.build(options, cuts)
            def suggest(assign, retired=None):
                model.clear_hints()
                for (v, h), var in x.items():
                    if assign.get(v) in options[v]:
                        model.add_hint(var, h == assign[v])
                for h, var in off.items() if retired is not None else ():
                    model.add_hint(var, h in retired)
            suggest(hint)
            if known is not None:
                model.add(cost >= known)
            model.minimize(cost)
            solver, status = solve(model, until)
            if status not in found:
                return status, None, {}
            best, least = plan(solver, x, fixed, off), solver.value(cost)
            bounds = dict(cost=round(solver.best_objective_bound))
            suggest(best["assign"], best["retired"])
            model.add(cost <= least)
            model.minimize(peak)
            second, state = solve(model, until)
            if state in found:
                best = plan(second, x, fixed, off)
                if status == "OPTIMAL":
                    bounds["peak"] = round(second.best_objective_bound)
            return ("OPTIMAL" if status == state == "OPTIMAL" else "FEASIBLE"), best, bounds

        # Next move only VMs on hosts that start over a limit, or on the hosts
        # with the most room, where one departure helps most.
        hurt, known = self.repairs()
        local = None
        hurt = hurt | set(self.roomy()[:8+2*m.retire])
        if hurt:
            options = {v: [m.current[v]] if self.voluntary(v) and m.current[v] not in hurt
                       else self.fits[v] for v in m.vms}
            if any(len(options[v]) < len(self.fits[v]) for v in m.vms):
                now = monotonic()
                _, local, bounds = two_pass(options, now+(deadline-now)/2, m.current, known)
        status, best, wide = two_pass(self.fits, deadline, local["assign"] if local else m.current, known)
        if best or not local:
            return status, best, wide
        # The restricted search proves nothing about other plans, except through known.
        return "FEASIBLE", local, dict(cost=known)

    def roomy(self):
        """Hosts by how full their fullest resource is at the start, emptiest first."""
        load = {h: [0]*len(self.m.resources) for h in self.m.hosts}
        for v, h in self.m.current.items():
            if h in load:
                load[h] = [a+b for a, b in zip(load[h], self.demand[v])]
        return sorted(load, key=lambda h: (max((a/c for a, c in zip(load[h], self.capacity[h]) if c), default=0), h))

    def repairs(self):
        """Hosts whose residents cannot all stay, and a lower bound on the total move cost."""
        m, hurt, bound = self.m, set(), 0
        homes = {h: [] for h in m.hosts}
        for v, h in m.current.items():
            if h is None:
                continue
            if h in self.fits[v]:
                homes[h].append(v)
            else:
                bound += m.cost[v]
        for h, vs in homes.items():
            least = 0
            for s in {m.service[v] for v in vs} & m.caps.keys():     # Services do not overlap.
                costs = sorted(m.cost[v] for v in vs if m.service[v] == s)
                extra = max(0, len(costs)-m.slots(h, s))
                if extra:
                    hurt.add(h)
                    least += sum(costs[:extra])
            for i, limit in enumerate(self.limit[h]):
                excess = sum(self.demand[v][i] for v in vs)-limit
                if excess > 0:
                    hurt.add(h)
                    extra = 0
                    for d in sorted((self.demand[v][i] for v in vs), reverse=True):
                        if excess <= 0:
                            break
                        excess -= d
                        extra += 1
                    least = max(least, sum(sorted(m.cost[v] for v in vs)[:extra]))
            bound += least
        for a, b in m.apart:
            h = m.current[a]
            if h in homes and h == m.current[b] and m.conflict(a, b, h):
                hurt.add(h)
        return hurt, bound


def propose(snapshot, seconds=5, *, workers=1, peak_scale=None, executable=False, _cuts=()):
    """Least move cost first, then least peak. Every returned plan passes check()."""
    require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, "bad seconds")
    require(type(workers) is int and workers > 0, "bad workers")
    require(peak_scale is None or (type(peak_scale) is int and peak_scale > 0), "bad peak_scale")
    deadline = monotonic() + seconds
    m = Model(snapshot)
    result = dict(status="unknown", snapshot_sha256=digest(snapshot))
    cert = shortage(snapshot)
    if cert:
        return dict(result, status="infeasible", shortage=cert)
    if monotonic() >= deadline:
        return result
    search = Search(m, peak_scale)
    result.update(peak_scale=search.scale, peak_exact=search.exact)
    cuts, rejected, unsure = list(_cuts), 0, False
    while True:
        status, plan, bounds = search.run(cuts, deadline, workers)
        if plan and executable:
            try:
                steps = order(snapshot, plan)
            except TimeoutError:
                steps, unsure = None, True
            if steps is None:
                # New VMs can always be placed last, so only placed VMs decide the order.
                rejected += 1
                cuts.append({v: h for v, h in plan["assign"].items() if m.current[v] is not None})
                continue
            plan["steps"] = steps
        break
    if unsure and status in ("OPTIMAL", "INFEASIBLE"):
        # A skipped plan may have had an order after all.
        status = "FEASIBLE" if plan else "UNKNOWN"
    result["solver_status"] = status
    if rejected:
        result["rejected_without_order"] = rejected
    if plan:
        result.update(status="feasible", plan=plan, receipt=check(snapshot, plan), solver_bounds=bounds)
    elif status == "INFEASIBLE":
        result["status"] = "infeasible_unverified"
        if rejected:
            result["reason"] = "no executable order"
    return result


def propose_many(snapshot, limit=20, seconds=5, **options):
    """Yield plans best first, each with a different assignment. seconds applies to each."""
    require(type(limit) is int and limit >= 0, "bad limit")
    cuts = []
    for _ in range(limit):
        result = propose(snapshot, seconds, _cuts=cuts, **options)
        if result["status"] != "feasible":
            return
        yield result
        cuts.append(result["plan"]["assign"])
