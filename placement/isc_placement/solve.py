"""CP-SAT is an untrusted proposer. Each returned witness passes check()."""
from fractions import Fraction
from math import gcd, isfinite, lcm
from time import monotonic
from . import Model, blocked, changed, check, digest, _order, require

BIG = 2**61
ROUNDED = 1_000_000


def shortage(snapshot):
    """Necessary aggregate inequalities, also for groups forced into a host pool."""
    m = Model(snapshot)
    for pool in sorted({tuple(m.hosts)} | {tuple(a) for a in m.allowed.values()}):
        forced = [v for v in m.vms if v not in m.optional and set(m.allowed[v]).issubset(pool)]
        # Members of a shrinking pool are alike, so leave out as many as may be removed.
        for k, placed in m.pools.values():
            gone = [v for v in forced if v in placed][:k]
            forced = [v for v in forced if v not in gone]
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
            return dict(kind="no_destination", hosts=list(pool), vms=forced,
                        need=len(forced), available=0)
    return None


def ceil_div(a, b):
    return -(-a // b)


class Search:
    """Exact integer limits, plus utilization in units of 1/scale."""
    def __init__(self, m, peak_scale=None):
        self.m = m
        # Pool redistribution can change denominators. Preserve both pre- and
        # post-redistribution units, including grandfathered load limits.
        rows = [*m.capacity.values(), *m.before.values(), *m.demand.values(), *m.limit.values()]
        unit = {r: lcm(*(x[r].denominator for x in rows)) for r in m.resources}
        self.unit = unit
        self.demand = {v: [int(m.demand[v][r]*unit[r]) for r in m.resources] for v in m.vms}
        self.capacity = {h: [int(m.capacity[h][r]*unit[r]) for r in m.resources] for h in m.hosts}
        self.limit = {h: [int(m.limit[h][r]*unit[r]) for r in m.resources] for h in m.hosts}
        # Hosts where each VM fits on its own.
        self.fits = {v: [h for h in m.allowed[v]
                         if all(d <= c for d, c in zip(self.demand[v], self.limit[h]))
                         and (m.service[v] not in m.caps or m.slots(h, m.service[v]))] for v in m.vms}
        # None stands for unplaced or removed.
        self.options = {v: self.fits[v]+[None]*(v in m.optional or v in m.removable) for v in m.vms}
        self.goals = [i for i, r in enumerate(m.resources) if r in m.peak_resources]
        # One VM outweighs every VM of lower priority together.
        self.weight, step = {}, 1
        for level in sorted(set(m.optional.values())):
            vs = [v for v in m.optional if m.optional[v] == level]
            self.weight.update(dict.fromkeys(vs, step))
            step *= len(vs)+1
            require(step < BIG, "too many optional VMs at different priorities")
        self.scale = peak_scale or self.exact_scale()
        self.exact = self.scale is not None and peak_scale is None
        self.scale = self.scale or ROUNDED

    def exact_scale(self):
        """Common denominator of every possible utilization, or None if too large for CP-SAT."""
        m, scale, sizes = self.m, 1, {}
        for i in self.goals:
            sizes[i] = {d[i] for d in self.demand.values() if d[i]}
        for i, cap in {(i, c) for row in self.capacity.values() for i, c in enumerate(row) if c and i in sizes}:
            for d in sizes[i]:
                scale = lcm(scale, cap // gcd(d, cap))
            if scale * (len(m.vms)+2) >= BIG:
                return None
        return scale

    def voluntary(self, v):
        """A placed VM that may stay where it is and has a cost to move."""
        return self.m.cost[v] and self.m.current[v] in self.fits[v]

    def build(self, options, cuts, relax=False, until=float("inf")):
        """A model over the given destinations. VMs with one option become constants.
        Raises TimeoutError once until has passed, since building can outlast the search.

        relax adds a slack variable to each capacity, service cap and the move limit.
        """
        from ortools.sat.python import cp_model
        m, model = self.m, cp_model.CpModel()
        total = cp_model.LinearExpr.weighted_sum
        impossible = lambda: model.add_bool_or([])
        where = {h: [] for h in m.hosts}
        x, fixed = {}, {}
        for v in m.vms:
            if monotonic() >= until:
                raise TimeoutError
            if not options[v]:
                impossible()
            elif len(options[v]) == 1:
                fixed[v] = options[v][0]
            else:
                for h in options[v]:
                    x[v, h] = model.new_bool_var("")
                    if h is not None:
                        where[h].append(v)
                model.add_exactly_one(x[v, h] for h in options[v])
        held = {h: [] for h in m.hosts}
        for v, h in fixed.items():
            if h is not None:
                held[h].append(v)
        for k, placed in m.pools.values():
            model.add(sum(int(fixed[v] is None) if v in fixed else x.get((v, None), 0) for v in placed) == k)
        slack, excess = {}, {}
        off = {}
        if m.retire:
            off = {h: model.new_bool_var("") for h in m.hosts}
            model.add(sum(off.values()) == m.retire)
            for h in m.hosts:
                if held[h]:
                    model.add(off[h] == 0)
                for v in where[h]:
                    model.add_implication(x[v, h], off[h].negated())

        def at_most(pairs, bound, key=None):
            pairs = [(c, var) for c, var in pairs if c]
            if relax and key:
                most = max(0, sum(c for c, _ in pairs if c > 0)-bound)
                if most:     # A negative coefficient belongs to a host that may retire.
                    require(most < BIG, "one host's total demand is too large for CP-SAT")
                    if key[0] == "service_cap":     # Shared by all hosts.
                        most = len(m.vms)
                    if key not in slack:
                        slack[key] = model.new_int_var(0, most, ""), most
                        excess[key] = [0]
                    excess[key].append(total([v for _, v in pairs], [c for c, _ in pairs])-bound)
                return
            if bound < sum(c for c, _ in pairs if c < 0):
                return impossible()
            size = sum(c for c, _ in pairs if c > 0)
            if size > bound:
                g = gcd(*(c for c, _ in pairs))
                require(sum(abs(c) for c, _ in pairs) // g < BIG,
                        "one host's total demand is too large for CP-SAT")
                model.add(total([var for _, var in pairs], [c // g for c, _ in pairs]) <= bound // g)

        rows, floor, top = [], 0, 0
        lost = dict.fromkeys(m.hosts, False)     # Certain to lose a VM.
        residents = {h: [] for h in m.hosts}
        for v, h in m.current.items():
            if h in residents:
                residents[h].append(v)
            if h in lost and h not in options[v]:
                lost[h] = True
        for h in m.hosts:
            if monotonic() >= until:
                raise TimeoutError
            for i in range(len(m.resources)):
                r = m.resources[i]
                stuck = r in m.sticky     # Residents are in the starting load whether they stay or go.
                counted = (residents[h] + [v for v in held[h] if m.current[v] != h]
                           if stuck else held[h])
                base = sum(self.demand[v][i] for v in counted)
                pairs = [(self.demand[v][i], x[v, h]) for v in where[h]
                         if self.demand[v][i] and (not stuck or m.current[v] != h)]
                empty = off.get(h) if stuck and base else None     # Retiring clears a sticky load.
                at_most(pairs+([(-base, empty)] if empty is not None else []), self.limit[h][i]-base, None if (h, r) in m.over else ("capacity", h, r))
                cap = self.capacity[h][i]
                if cap and i in self.goals and not relax:
                    # Count each held VM exactly as it would in the wider model.
                    start = sum(ceil_div(self.demand[v][i]*self.scale, cap) for v in counted)
                    pairs = [(ceil_div(d*self.scale, cap), var) for d, var in pairs]
                    high = start+sum(c for c, _ in pairs)
                    require(high < BIG, "peak_scale is too large")
                    sure = not m.changed_only or any(self.changes(v, h) for v in held[h]) or lost[h]
                    top = max(top, high)
                    if sure and empty is None:
                        floor = max(floor, start)
                    if pairs or not sure or empty is not None:
                        rows.append((high, start, pairs, None if sure else h, empty))
            groups = {}
            for v in where[h]:
                if m.service[v] in m.caps:
                    groups.setdefault(m.service[v], []).append((1, x[v, h]))
            used = {}
            for v in held[h]:
                if m.service[v] in m.caps:
                    used[m.service[v]] = used.get(m.service[v], 0)+1
            for s in groups.keys() | used.keys():
                at_most(groups.get(s, []), m.slots(h, s)-used.get(s, 0),
                        None if (h, s) in m.over_service else ("service_cap", s))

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
            for h in (set(options[a]) & set(options[b])) - {None}:
                if m.conflict(a, b, h):
                    exclude({a: h, b: h})
        for row in [*m.forbidden, *cuts]:
            exclude(row)

        # Count each migration once. Paying a large cost on every destination
        # can overflow CP-SAT's domain check. Stays and pool removals are free.
        require(sum(m.cost.values()) < BIG, "move costs are too large")
        moved = [v for v, h in fixed.items() if h is not None and m.current[v] not in (None, h)]
        going = {}
        for v, h in m.current.items():
            if h is not None and v not in fixed:
                going[v] = model.new_bool_var("")
                model.add(going[v] + x.get((v, h), 0) + x.get((v, None), 0) == 1)
        cost = model.new_int_var(0, sum(m.cost.values()), "cost")
        model.add(cost == sum(m.cost[v] for v in moved) +
                  total(list(going.values()), [m.cost[v] for v in going]))
        if m.max_moves is not None:
            at_most([(1, var) for var in going.values()], m.max_moves-len(moved), ("max_moves",))
        if m.retire:     # Each newly retired host loses every current resident.
            leave, gone = dict.fromkeys(m.hosts, 0), 0
            for v, h in m.current.items():
                if h in leave:
                    leave[h] += m.cost[v]
                elif h is not None:
                    gone += m.cost[v]
            model.add(cost >= gone+sum(sorted(leave.values())[:m.retire])-self.spared())
        peak = model.new_int_var(floor, max(floor, top), "peak")
        touched = {}
        for high, start, pairs, h, empty in rows:
            if high > floor:
                row = model.add(total([var for _, var in pairs], [c for c, _ in pairs]) + start <= peak)
                when = [] if empty is None else [empty.negated()]
                if h is not None:
                    if h not in touched:
                        touched[h] = model.new_bool_var("")
                        for v in where[h]:
                            if self.changes(v, h):
                                model.add_implication(x[v, h], touched[h])
                            if m.current[v] == h:
                                model.add_bool_or([x[v, h], touched[h]])
                    when.append(touched[h])
                if when:
                    row.only_enforce_if(when)
        missed = model.new_int_var(0, sum(self.weight.values()), "unplaced")
        model.add(missed == sum(w for v, w in self.weight.items() if v in fixed and fixed[v] is None) + total(
            [x[v, None] for v in self.weight if (v, None) in x],
            [w for v, w in self.weight.items() if (v, None) in x]))
        # Tight even if only the first optimization pass completes. A shared
        # service cap needs the largest excess across hosts, never their sum.
        for key, terms in excess.items():
            model.add_max_equality(slack[key][0], terms)
        self.slack = slack
        return model, x, fixed, off, missed, cost, peak

    def changes(self, v, h):
        """Whether v on h makes h a changed host."""
        return self.m.current[v] != h or self.m.demand[v] != self.m.before[v]

    def spared(self):
        """Most move cost that pool removals can avoid."""
        return sum(sum(sorted((self.m.cost[v] for v in placed), reverse=True)[:k])
                   for k, placed in self.m.pools.values())

    def rank(self, plan):
        """Use the same three objectives as CP-SAT, even on the rounded path."""
        a, m = plan["assign"], self.m
        selected = set(changed(m, a)) if m.changed_only else None
        loads = {}
        for v, h in a.items():
            for i in self.goals:
                src = m.current[v]
                retained = (m.resources[i] in m.sticky and src != h and
                            src in self.capacity and src not in plan["retired"])
                for host in (h, src) if retained else (h,):
                    if selected is not None and host not in selected:
                        continue
                    cap = self.capacity[host][i]
                    if cap:
                        load = ceil_div(self.demand[v][i]*self.scale, cap)
                        loads[host, i] = loads.get((host, i), 0) + load
        return (sum(w for v, w in self.weight.items() if v not in a),
                sum(m.cost[v] for v, h in a.items() if m.current[v] not in (None, h)),
                max(loads.values(), default=0))

    def better(self, incumbent, candidate):
        """A hint can be ignored, or a later solve can run out of time."""
        if incumbent and (not candidate or self.rank(incumbent) < self.rank(candidate)):
            return incumbent
        return candidate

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
            result = dict(assign={v: h for v, h in assign.items() if h is not None},
                          retired=[h for h in off if solver.value(off[h])])
            if m.pools:
                result["removed"] = sorted(v for v in m.removable if assign[v] is None)
            return result

        def lower(solver, status, objective):
            # All objectives minimize one integer variable with no offset or
            # scaling. best_objective_bound is a float and may round *up*.
            if status == "OPTIMAL":
                return solver.value(objective)
            return max(0, solver.response_proto.inner_objective_lower_bound)

        found = ("OPTIMAL", "FEASIBLE")
        m = self.m

        def passes(options, until, hint, known=0):
            """Most placed, then least cost, then least peak. known is a proved lower bound on cost."""
            try:
                model, x, fixed, off, missed, cost, peak = self.build(options, cuts, until=until)
            except TimeoutError:
                return "UNKNOWN", None, {}
            goals = [("unplaced", missed)]*bool(self.weight) + [("cost", cost), ("peak", peak)]
            model.add(cost >= known)
            best, bounds, proved = None, {}, True
            for goal, value in goals:
                model.clear_hints()
                for (v, h), var in x.items():
                    if hint["assign"].get(v) in options[v]:
                        model.add_hint(var, h == hint["assign"].get(v))
                for h, var in off.items() if "retired" in hint else ():
                    model.add_hint(var, h in hint["retired"])
                model.minimize(value)
                solver, status = solve(model, until)
                if status not in found:
                    if best is None:
                        return status, None, {}
                    return "FEASIBLE", best, bounds
                best = hint = self.better(best, plan(solver, x, fixed, off))
                if proved:
                    bounds[goal] = lower(solver, status, value)
                    if goal == "cost":
                        bounds[goal] = max(bounds[goal], known)
                proved = proved and status == "OPTIMAL"
                model.add(value <= solver.value(value))
            return ("OPTIMAL" if proved else "FEASIBLE"), best, bounds

        # First keep every VM that can stay. If that also places every optional
        # VM, it has the least possible move cost, and only new or displaced VMs
        # and members of shrinking pools are variables.
        hurt, known = self.repairs()
        start = dict(assign=m.current)
        local = None

        def attempt(free, until):
            nonlocal local
            options = {v: self.options[v] if free(v) else [m.current[v]]+[None]*(v in m.removable)
                       for v in m.vms}
            if all(len(options[v]) == len(self.options[v]) for v in m.vms):
                return None     # This is the full problem.
            status, best, bounds = passes(options, until, local or start, known)
            local = self.better(local, best)
            return status, best, bounds

        def half():
            now = monotonic()
            return now+(deadline-now)/2
        answer = attempt(lambda v: not self.voluntary(v), half())
        if answer and answer[1] and not self.rank(answer[1])[0] and self.rank(answer[1])[1] == self.settled():
            return answer
        if answer and answer[0] == "INFEASIBLE":
            # Some VM that could stay has to move, on top of every unavoidable move.
            known = max(known, self.settled()+min(m.cost[v] for v in m.vms if self.voluntary(v)))
        # Next move only VMs on hosts that start over a limit, or on the hosts
        # with the most room, where one departure helps most.
        hurt = hurt | set(self.roomy()[:8+2*m.retire])
        attempt(lambda v: not self.voluntary(v) or m.current[v] in hurt, half())
        status, best, bounds = passes(self.options, deadline, local or start, known)
        if self.better(local, best) is not best:
            # A restricted search proves nothing about other plans, except through known.
            return "FEASIBLE", local, bounds or dict(cost=known)
        return status, best, bounds

    def settled(self):
        """Move cost that no plan can avoid, whatever else it does."""
        forced = [v for v in self.m.vms if self.m.current[v] is not None and self.m.current[v] not in self.fits[v]]
        return sum(self.m.cost[v] for v in forced) if not any(v in self.m.removable for v in forced) else 0

    def roomy(self):
        """Hosts by how full their fullest resource is at the start, emptiest first."""
        load = {h: [0]*len(self.m.resources) for h in self.m.hosts}
        for v, h in self.m.current.items():
            if h in load:
                load[h] = [a+b for a, b in zip(load[h], self.demand[v])]
        return sorted(load, key=lambda h: (max((Fraction(a, c) for a, c in zip(load[h], self.capacity[h])
                                                if c), default=0), h))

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
        if m.retire:     # The cheapest hosts to empty, plus VMs already on offline hosts.
            leave = dict.fromkeys(m.hosts, 0)
            gone = 0
            for v, h in m.current.items():
                if h in leave:
                    leave[h] += m.cost[v]
                elif h is not None:
                    gone += m.cost[v]
            bound = max(bound, gone+sum(sorted(leave.values())[:m.retire]))
        bound = max(0, bound-self.spared())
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
    require(not (executable and m.pools), "executable does not support pools")
    result = dict(status="unknown", snapshot_sha256=digest(snapshot))
    cert = shortage(snapshot)
    if cert:
        return dict(result, status="infeasible", shortage=cert)
    if monotonic() >= deadline:
        return result
    search = Search(m, peak_scale)
    result.update(peak_scale=search.scale, peak_exact=search.exact)
    cuts, rejected, timeouts = list(_cuts), 0, 0
    while True:
        status, plan, bounds = search.run(cuts, deadline, workers)
        if plan and executable:
            try:
                steps, cut = _order(snapshot, plan)
            except TimeoutError:
                # New VMs can always be placed last, so only placed VMs decide the order.
                steps = None
                cut = {v: plan["assign"].get(v) for v in m.vms if m.current[v] is not None}
                timeouts += 1
            if steps is None:
                rejected += 1
                cuts.append(cut)
                continue
            plan["steps"] = steps
        break
    if timeouts:
        # A skipped plan may have had an order and beaten every later bound.
        result["order_timeouts"] = timeouts
        bounds = {}
        status = "FEASIBLE" if plan else "UNKNOWN"
    result["solver_status"] = status
    if rejected:
        result["rejected_without_order"] = rejected
    if plan:
        result.update(status="feasible", plan=plan, receipt=check(snapshot, plan), solver_bounds=bounds)
        if result["receipt"].get("unplaced"):
            result["blocked"] = blocked(snapshot, plan)
    elif rejected or _cuts:  # Plans exist, so no certificate can.
        if status == "INFEASIBLE":
            result["status"] = "infeasible_unverified"
            if rejected:
                result["reason"] = "no executable order"
    else:
        found = contradiction(snapshot)
        if found:
            result.update(status="infeasible", certificate=found)
        elif status == "INFEASIBLE":
            result["status"] = "infeasible_unverified"
    return result


def contradiction(snapshot):
    """A certificate that no plan exists, checked without CP-SAT, or None."""
    from .certify import certify
    from .packing import suggest, weighted
    found = certify(snapshot)
    if found["status"] == "infeasible":
        return found
    # Then ask how few hosts each restricted pool of VMs could use, smallest first.
    m = Model(snapshot)
    fixed = [v for v in m.vms if v not in m.optional and v not in m.removable]
    pools = {}
    for v in fixed:
        pools.setdefault(frozenset(m.allowed[v]), []).append(v)
    groups = [[v for p, vs in pools.items() if p <= pool for v in vs] for pool in pools]
    until = monotonic()+1
    for ids in sorted([*groups, fixed], key=len):
        if len(ids) < 2:
            continue         # certify() covers a single VM.
        if len(ids) > 512 or monotonic() >= until:
            break
        try:
            # The LP only proposes prices. weighted() checks them exactly.
            found = weighted(snapshot, suggest(snapshot, ids, budget=20_000, seconds=1), budget=100_000)
        except (ValueError, RuntimeError, TimeoutError):
            continue         # No usable prices, or too many combinations.
        if found["status"] == "infeasible":
            return found
    # Last, split cases over destinations. replay() turns the same search into a Lean proof.
    from .proof import numbers
    from .refute import script
    items = script(numbers(snapshot, m), budget=50_000, seconds=1)
    if items is None:
        return None
    return dict(schema=1, snapshot_sha256=digest(snapshot), status="infeasible",
                contradiction=dict(kind="case_split", steps=len(items)))


def propose_many(snapshot, limit=20, seconds=5, **options):
    """Yield distinct assignments, in objective order if optimal. seconds applies to each."""
    require(type(limit) is int and limit >= 0, "bad limit")
    cuts = []
    for _ in range(limit):
        result = propose(snapshot, seconds, _cuts=cuts, **options)
        if result["status"] != "feasible":
            return
        yield result
        assign = result["plan"]["assign"]
        cuts.append({v: assign.get(v) for v in snapshot["vms"]})


def _relative(model, terms):
    """Compare increases exactly if possible. Never lose the minimum-count search."""
    scale = 1
    for _, _, old in terms:
        scale = lcm(scale, old)
        if scale >= BIG:
            break
    if scale < BIG and sum(most*(scale//old) for _, most, old in terms) < BIG:
        return sum(var*(scale//old) for var, _, old in terms), "exact"
    sizes = []
    for var, most, old in terms:
        g = gcd(ROUNDED, old)
        den, num = old//g, ROUNDED//g
        high = ceil_div(most*num, den)
        if high*den >= BIG:
            return None, "skipped"
        sizes.append((var, num, den, high))
    if sum(t[3] for t in sizes) >= BIG:
        return None, "skipped"
    parts = []
    for var, num, den, high in sizes:
        part = model.new_int_var(0, high, "")
        model.add(part*den >= var*num)
        parts.append(part)
    return sum(parts), "millionths"


def explain(snapshot, seconds=5, *, workers=1):
    """Fewest limits to raise for required placements, then a relative-increase tie break.

    The returned plan passes check() on the snapshot with those limits raised.
    That this is the fewest is the solver's claim. Eligibility, apart pairs,
    retirement and forbidden assignments are never relaxed.
    """
    from ortools.sat.python import cp_model
    require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, "bad seconds")
    require(type(workers) is int and workers > 0, "bad workers")
    deadline = monotonic()+seconds
    m = Model(snapshot)
    search = Search(m, 1)
    options = {v: m.allowed[v]+[None]*(v in m.optional or v in m.removable) for v in m.vms}
    model, x, fixed, off, *_ = search.build(options, [], relax=True)
    slack = search.slack
    used, terms = {}, []
    for key, (var, most) in slack.items():
        used[key] = model.new_bool_var("")
        model.add(var <= most*used[key])
        model.add(var >= used[key])
        if key[0] == "capacity":
            old = search.capacity[key[1]][m.resources.index(key[2])]
        else:
            old = m.caps[key[1]] if key[0] == "service_cap" else m.max_moves
        terms.append((var, most, max(1, old)))
    result = dict(status="unknown", snapshot_sha256=digest(snapshot))
    best, fewest, refined, mode = None, False, False, "skipped"
    for phase in range(2):
        if phase == 0:
            goal = sum(used.values())
        else:
            goal, mode = _relative(model, terms)
            if goal is None:
                break
        model.minimize(goal)
        err = model.validate()
        if err and phase:
            mode = "skipped"
            break
        require(not err, err)
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = workers
        solver.parameters.max_time_in_seconds = max(0, deadline-monotonic())
        status = solver.solve(model)
        if status == cp_model.INFEASIBLE and phase == 0:
            return dict(result, status="infeasible_unverified",
                        reason="no plan even after relaxing the supported limits")
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            break
        best = solver
        if phase == 0:
            fewest = status == cp_model.OPTIMAL
            count = solver.value(goal)
            if not count:
                mode, refined = "exact", True
                break
            if not fewest:
                break
            model.add(goal == count)
        else:
            refined = status == cp_model.OPTIMAL
    if best is None:
        return result
    # A caller may reuse a capacity dict for multiple hosts. Copy each row
    # independently so changing one host cannot alter another host's limits.
    changes = []
    relaxed = dict(snapshot, hosts={h: dict(row) for h, row in snapshot["hosts"].items()})
    if "service_caps" in snapshot:
        relaxed["service_caps"] = dict(snapshot["service_caps"])
    for key, (var, _) in slack.items():
        more = best.value(var)
        if not more:
            continue
        if key[0] == "capacity":
            _, h, r = key
            increase = decimal(Fraction(more, search.unit[r]))
            relaxed["hosts"][h][r] = decimal(m.capacity[h][r]+Fraction(increase))
            changes.append(dict(limit="capacity", host=h, resource=r, increase=increase))
        elif key[0] == "service_cap":
            relaxed["service_caps"][key[1]] += more
            changes.append(dict(limit="service_cap", service=key[1], increase=more))
        else:
            relaxed["max_moves"] += more
            changes.append(dict(limit="max_moves", increase=more))
    assign = dict(fixed)
    assign.update({v: h for (v, h), var in x.items() if best.value(var)})
    plan = dict(assign={v: h for v, h in assign.items() if h is not None},
                retired=[h for h in off if best.value(off[h])])
    if m.pools:
        plan["removed"] = sorted(v for v in m.removable if assign[v] is None)
    receipt = check(relaxed, plan)
    result.update(status="relaxed" if changes else "feasible", raise_limits=changes,
                  fewest=fewest or not changes, relative_mode=mode, relative_optimal=refined,
                  plan=plan, receipt=receipt)
    if receipt.get("unplaced"):
        result["blocked"] = blocked(relaxed, plan)
    return result


def decimal(x):
    """An exact decimal string, rounded up in the ninth place if x has no short one."""
    d = x.denominator
    for p in (2, 5):
        while d % p == 0:
            d //= p
    places = 9
    if d == 1:
        places = 0
        while x.denominator and 10**places % x.denominator:
            places += 1
    n = ceil_div(x.numerator*10**places, x.denominator)
    whole, part = divmod(n, 10**places)
    return f"{whole}.{part:0{places}d}" if places and part else str(whole)
