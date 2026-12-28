"""Offline final-state placement. No solver or cluster access needed for check()."""
from fractions import Fraction
import hashlib
import json
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON key")
    return result


def read(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f, object_pairs_hook=unique)


def digest(obj):
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(raw.encode()).hexdigest()


def name(x):
    return isinstance(x, str) and bool(x.strip())


def names(xs, allowed):
    return (type(xs) is list and all(name(x) and x in allowed for x in xs)
            and len(xs) == len(set(xs)))


def number(x):
    require((type(x) is int and x >= 0) or
            (name(x) and re.fullmatch(r"[0-9]+(?:[.][0-9]+)?", x)),
            "use nonnegative integers or exact decimal strings")
    return Fraction(x)


def fields(obj, required, optional=()):
    require(type(obj) is dict and set(required) <= obj.keys() <= set(required) | set(optional),
            f"expected {required}, optional {optional}")


class Model:
    def __init__(self, snapshot):
        fields(snapshot, ["hosts", "vms"], ["service_caps", "apart", "offline", "retire",
                                           "existing_violations", "forbidden_assignments", "max_moves",
                                           "objective", "pools", "departure_credit"])
        self.snapshot = snapshot
        hosts, vms = snapshot["hosts"], snapshot["vms"]
        require(type(hosts) is dict and hosts and all(map(name, hosts)), "invalid hosts")
        require(type(vms) is dict and all(map(name, vms)), "invalid VMs")
        first = next(iter(hosts.values()))
        require(type(first) is dict and first and all(map(name, first)), "invalid resources")
        self.resources = sorted(first)

        def vector(row):
            fields(row, self.resources)
            return {r: number(row[r]) for r in self.resources}

        self.capacity = {h: vector(row) for h, row in hosts.items()}
        self.offline = snapshot.get("offline", [])
        require(names(self.offline, hosts), "invalid offline list")
        self.hosts = sorted(set(hosts) - set(self.offline))
        self.retire = snapshot.get("retire", 0)
        require(type(self.retire) is int and 0 <= self.retire <= len(self.hosts), "invalid retire")
        self.vms = sorted(vms)
        self.demand, self.current, self.service, self.allowed, self.cost = {}, {}, {}, {}, {}
        self.optional = {}     # VM -> priority
        for v, row in vms.items():
            fields(row, ["demand", "service"], ["current", "eligible", "move_cost", "optional", "priority"])
            self.demand[v] = vector(row["demand"])
            self.service[v] = row["service"]
            require(name(self.service[v]), "invalid service")
            src = row.get("current")
            require(src is None or (name(src) and src in hosts), "invalid current host")
            self.current[v] = src
            self.cost[v] = row.get("move_cost", 1)
            require(type(self.cost[v]) is int and self.cost[v] >= 0, "invalid move cost")
            optional, priority = row.get("optional", False), row.get("priority", 0)
            require(type(optional) is bool and type(priority) is int, "invalid optional or priority")
            require(optional or "priority" not in row, "priority needs optional")
            if optional:
                require(src is None, "only a new VM can be optional")
                self.optional[v] = priority
            eligible = row.get("eligible", list(hosts))
            require(names(eligible, hosts), "invalid eligible list")
            self.allowed[v] = sorted(set(eligible) & set(self.hosts))
        self.caps = snapshot.get("service_caps", {})
        require(type(self.caps) is dict and all(name(k) and type(n) is int and n >= 0
                for k, n in self.caps.items()), "invalid service caps")
        self.apart = snapshot.get("apart", [])
        require(type(self.apart) is list and all(names(pair, vms) and len(pair) == 2
                for pair in self.apart), "invalid apart pairs")
        self.max_moves = snapshot.get("max_moves")
        require(self.max_moves is None or (type(self.max_moves) is int and self.max_moves >= 0),
                "invalid max_moves")
        self.forbidden = snapshot.get("forbidden_assignments", [])
        require(type(self.forbidden) is list and all(
                type(row) is dict and row and all(v in vms and name(h) and h in hosts
                for v, h in row.items()) for row in self.forbidden), "invalid forbidden assignments")
        goal = snapshot.get("objective", {})
        fields(goal, [], ["peak_resources", "peak_over"])
        self.peak_resources = goal.get("peak_resources", self.resources)
        require(names(self.peak_resources, self.resources) and self.peak_resources, "invalid peak_resources")
        over = goal.get("peak_over", "all_hosts")
        require(over in ("all_hosts", "changed_hosts"), "invalid peak_over")
        self.changed_only = over == "changed_hosts"
        policy = snapshot.get("existing_violations", "forbid")
        require(policy in ("forbid", "no_worse"), "invalid existing_violations")
        self.no_worse = policy == "no_worse"
        self.share(snapshot.get("pools", {}))
        credit = snapshot.get("departure_credit", {})
        require(type(credit) is dict and all(r in self.resources and type(n) is int and n in (0, 1)
                for r, n in credit.items()), "invalid departure_credit")
        # Resources whose measured load stays on a host after a VM leaves it.
        self.sticky = {r for r, n in credit.items() if n == 0}
        require(not (self.sticky and self.pools), "pools need departure credit")
        self.excuse()

    def share(self, pools):
        """Give each member of a shrinking pool the demand it has once the others leave."""
        require(type(pools) is dict and all(map(name, pools)), "invalid pools")
        self.before = dict(self.demand)
        self.pools = {}     # service -> (number to remove, placed members)
        for service, row in pools.items():
            fields(row, ["remove"], ["redistribute"])
            k = row["remove"]
            require(row.get("redistribute", "equal") == "equal", "only equal redistribution is supported")
            members = [v for v in self.vms if self.service[v] == service]
            placed = [v for v in members if self.current[v] is not None]
            require(type(k) is int and 0 < k <= len(placed) and k < len(members), "invalid pool removal")
            require(not any(v in self.optional for v in members), "a pool member cannot be optional")
            self.pools[service] = (k, placed)
            total = {r: sum(self.demand[v][r] for v in members) for r in self.resources}
            for v in members:
                self.demand[v] = {r: x/(len(members)-k) for r, x in total.items()}
        self.removable = {v for _, placed in self.pools.values() for v in placed}

    def excuse(self):
        """Starting loads, and the limits a final state must meet under the violation policy."""
        self.start = {h: dict.fromkeys(self.resources, Fraction(0)) for h in self.hosts}
        self.count = {}
        for v, h in self.current.items():
            if h in self.start:
                k = (h, self.service[v])
                self.count[k] = self.count.get(k, 0) + 1
                for r, x in self.before[v].items():
                    self.start[h][r] += x
        self.limit = {h: dict(self.capacity[h]) for h in self.hosts}
        self.over, self.over_service, self.together = set(), set(), set()
        if not self.no_worse:
            return
        for h in self.hosts:
            for r in self.resources:
                if self.start[h][r] > self.capacity[h][r]:
                    self.over.add((h, r))
                    # Positive utilization at zero capacity has no finite ratio.
                    # Track the violation, but require it to be cleared.
                    if self.capacity[h][r]:
                        self.limit[h][r] = self.start[h][r]
        self.over_service = {(h, s) for (h, s), n in self.count.items() if n > self.caps.get(s, n)}
        # A pair that already shares a host may stay there, but not meet elsewhere.
        self.together = {(a, b, self.current[a]) for a, b in self.apart
                         if self.current[a] in self.start and self.current[a] == self.current[b]}
        for v, hosts in self.allowed.items():
            self.allowed[v] = [h for h in hosts if h == self.current[v] or not (
                (h, self.service[v]) in self.over_service or
                any(x and (h, r) in self.over for r, x in self.demand[v].items()))]

    def slots(self, h, service):
        """Most VMs of a capped service that may end on this host."""
        return self.count[h, service] if (h, service) in self.over_service else self.caps[service]

    def conflict(self, a, b, h):
        return (a, b, h) not in self.together


def changed(m, assign, loads=None):
    """Hosts that gain or lose a VM, or hold a pool member whose demand changes."""
    result = {h for v, h in assign.items() if h != m.current[v] or m.demand[v] != m.before[v]}
    result |= {h for v, h in m.current.items() if h != assign.get(v)}
    if loads is not None:
        # A detour can leave measured load behind with no final change of VMs.
        result.update(h for h in loads if any(loads[h][r] != m.start[h][r] for r in m.sticky))
    return sorted(result & set(m.hosts))


def check(snapshot, plan):
    m = Model(snapshot)
    fields(plan, ["assign", "retired"], ["steps"] + ["removed"]*bool(m.pools))
    a, retired = plan["assign"], plan["retired"]
    removed = plan.get("removed", [])
    require(names(removed, m.removable) and all(
            sum(v in placed for v in removed) == k for k, placed in m.pools.values()), "wrong removed VMs")
    require(names(retired, m.hosts) and len(retired) == m.retire, "wrong retired hosts")
    fields(a, [v for v in m.vms if v not in m.optional and v not in removed],
           [v for v in m.optional])
    loads = {h: dict.fromkeys(m.resources, Fraction(0)) for h in m.hosts}
    for h in m.hosts:
        for r in m.sticky if h not in retired else ():
            loads[h][r] = m.start[h][r]
            require(loads[h][r] <= m.limit[h][r], f"{h}: {r} capacity")
    counts = {}
    moves = cost = 0
    for v in sorted(a):
        h = a[v]
        require(h in m.allowed[v] and h not in retired, f"{v}: forbidden destination")
        if m.current[v] not in (None, h):
            moves += 1
            cost += m.cost[v]
        service = m.service[v]
        k = (h, service)
        counts[k] = counts.get(k, 0) + 1
        require(service not in m.caps or counts[k] <= m.slots(h, service), f"{h}: {service} cap")
        for r, x in m.demand[v].items():
            if r in m.sticky and m.current[v] == h:
                continue     # Already in the starting load.
            loads[h][r] += x
            require(loads[h][r] <= m.limit[h][r], f"{h}: {r} capacity")
    for v, u in m.apart:
        require(v not in a or u not in a or a[v] != a[u] or not m.conflict(v, u, a[v]), f"{v} and {u} must be apart")
    for row in m.forbidden:
        require(any(a.get(v) != h for v, h in row.items()), "forbidden assignment")
    require(m.max_moves is None or moves <= m.max_moves, "too many moves")
    if "steps" in plan:
        end, moved, spent = _run_steps(m, plan["steps"], retired)
        require(end.at == a, "steps do not reach the assignment")
        for h in loads:
            if h not in retired:
                for r in m.sticky:
                    loads[h][r] = end.load[h][r]

    def highest(hosts, resources):
        return max((loads[h][r] / m.capacity[h][r] for h in hosts for r in resources
                    if m.capacity[h][r]), default=Fraction(0))
    peak = highest(changed(m, a, loads) if m.changed_only else loads, m.peak_resources)
    result = dict(schema=1, status="feasible", snapshot_sha256=digest(snapshot),
                plan_sha256=digest(plan), moves=moves, peak=str(peak),
                loads={h: {r: str(x) for r, x in row.items()} for h, row in loads.items()})
    if any("move_cost" in row for row in snapshot["vms"].values()):
        result["cost"] = cost
    if "objective" in snapshot:
        result["overall_peak"] = str(highest(loads, m.resources))
    if m.optional:
        result["unplaced"] = [v for v in sorted(m.optional, key=lambda v: (-m.optional[v], v)) if v not in a]
    if m.pools:
        result["removed"] = sorted(removed)
    if m.no_worse:
        result["existing_violations"] = (
            [dict(host=h, resource=r, limit=str(m.capacity[h][r]), start=str(m.start[h][r]),
                  end=str(loads[h][r])) for h, r in sorted(m.over)] +
            [dict(host=h, service=s, limit=m.caps[s], start=m.count[h, s], end=counts.get((h, s), 0))
             for h, s in sorted(m.over_service)] +
            [dict(host=h, apart=[v, u], end=a.get(v) == a.get(u) == h) for v, u, h in sorted(m.together)])
    if "steps" in plan:
        result.update(steps=len(plan["steps"]), sequence_moves=moved, sequence_cost=spent)
    return result


class State:
    """Live placement during a plan. A destination must hold a VM before its source frees it."""
    def __init__(self, m, retired=()):
        self.m, self.retired = m, set(retired)
        self.at = {v: h for v, h in m.current.items() if h is not None}
        self.on = {h: set() for h in m.hosts}
        for v, h in self.at.items():
            if h in self.on:
                self.on[h].add(v)
        self.load = {h: dict(row) for h, row in m.start.items()}

    def problem(self, v, h, leaving=None):
        """Why v cannot arrive at h, or None. leaving names a VM swapped out at the same time."""
        m = self.m
        if h not in m.allowed[v] or h in self.retired:
            return "forbidden destination"
        # Grandfathering permits staying put. A VM returning after a detour
        # is an arrival even at its original host.
        others = self.on[h] - {leaving}
        for r, x in m.demand[v].items():
            load = self.load[h][r] - (m.demand[leaving][r] if leaving and r not in m.sticky else 0)
            if x and ((h, r) in m.over or load + x > m.capacity[h][r]):
                return f"{r} capacity"
        s = m.service[v]
        if (h, s) in m.over_service or (s in m.caps and sum(m.service[u] == s for u in others) >= m.caps[s]):
            return f"{s} cap"
        for a, b in m.apart:
            u = b if v == a else a if v == b else None
            if u in others:
                return f"{u} must be apart"
        return None

    def put(self, v, h):
        src = self.at.get(v)
        if src in self.on:
            self.on[src].remove(v)
            for r, x in self.m.demand[v].items():
                if r not in self.m.sticky:
                    self.load[src][r] -= x
        self.at[v] = h
        if h in self.on:
            self.on[h].add(v)
            for r, x in self.m.demand[v].items():
                self.load[h][r] += x

    def undo(self, v, h):
        """Reverse put(v, ...), returning v to h."""
        dest = self.at[v]
        self.put(v, h)
        for r in self.m.sticky:
            self.load[dest][r] -= self.m.demand[v][r]
            if h in self.on:
                self.load[h][r] -= self.m.demand[v][r]


def run_steps(m, steps, retired=()):
    """Apply steps in order, testing every limit at each arrival. Return the final assignment."""
    return _run_steps(m, steps, retired)[0].at


def _run_steps(m, steps, retired):
    """Count each migration, including detours and both legs of a swap."""
    require(type(steps) is list, "invalid steps")
    require(not m.pools, "steps do not support pools")
    state, moves, cost = State(m, retired), 0, 0
    for n, step in enumerate(steps, 1):
        require(type(step) is dict, f"step {n}: invalid")
        if "swap" in step:
            fields(step, ["swap"])
            require(names(step["swap"], m.vms) and len(step["swap"]) == 2, f"step {n}: invalid swap")
            v, u = step["swap"]
            a, b = state.at.get(v), state.at.get(u)
            require(a is not None and b is not None and a != b, f"step {n}: invalid swap")
            arrivals = [(v, b, u), (u, a, v)]
        else:
            fields(step, ["vm", "to"])
            v, h = step["vm"], step["to"]
            require(name(v) and v in m.demand and name(h) and state.at.get(v) != h, f"step {n}: invalid move")
            arrivals = [(v, h, None)]
        for v, h, leaving in arrivals:
            why = state.problem(v, h, leaving)
            require(why is None, f"step {n}: {v} to {h}: {why}")
            if v in state.at:
                moves += 1
                cost += m.cost[v]
        for v, h, _ in arrivals:
            state.put(v, h)
    require(m.max_moves is None or moves <= m.max_moves, "too many moves")
    return state, moves, cost


def check_sequence(snapshot, steps, retired=()):
    """Check every intermediate state as well as the final one. Return the final receipt."""
    m = Model(snapshot)
    require(not isinstance(retired, (str, bytes, dict)), "wrong retired hosts")
    try:
        retired = list(retired)
    except TypeError:
        raise ValueError("wrong retired hosts") from None
    require(names(retired, m.hosts), "wrong retired hosts")
    end = run_steps(m, steps, retired)
    return check(snapshot, dict(assign=end, retired=retired, steps=steps))


def order(snapshot, plan, budget=20_000):
    """Find an order that moves each VM once, straight to its destination.

    Return steps, or None when no such order exists. Swaps and detours through
    a third host are not tried. Raises TimeoutError past the search budget.
    """
    return _order(snapshot, plan, budget)[0]


def _order(snapshot, plan, budget=20_000):
    """Return (steps, None), or (None, assignments that rule out any direct order).

    The second value covers every VM that starts on a host of the blocked group.
    Another plan that sends them to the same places can only add arrivals there,
    so it has no direct order either.
    """
    check(snapshot, {k: v for k, v in plan.items() if k != "steps"})
    m, a = Model(snapshot), plan["assign"]
    require(not m.pools, "steps do not support pools")
    state = State(m, plan["retired"])
    # Placements and departures from offline hosts free nothing, so they can
    # always go last: by then each host holds a subset of its checked final load.
    last = [v for v in m.vms if v in a and m.current[v] not in state.on]
    steps, dead = [], set()

    def components():
        # A move changes only its two endpoints. Disjoint host components
        # therefore admit a joint order iff each admits its own order.
        incident = {}
        for v, dst in a.items():
            src = m.current[v]
            if src in state.on and src != dst:
                incident.setdefault(src, []).append(v)
                incident.setdefault(dst, []).append(v)
        for h in m.hosts:
            if h not in incident:
                continue
            group, todo = set(), [h]
            while todo:
                here = todo.pop()
                for v in incident.pop(here, ()):
                    group.add(v)
                    todo.append(a[v] if m.current[v] == here else m.current[v])
            yield group

    def move(v):
        state.put(v, a[v])
        pending.remove(v)
        steps.append(v)

    def undo(n):
        while len(steps) > n:
            v = steps.pop()
            state.undo(v, m.current[v])
            pending.add(v)

    def go():
        nonlocal budget
        n = len(steps)
        while True:     # Arrivals at a host with nothing left to depart are always safe.
            sources = {m.current[v] for v in pending}
            safe = [v for v in sorted(pending) if a[v] not in sources]
            if not safe:
                break
            for v in safe:
                move(v)
        if not pending:
            return True
        key = frozenset(pending)
        if key not in dead:
            for v in sorted(pending):
                if state.problem(v, a[v]) is None:
                    budget -= 1
                    if budget < 0:
                        raise TimeoutError("order search budget exhausted")
                    k = len(steps)
                    move(v)
                    if go():
                        return True
                    undo(k)
            dead.add(key)
        undo(n)
        return False

    try:
        for pending in sorted(components(), key=len):     # Small groups settle quickly.
            dead.clear()
            touched = {m.current[v] for v in pending} | {a[v] for v in pending}
            if not go():
                return None, {v: a.get(v) for v in m.vms if m.current[v] in touched}
    except RecursionError:
        raise TimeoutError("order search too deep") from None
    result = [dict(vm=v, to=a[v]) for v in steps+last]
    require(run_steps(m, result, plan["retired"]) == a, "internal order error")
    return result, None


def blocked(snapshot, plan):
    """Check one extra arrival against the plan as it stands, without moving other VMs."""
    m = Model(snapshot)
    state = State(m, plan["retired"])
    state.at, state.on = {}, {h: set() for h in m.hosts}
    for v, h in plan["assign"].items():
        state.put(v, h)
    state.load = {h: {r: Fraction(x) for r, x in row.items()}
                  for h, row in check(snapshot, plan)["loads"].items()}

    def reason(v, h):
        if h in m.offline:
            return "offline"
        if h in state.retired:
            return "retired"
        if h not in m.allowed[v]:
            return "existing violation (no_worse)"
        problem = state.problem(v, h)
        if problem:
            return problem
        for row in m.forbidden:
            if row.get(v) == h and all(u == v or state.at.get(u) == dst for u, dst in row.items()):
                return "forbidden assignment"
        # Alternatives and time-limited searches can leave a VM out even when it fits.
        return "fits this plan"

    return {v: {h: reason(v, h) for h in sorted(snapshot["vms"][v].get("eligible", m.capacity))}
            for v in m.optional if v not in plan["assign"]}
