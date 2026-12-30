"""Offline final-state placement. No solver or cluster access needed for check()."""
from fractions import Fraction
from itertools import combinations
from random import Random
from time import monotonic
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
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, default=str)
    return hashlib.sha256(raw.encode()).hexdigest()


def name(x):
    return isinstance(x, str) and bool(x.strip())


def names(xs, allowed):
    return (type(xs) is list and all(name(x) and x in allowed for x in xs)
            and len(xs) == len(set(xs)))


class BadNumber(ValueError):
    """An amount that is negative, not exact or not a number."""


def readable(x):
    return type(x) is int and x >= 0 or name(x) and re.fullmatch(r"[0-9]+(?:[.][0-9]+)?", x)


def number(x, *where):
    """The exact amount. `where` says what it is, from the outside in, for the message if it is none."""
    if type(x) is Fraction:     # Not from JSON, but from the snapshots that failures.py makes.
        return x
    if not readable(x):
        raise BadNumber("".join(f"{k}: " for k in where)+f"{repr(x)[:60]} is not allowed, use nonnegative integers or exact decimal strings")
    return Fraction(x)


def fields(obj, required, optional=(), where=""):
    require(type(obj) is dict and set(required) <= obj.keys() <= set(required) | set(optional),
            f"{where}expected {required}, optional {optional}")


class Model:
    def __init__(self, snapshot):
        fields(snapshot, ["hosts", "vms"], ["service_caps", "apart", "offline", "retire",
                                           "existing_violations", "forbidden_assignments", "max_moves",
                                           "objective", "pools", "departure_credit",
                                           "max_moves_by_service", "soft_limits", "hard_limits",
                                           "domains", "domain_caps", "end_limits", "arrival_limits", "targets", "existing_end_violations", "end_rules",
                                           "host_failure"])
        self.snapshot = snapshot
        hosts, vms = snapshot["hosts"], snapshot["vms"]
        require(type(hosts) is dict and hosts and all(map(name, hosts)), "invalid hosts")
        require(type(vms) is dict and all(map(name, vms)), "invalid VMs")
        first = next(iter(hosts.values()))
        require(type(first) is dict and first and all(map(name, first)), "invalid resources")
        self.resources = sorted(first)

        def vector(row, *where):
            fields(row, self.resources, where=": ".join(where)+": ")
            return {r: number(row[r], *where, r) for r in self.resources}

        self.capacity = {h: vector(row, "hosts", h) for h, row in hosts.items()}
        self.offline = snapshot.get("offline", [])
        require(names(self.offline, hosts), "invalid offline list")
        self.hosts = sorted(set(hosts) - set(self.offline))
        self.retire = snapshot.get("retire", 0)
        require(type(self.retire) is int and 0 <= self.retire <= len(self.hosts), "invalid retire")
        self.vms = sorted(vms)
        self.demand, self.current, self.service, self.allowed, self.cost = {}, {}, {}, {}, {}
        self.optional = {}     # VM -> priority
        for v, row in vms.items():
            fields(row, ["demand", "service"], ["current", "eligible", "move_cost", "optional", "priority"], f"vms: {v}: ")
            self.demand[v] = vector(row["demand"], "vms", v, "demand")
            self.service[v] = row["service"]
            require(name(self.service[v]), f"vms: {v}: invalid service")
            src = row.get("current")
            require(src is None or (name(src) and src in hosts), f"vms: {v}: invalid current host")
            self.current[v] = src
            self.cost[v] = row.get("move_cost", 1)
            require(type(self.cost[v]) is int and self.cost[v] >= 0, f"vms: {v}: invalid move cost")
            optional, priority = row.get("optional", False), row.get("priority", 0)
            require(type(optional) is bool and type(priority) is int, f"vms: {v}: invalid optional or priority")
            require(optional or "priority" not in row, f"vms: {v}: priority needs optional")
            if optional:
                require(src is None, f"vms: {v}: only a new VM can be optional")
                self.optional[v] = priority
            eligible = row.get("eligible", list(hosts))
            require(names(eligible, hosts), f"vms: {v}: invalid eligible list")
            self.allowed[v] = sorted(set(eligible) & set(self.hosts))
        self.caps = snapshot.get("service_caps", {})
        require(type(self.caps) is dict and all(name(k) and type(n) is int and n >= 0
                for k, n in self.caps.items()), "invalid service caps")
        self.spread(snapshot.get("domains", {}), snapshot.get("domain_caps", {}))
        self.apart = snapshot.get("apart", [])
        require(type(self.apart) is list and all(names(pair, vms) and len(pair) == 2
                for pair in self.apart), "invalid apart pairs")
        self.max_moves = snapshot.get("max_moves")
        require(self.max_moves is None or (type(self.max_moves) is int and self.max_moves >= 0),
                "invalid max_moves")
        self.move_caps = snapshot.get("max_moves_by_service", {})
        require(type(self.move_caps) is dict and all(name(k) and type(n) is int and n >= 0
                for k, n in self.move_caps.items()), "invalid max_moves_by_service")
        self.soft = {}      # host -> resource -> limit that only some moves may exceed
        soft = snapshot.get("soft_limits", {})
        require(type(soft) is dict, "invalid soft_limits")
        for h, row in soft.items():
            require(h in hosts and type(row) is dict and set(row) <= set(self.resources), "invalid soft_limits")
            self.soft[h] = {r: number(x, "soft_limits", h, r) for r, x in row.items()}
        # A lower hard ceiling can apply to the soft-limit exception without
        # changing the capacity used to compare utilization across hosts.
        self.hard = {}
        hard = snapshot.get("hard_limits", {})
        require(type(hard) is dict, "invalid hard_limits")
        for h, row in hard.items():
            require(h in self.soft and type(row) is dict and set(row) <= set(self.soft[h]),
                    "hard_limits need corresponding soft_limits")
            self.hard[h] = {r: number(x, "hard_limits", h, r) for r, x in row.items()}
            require(all(self.soft[h][r] <= x <= self.capacity[h][r] for r, x in self.hard[h].items()),
                    "hard_limits must lie between soft limits and capacity")
        # The most a host may carry once the plan is done. Steps may go over it.
        self.ends = self.asked_ends = self.table("end_limits")
        # Hosts that should meet their end limits if they can. As many as possible do. The others end no worse than they start.
        self.targets = snapshot.get("targets", [])
        require(names(self.targets, hosts), "invalid targets")
        self.targets = [h for h in self.targets if h in self.hosts]
        policy = snapshot.get("existing_end_violations", "forbid")
        require(policy in ("forbid", "no_worse"), "invalid existing_end_violations")
        self.ends_no_worse = policy == "no_worse"
        self.rules = snapshot.get("end_rules", [])      # Those of end_percentiles. Only at_steps() makes them.
        require(type(self.rules) is list and all(type(x).__name__ == "Rule" for x in self.rules), "invalid end_rules")
        require(not self.targets or not (self.optional or self.retire or snapshot.get("pools") or self.soft), "targets support no optional VMs, retire, pools or soft_limits")
        require(not self.rules or not (self.retire or snapshot.get("pools") or self.soft), "end_percentiles support no retire, pools or soft_limits")
        # The most a host may carry right after a VM moved to it. New VMs may fill the rest.
        self.brim = self.table("arrival_limits")
        self.forbidden = snapshot.get("forbidden_assignments", [])
        require(type(self.forbidden) is list and all(
                type(row) is dict and row and all(v in vms and name(h) and h in hosts
                for v, h in row.items()) for row in self.forbidden), "invalid forbidden assignments")
        goal = snapshot.get("objective", {})
        fields(goal, [], ["peak_resources", "peak_over", "balance", "min_gain"])
        self.peak_resources = goal.get("peak_resources", self.resources)
        require(names(self.peak_resources, self.resources) and self.peak_resources, "invalid peak_resources")
        over = goal.get("peak_over", "all_hosts")
        require(over in ("all_hosts", "changed_hosts"), "invalid peak_over")
        self.changed_only = over == "changed_hosts"
        self.balance, self.min_gain = {}, Fraction(0)
        require(("balance" in goal) == ("min_gain" in goal), "balance needs min_gain, the gain that one move has to be worth, and the other way around")
        if "balance" in goal:
            from .balance import read_aims
            self.balance, self.min_gain = read_aims(goal["balance"], self.resources), number(goal["min_gain"], "objective", "min_gain")
            require(not snapshot.get("pools"), "balance does not support pools")
            require(not snapshot.get("retire") or not any(aim.guest for aim in self.balance.values()), "a guest does not support retire")
            require(not self.changed_only, "balance counts every host, so it does not support peak_over changed_hosts")
        policy = snapshot.get("existing_violations", "forbid")
        require(policy in ("forbid", "no_worse"), "invalid existing_violations")
        self.no_worse = policy == "no_worse"
        self.share(snapshot.get("pools", {}))
        credit = snapshot.get("departure_credit", {})
        require(type(credit) is dict and all(r in self.resources and number(n, "departure_credit", r) <= 1
                for r, n in credit.items()), "invalid departure_credit")
        # The share of a VM's measured load that stays on a host after it leaves.
        self.keep = {r: 1-number(credit.get(r, 1)) for r in self.resources}
        self.sticky = {r for r, k in self.keep.items() if k}
        require(not (self.sticky and self.pools), "pools need departure credit")
        self.excuse()
        self.failure = None
        if "host_failure" in snapshot:
            from .failures import Reaction
            self.failure = Reaction(self, snapshot["host_failure"])

    def table(self, key):
        """Amounts by online host and resource."""
        rows = self.snapshot.get(key, {})
        require(type(rows) is dict and all(h in self.capacity and type(row) is dict and set(row) <= set(self.resources)
                                           for h, row in rows.items()), f"invalid {key}")
        return {h: {r: number(x, key, h, r) for r, x in row.items()} for h, row in rows.items() if h in self.hosts}

    def spread(self, domains, caps):
        """Failure domains such as racks, and the most VMs of a service that each may hold.

        zones maps a service to its [(kind, {online host: domain}, cap)]. A VM
        on an offline host counts toward no domain.
        """
        hosts = self.capacity
        require(type(domains) is dict and all(
                name(k) and type(row) is dict and row.keys() == hosts.keys() and all(map(name, row.values()))
                for k, row in domains.items()), "domains need a name for every host")
        require(type(caps) is dict and all(
                k in domains and type(row) is dict and all(name(s) and type(n) is int and n >= 0 for s, n in row.items())
                for k, row in caps.items()), "invalid domain_caps")
        self.zones = {}
        for k in sorted(caps):
            where = {h: domains[k][h] for h in self.hosts}
            for s, n in caps[k].items():
                self.zones.setdefault(s, []).append((k, where, n))
        self.members = {}       # Only of services with a domain cap.
        for v in self.vms:
            if self.service[v] in self.zones:
                self.members.setdefault(self.service[v], []).append(v)

    def crowd(self, s, where, at):
        """The VMs of service s in each domain when VM v is on at.get(v)."""
        found = {}
        for v in self.members.get(s, ()):
            if at.get(v) in where:
                found.setdefault(where[at[v]], []).append(v)
        return found

    def crossings(self, v, src, dst):
        """The (kind, domain, service, cap, hosts) that v leaves and enters by going from src to dst."""
        s, left, entered = self.service[v], [], []
        for k, where, n in self.zones.get(s, ()):
            a, b = where.get(src), where.get(dst)
            if a != b:
                if a is not None:
                    left.append((k, a, s, n, where))
                if b is not None:
                    entered.append((k, b, s, n, where))
        return left, entered

    def share(self, pools):
        """Give each member of a shrinking pool the demand it has once the others leave.

        A proportional split depends on who leaves. For it, demand is only a lower
        bound, and split() gives the exact figures once the removed VMs are known.
        """
        require(type(pools) is dict and all(map(name, pools)), "invalid pools")
        self.before = dict(self.demand)
        self.pools = {}     # service -> (number to remove, placed members)
        self.splits = {}    # service -> ways to share the load, all of which must fit
        for service, row in pools.items():
            fields(row, ["remove"], ["redistribute"])
            k = row["remove"]
            ways = row.get("redistribute", "equal")
            ways = [ways] if type(ways) is str else ways
            require(names(ways, ("equal", "proportional")) and ways, "redistribute is equal, proportional or a list of both")
            members = [v for v in self.vms if self.service[v] == service]
            placed = [v for v in members if self.current[v] is not None]
            require(type(k) is int and 0 < k <= len(placed) and k < len(members), "invalid pool removal")
            require(not any(v in self.optional for v in members), "a pool member cannot be optional")
            self.pools[service], self.splits[service] = (k, placed), ways
            total = {r: sum(self.demand[v][r] for v in members) for r in self.resources}
            for v in members if "equal" in ways else ():
                self.demand[v] = {r: x/(len(members)-k) for r, x in total.items()}
        self.removable = {v for _, placed in self.pools.values() for v in placed}

    @property
    def proportional(self):
        return [s for s, ways in self.splits.items() if "proportional" in ways]

    def shares(self, service, removed):
        """Demand of each survivor if it takes load in proportion to its own, or None if none carries any."""
        members = [v for v in self.vms if self.service[v] == service]
        left = [v for v in members if v not in removed]
        rows = {v: {} for v in left}
        for r in self.resources:
            total, kept = (sum(self.before[v][r] for v in vs) for vs in (members, left))
            if total and not kept:
                return None
            for v in left:
                rows[v][r] = self.before[v][r]*total/kept if kept else Fraction(0)
        return rows

    def overrides(self, removed, *, skip_invalid=False):
        """Sparse changes to the base demand for each required redistribution."""
        rows = {s: self.shares(s, removed) for s in self.proportional}
        for s, row in rows.items():
            if row is None and skip_invalid:
                return []
            require(row is not None, f"no survivor of {s} carries load to share by")
        ways = [w for w in ("equal", "proportional") if any(w in own for own in self.splits.values())]
        tables = []
        for way in ways or ["equal"]:
            demand = {}
            for s in rows:      # A pool with only one way uses it in both tables.
                if way == "proportional" or "equal" not in self.splits[s]:
                    demand.update(rows[s])
            tables.append((way, demand))
        return tables

    def split(self, removed):
        """Exact demand tables, one per way of sharing. Every one must fit."""
        return [(way, self.demand | changes) for way, changes in self.overrides(removed)]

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
        self.over, self.over_service, self.together, self.over_zone = set(), set(), set(), {}
        self.reach = dict(self.allowed)     # Destinations if exceeded limits could be raised.
        if self.no_worse:
            self.tolerate()
        self.policy = {h: dict(row) for h, row in self.limit.items()}   # Without end limits.
        self.ends = {h: {r: max(x, self.start[h][r]) if self.excused(h) else x for r, x in row.items()} for h, row in self.ends.items()}
        for h, row in self.ends.items():
            for r, x in row.items():
                self.limit[h][r] = min(self.limit[h][r], x)

    def tolerate(self):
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
        # A domain that starts over its cap takes none in from outside.
        self.over_zone = {(k, z, s): vs for s, rows in self.zones.items() for k, where, n in rows
                          for z, vs in self.crowd(s, where, self.current).items() if len(vs) > n}
        if self.over_zone:
            for v in (v for vs in self.members.values() for v in vs):
                self.allowed[v] = [h for h in self.allowed[v] if not any(
                    zone[:3] in self.over_zone for zone in self.crossings(v, self.current[v], h)[1])]
            self.reach = dict(self.allowed)
        for v, hosts in self.allowed.items():
            self.allowed[v] = [h for h in hosts if h == self.current[v] or not (
                (h, self.service[v]) in self.over_service or
                any(x and (h, r) in self.over for r, x in self.demand[v].items()))]

    def excused(self, h):
        """Whether h may stay over an end limit that it starts over, if it gets no worse."""
        return self.ends_no_worse or h in self.targets

    def moved(self, assign):
        return [(v, self.current[v], h) for v, h in assign.items() if h != self.current[v]]

    def unmet(self, assign, loads=None):
        """The targets that this plan does not meet."""
        if not self.targets:
            return []
        moved, out = self.moved(assign), []
        if loads is None:
            loads = {h: dict(self.start[h]) for h in self.targets}
            for v, src, dst in moved:
                for h, sign in (src, -1), (dst, 1):
                    for r, x in self.demand[v].items() if h in loads else ():
                        loads[h][r] += x if sign > 0 else -x*(1-self.keep[r])
        for h in self.targets:
            if any(loads[h][r] > x for r, x in self.asked_ends.get(h, {}).items()) or any(
                    x.host == h and x.over(x.loads(moved), x.limit) > x.most for x in self.rules):
                out.append(h)
        return out

    def slots(self, h, service):
        """Most VMs of a capped service that may end on this host."""
        return self.count[h, service] if (h, service) in self.over_service else self.caps[service]

    def conflict(self, a, b, h):
        return (a, b, h) not in self.together


def changed(m, assign, loads=None, demand=None):
    """Hosts that gain or lose a VM, or hold a pool member whose demand changes."""
    demand = demand or m.demand
    result = {h for v, h in assign.items() if h != m.current[v] or demand[v] != m.before[v]}
    result |= {h for v, h in m.current.items() if h != assign.get(v)}
    if loads is not None:
        # A detour can leave measured load behind with no final change of VMs.
        result.update(h for h in loads if any(loads[h][r] != m.start[h][r] for r in m.sticky))
    return sorted(result & set(m.hosts))


def check(snapshot, plan):
    m = Model(snapshot)
    fields(plan, ["assign", "retired"], ["steps"] + ["removed"]*bool(m.pools) + ["recovery"]*bool(m.failure))
    a, retired = plan["assign"], plan["retired"]
    removed = plan.get("removed", [])
    require(names(removed, m.removable) and all(
            sum(v in placed for v in removed) == k for k, placed in m.pools.values()), "wrong removed VMs")
    require(names(retired, m.hosts) and len(retired) == m.retire, "wrong retired hosts")
    fields(a, [v for v in m.vms if v not in m.optional and v not in removed],
           [v for v in m.optional])
    tables, demands = {}, dict(m.split(set(removed)))
    for way, demand in demands.items():
        loads = tables[way] = {h: {r: m.start[h][r]*m.keep[r] if h not in retired else Fraction(0)
                                   for r in m.resources} for h in m.hosts}
        for v, h in a.items():
            for r, x in demand[v].items() if h in loads else ():
                # A resident's kept share is already in the starting load.
                loads[h][r] += x*(1-m.keep[r]) if m.current[v] == h else x
    counts = {}
    moves = cost = 0
    by_service = {}
    for v in sorted(a):
        h = a[v]
        require(h in m.allowed[v] and h not in retired, f"{v}: forbidden destination")
        if m.current[v] not in (None, h):
            moves += 1
            cost += m.cost[v]
            by_service[m.service[v]] = by_service.get(m.service[v], 0)+1
        service = m.service[v]
        k = (h, service)
        counts[k] = counts.get(k, 0) + 1
        require(service not in m.caps or counts[k] <= m.slots(h, service), f"{h}: {service} cap")
    crowds = {}
    for s, rows in m.zones.items():
        for k, where, n in rows:
            for z, vs in m.crowd(s, where, a).items():
                crowds[k, z, s] = len(vs)
                old = m.over_zone.get((k, z, s))
                require(set(vs) <= set(old) if old else len(vs) <= n, f"{k} {z}: {s} cap")
    for way, loads in tables.items():
        for h, row in loads.items():
            for r, x in row.items():
                require(x <= m.policy[h][r], f"{h}: {r} capacity" + f" with {way} shares"*bool(m.proportional))
                require(x <= m.limit[h][r], f"{h}: {r} end limit" + f" with {way} shares"*bool(m.proportional))
    loads = tables[min(tables)]
    gone = m.moved(a) if m.rules else []
    for x in m.rules:
        n = x.over(x.loads(gone), x.raised if m.excused(x.host) else x.limit)
        require(n <= x.most, f"{x.host}: {x.resource} end percentile: {n} time steps over the limit, {x.most} may be")
    for v, u in m.apart:
        require(v not in a or u not in a or a[v] != a[u] or not m.conflict(v, u, a[v]), f"{v} and {u} must be apart")
    for row in m.forbidden:
        require(any(a.get(v) != h for v, h in row.items()), "forbidden assignment")
    require(m.max_moves is None or moves <= m.max_moves, "too many moves")
    for s, n in m.move_caps.items():
        require(by_service.get(s, 0) <= n, f"too many moves of {s}")
    if "steps" in plan:
        end, moved, spent = _run_steps(m, plan["steps"], retired)
        require(end.at == a, "steps do not reach the assignment")
        for h in loads:
            if h not in retired:
                for r in m.sticky:
                    loads[h][r] = end.load[h][r]
                    require(loads[h][r] <= m.ends.get(h, {}).get(r, loads[h][r]), f"{h}: {r} end limit")

    def highest(loads, hosts, resources):
        return max((loads[h][r] / m.capacity[h][r] for h in hosts for r in resources
                    if m.capacity[h][r]), default=Fraction(0))
    peaks = {way: highest(rows, changed(m, a, rows, demands[way]) if m.changed_only else rows, m.peak_resources)
             for way, rows in tables.items()}
    peak = max(peaks.values())
    result = dict(schema=1, status="feasible", snapshot_sha256=digest(snapshot),
                plan_sha256=digest(plan), moves=moves, peak=str(peak),
                loads={h: {r: str(x) for r, x in row.items()} for h, row in loads.items()})
    if any("move_cost" in row for row in snapshot["vms"].values()):
        result["cost"] = cost
    if "objective" in snapshot:
        result["overall_peak"] = str(max(highest(rows, rows, m.resources) for rows in tables.values()))
    if m.balance:
        from .balance import report, tops
        result["balance"] = report(m, tops(m, m.start), tops(m, loads), spent if "steps" in plan else cost)
    if m.targets:
        missed = m.unmet(a, loads)
        result["targets"] = dict(met=[h for h in m.targets if h not in missed], unmet=missed)
    if m.optional:
        result["unplaced"] = [v for v in sorted(m.optional, key=lambda v: (-m.optional[v], v)) if v not in a]
    if m.soft:
        result["soft_limits_checked"] = "steps" in plan
    if m.brim:
        result["arrival_limits_checked"] = "steps" in plan
    if m.failure:
        from .failures import survival
        result["host_failures"] = survival(m, a, retired, plan.get("recovery"), loads)
    if m.pools:
        result["removed"] = sorted(removed)
    if len(tables) > 1:
        result["loads_by_split"] = {way: {h: {r: str(x) for r, x in row.items()} for h, row in rows.items()}
                                    for way, rows in tables.items()}
        result["peak_by_split"] = {way: str(x) for way, x in peaks.items()}
    if m.no_worse:
        result["existing_violations"] = (
            [dict(host=h, resource=r, limit=str(m.capacity[h][r]), start=str(m.start[h][r]),
                  end=str(loads[h][r])) for h, r in sorted(m.over)] +
            [dict(host=h, service=s, limit=m.caps[s], start=m.count[h, s], end=counts.get((h, s), 0))
             for h, s in sorted(m.over_service)] +
            [dict(domain=k, name=z, service=s, limit=next(n for kind, _, n in m.zones[s] if kind == k),
                  start=len(vs), end=crowds.get((k, z, s), 0)) for (k, z, s), vs in sorted(m.over_zone.items())] +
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
            load = self.load[h][r] - (m.demand[leaving][r]*(1-m.keep[r]) if leaving else 0)
            if x and ((h, r) in m.over or load + x > m.capacity[h][r]):
                return f"{r} capacity"
        for r, most in m.brim.get(h, {}).items() if self.at.get(v) is not None else ():
            x = m.demand[v][r]
            if x and self.load[h][r]+x-(m.demand[leaving][r]*(1-m.keep[r]) if leaving else 0) > most:
                return f"{r} arrival limit"
        s = m.service[v]
        if (h, s) in m.over_service or (s in m.caps and sum(m.service[u] == s for u in others) >= m.caps[s]):
            return f"{s} cap"
        for k, z, _, n, where in m.crossings(v, self.at.get(v), h)[1]:
            here = m.crowd(s, where, self.at).get(z, ())
            if (k, z, s) in m.over_zone or len(here)-(leaving in here) >= n:
                return f"{s} cap in {k} {z}"
        for a, b in m.apart:
            u = b if v == a else a if v == b else None
            if u in others:
                return f"{u} must be apart"
        for r, soft in m.soft.get(h, {}).items():
            if not self.relieves(v, h, r, soft, leaving):
                return f"{r} soft limit"
        return None

    def relieves(self, v, h, r, soft, leaving):
        """Whether v may take h past a soft limit: h ends cooler than v's source began, and so does the source.

        A swap counts as one step for both hosts. Hosts are compared by load over capacity.
        """
        m, x, free = self.m, self.m.demand[v][r], 1-self.m.keep[r]
        back = m.demand[leaving][r] if leaving else Fraction(0)
        after = self.load[h][r]+x-back*free
        if after <= soft:
            return True
        src = self.at.get(v)
        if src not in self.on or not m.capacity[h][r] or not m.capacity[src][r]:
            return False        # A new VM, or a source whose load is unknown.
        before, left = self.load[src][r], self.load[src][r]-x*free+back
        cap, home = m.capacity[h][r], m.capacity[src][r]
        return after < m.hard.get(h, {}).get(r, cap) and max(after/cap, left/home) < before/home

    def put(self, v, h):
        src = self.at.get(v)
        if src in self.on:
            self.on[src].remove(v)
            for r, x in self.m.demand[v].items():
                self.load[src][r] -= x*(1-self.m.keep[r])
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
            kept = self.m.demand[v][r]*self.m.keep[r]
            self.load[dest][r] -= kept
            if h in self.on:
                self.load[h][r] -= kept


def run_steps(m, steps, retired=()):
    """Apply steps in order, testing every limit at each arrival. Return the final assignment."""
    return _run_steps(m, steps, retired)[0].at


def _run_steps(m, steps, retired):
    """Count each migration, including detours and both legs of a swap."""
    require(type(steps) is list, "invalid steps")
    require(not m.pools, "steps do not support pools")
    state, moves, cost, by_service = State(m, retired), 0, 0, {}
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
                by_service[m.service[v]] = by_service.get(m.service[v], 0)+1
        for v, h, _ in arrivals:
            state.put(v, h)
    require(m.max_moves is None or moves <= m.max_moves, "too many moves")
    for s, n in m.move_caps.items():
        require(by_service.get(s, 0) <= n, f"too many moves of {s}")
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


def _order(snapshot, plan, budget=20_000, *, until=float("inf")):
    """Return (steps, None), or (None, assignments that rule out any direct order).

    The second value is a small set of VMs that block each other if there is
    one. Otherwise it covers every VM that starts on a host of the blocked group:
    another plan that sends them to the same places can only add arrivals there.
    With soft limits an extra arrival can help, by making a source hotter, so
    then it covers every VM.
    """
    check(snapshot, {k: v for k, v in plan.items() if k != "steps"})
    m, a = Model(snapshot), plan["assign"]
    require(not m.pools, "steps do not support pools")
    full = _brimming(m, a)
    if full:
        return None, {v: a.get(v) for v in m.vms} if m.soft else full
    state = State(m, plan["retired"])
    # Placements and departures from offline hosts free nothing, so they can
    # always go last: by then each host holds a subset of its checked final load.
    # New VMs go after all others, as they alone may pass an arrival limit.
    # A soft limit depends on the source too, so then every step is searched.
    last = [v for v in m.vms if v in a and m.current[v] not in state.on and not m.soft]
    last.sort(key=lambda v: m.current[v] is None)
    steps, dead, tries = [], set(), 0

    def components():
        # A move changes only its two endpoints and the domains it leaves and enters.
        # Components that share none admit a joint order iff each admits its own.
        incident = {}
        for v, dst in a.items():
            src = m.current[v]
            if src != dst and (src in state.on or m.soft):
                for end in ends(v):
                    incident.setdefault(end, []).append(v)
        for h in [*incident]:
            if h not in incident:
                continue
            group, todo = set(), [h]
            while todo:
                for v in incident.pop(todo.pop(), ()):
                    if v not in group:
                        group.add(v)
                        todo.extend(ends(v))
            yield group

    def ends(v):
        left, entered = m.crossings(v, m.current[v], a[v])
        # Unknown sources connect nothing.
        return [h for h in (m.current[v], a[v]) if h in state.on] + [zone[:3] for zone in left+entered]

    def move(v):
        state.put(v, a[v])
        pending.remove(v)
        steps.append(v)

    def undo(n):
        while len(steps) > n:
            v = steps.pop()
            state.undo(v, m.current[v])
            pending.add(v)

    def go(rank):
        """Whether the pending moves have an order. None means that this try used up its share of the budget."""
        nonlocal budget, tries
        n = len(steps)
        while not m.soft:     # Arrivals where nothing is left to depart are always safe.
            sources = {m.current[v] for v in pending}
            if m.zones:
                sources |= {zone[:3] for v in pending for zone in m.crossings(v, m.current[v], a[v])[0]}
            safe = [v for v in sorted(pending) if a[v] not in sources and not (m.zones and any(
                zone[:3] in sources for zone in m.crossings(v, m.current[v], a[v])[1]))]
            if not safe:
                break
            for v in safe:
                move(v)
        if not pending:
            return True
        key = frozenset(pending)
        if key not in dead:
            for v in sorted(pending, key=rank):
                if monotonic() >= until:
                    raise TimeoutError("order search deadline reached")
                if state.problem(v, a[v]) is None:
                    budget -= 1
                    if budget < 0:
                        raise TimeoutError("order search budget exhausted")
                    tries -= 1
                    if tries < 0:
                        undo(n)
                        return None
                    k = len(steps)
                    move(v)
                    found = go(rank)
                    if found:
                        return True
                    undo(k)
                    if found is None:
                        undo(n)
                        return None
            dead.add(key)
        undo(n)
        return False

    try:
        for pending in sorted(components(), key=len):     # Small groups settle quickly.
            dead.clear()
            touched = {end for v in pending for end in ends(v)}
            group = {v: a.get(v) for v in m.vms if m.current[v] in touched or any(
                (k, where.get(m.current[v]), m.service[v]) in touched for k, where, _ in m.zones.get(m.service[v], ()))}
            # A deadlock at the start is quick to find, and the search below could miss it for long.
            core = _deadlock(m, group, until=until)
            if core:
                return None, core
            # One early mistake can waste a whole search, so try other priorities
            # with a growing share of the budget. All tries share the dead ends.
            share, rng, rank = 100, Random(0), None
            while True:
                tries = share
                found = go(rank)
                if found:
                    break
                if found is False:
                    return None, {v: a.get(v) for v in m.vms} if m.soft else group
                share *= 2
                luck = {v: rng.random() for v in pending}
                rank = luck.get
    except RecursionError:
        raise TimeoutError("order search too deep") from None
    result = [dict(vm=v, to=a[v]) for v in steps+last]
    require(run_steps(m, result, plan["retired"]) == a, "internal order error")
    return result, None


def _brimming(m, a):
    """VMs that together break an arrival limit in any order, as {VM: destination}, or None.

    The last VM to move to a host finds all others there that stay or came by a move.
    """
    here = {}
    for v, h in a.items():
        if h in m.brim and m.current[v] is not None:
            here.setdefault(h, []).append(v)
    for h, vs in here.items():
        for r, most in m.brim[h].items():
            use = [v for v in vs if m.demand[v][r]]
            if any(m.current[v] != h for v in use) and m.start[h][r]*m.keep[r]+sum(
                    m.demand[v][r]*(1-m.keep[r] if m.current[v] == h else 1) for v in use) > most:
                return {v: h for v in use}
    return None


def _deadlock(m, sent, *, until=float("inf")):
    """The fewest VMs of sent found that block each other, as {VM: destination}, or None.

    Take the first of a group of movers to go. Its destination still holds the
    VMs that stay there and those of the group that have yet to leave. The same
    goes for the domains it enters. If that is too much for every member, none can go first. Arrivals only add load, so
    this holds in every plan that sends the same VMs to the same places.
    """
    homes = {}
    for v in sent:
        homes.setdefault(m.current[v], []).append(v)
    limits = {}
    for a, b in m.apart:
        limits.setdefault(a, set()).add(b)
        limits.setdefault(b, set()).add(a)

    crowded = {(k, z, s): vs for s, rows in m.zones.items() for k, where, _ in rows
               for z, vs in m.crowd(s, where, m.current).items()}

    def stuck(known):
        group = {v for v, h in known.items() if h not in (None, m.current[v])}
        while group:
            free = set()
            for v in group:
                h, s = known[v], m.service[v]
                here = [u for u in homes.get(h, ()) if u in known and (known[u] == h or u in group)]
                if limits.get(v, set()) & set(here):
                    continue
                if s in m.caps and sum(m.service[u] == s for u in here) >= m.caps[s]:
                    continue
                if any(sum(u in known and (u in group or where.get(known[u]) == z)
                           for u in crowded.get((k, z, s), ())) >= n
                       for k, z, _, n, where in m.crossings(v, m.current[v], h)[1]):
                    continue
                if any(x and m.start[h][r]*m.keep[r]+x+sum(m.demand[u][r] for u in here)*(1-m.keep[r]) > min(
                           m.capacity[h][r], m.brim.get(h, {}).get(r, m.capacity[h][r]) if m.current[v] is not None else m.capacity[h][r])
                       for r, x in m.demand[v].items()):
                    continue
                free.add(v)
            if not free:
                return group
            group -= free
        return group

    core = stuck(sent)
    if not core:
        return None
    ends = {sent[v] for v in core}
    known = {v: h for v, h in sent.items() if v in core or (m.current[v] == h and h in ends)}
    for v in core:
        for k, z, s, _, where in m.crossings(v, m.current[v], sent[v])[1]:
            known.update((u, sent[u]) for u in crowded.get((k, z, s), ()) if u in sent and where.get(sent[u]) == z)
    # A reciprocal pair is the smallest possible deadlock in a feasible final
    # assignment. Look for one before greedy deletion can lose it to a longer cycle.
    edges = {}
    for v in sorted(core):
        src, dst = m.current[v], sent[v]
        for u in edges.get((dst, src), ()):
            if monotonic() >= until:
                return known
            pair = {v: dst, u: src}
            if stuck(pair):
                return pair
        edges.setdefault((src, dst), []).append(v)

    # Removing a constraint can only make other departures easier. First get
    # an inclusion-minimal conflict, then check smaller subsets on small inputs.
    original = known
    for v in sorted(known, key=lambda v: (v in core, v)):
        if monotonic() >= until:
            return known
        less = {u: h for u, h in known.items() if u != v}
        if stuck(less):
            known = less
    if len(original) <= 12:
        for size in range(3, len(known)):
            for subset in combinations(sorted(original), size):
                if monotonic() >= until:
                    return known
                if sum(v in core for v in subset) < 2:
                    continue
                small = {v: sent[v] for v in subset}
                if stuck(small):
                    return small
    return known


def blocked(snapshot, plan):
    """Check one extra arrival against the plan as it stands, without moving other VMs."""
    m = Model(snapshot)
    state = State(m, plan["retired"])
    state.at, state.on = {}, {h: set() for h in m.hosts}
    for v, h in plan["assign"].items():
        state.put(v, h)
    receipt = check(snapshot, plan)
    tables = {way: {h: {r: Fraction(x) for r, x in row.items()} for h, row in rows.items()}
              for way, rows in receipt.get("loads_by_split", {"": receipt["loads"]}).items()}

    def reason(v, h):
        if h in m.offline:
            return "offline"
        if h in state.retired:
            return "retired"
        if h not in m.allowed[v]:
            return "existing violation (no_worse)"
        for way, loads in tables.items():
            state.load = loads
            problem = state.problem(v, h)
            if problem:
                return problem + (f" with {way} shares" if way and problem.endswith(" capacity") else "")
            for r, most in m.ends.get(h, {}).items():
                if loads[h][r]+m.demand[v][r] > most:
                    return f"{r} end limit"
        for row in m.forbidden:
            if row.get(v) == h and all(u == v or state.at.get(u) == dst for u, dst in row.items()):
                return "forbidden assignment"
        # Alternatives and time-limited searches can leave a VM out even when it fits.
        return "fits this plan"

    return {v: {h: reason(v, h) for h in sorted(snapshot["vms"][v].get("eligible", m.capacity))}
            for v in m.optional if v not in plan["assign"]}
