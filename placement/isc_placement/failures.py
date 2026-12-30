"""What happens if a host fails once a plan is done.

The failure of a host leaves an ordinary snapshot: the host is offline, others carry the
load they take over, and VMs that have to start again are new. So check() judges it.
"""
from copy import copy
from fractions import Fraction
from . import Model, State, check, fields, name, names, number, require

TRIES = 2_000       # Placements tried per failure when a plan does not say where VMs start again.


class NoRoom(ValueError):
    """VMs of a failed host found no place. sure says whether every choice was tried."""
    def __init__(self, text, sure):
        super().__init__(text)
        self.sure = sure


class Reaction:
    """The snapshot's host_failure, read and checked."""

    def __init__(self, m, spec):
        fields(spec, [], ["hosts", "takeover", "down", "restart", "others", "limits"])
        hosts = spec.get("hosts", m.hosts)
        require(names(hosts, m.capacity), "invalid hosts in host_failure")
        self.hosts = [h for h in m.hosts if h in hosts]
        self.takeover = spec.get("takeover", {})
        require(type(self.takeover) is dict and all(name(s) and names(rs, m.resources) and rs for s, rs in self.takeover.items()),
                "takeover needs a list of resources for each service")
        lists = [spec.get("down", []), spec.get("restart", [])]
        require(all(type(xs) is list and all(map(name, xs)) for xs in lists), "invalid down or restart")
        every = [*self.takeover, *lists[0], *lists[1]]
        require(len(every) == len(set(every)), "a service can be in only one of takeover, down and restart")
        others = spec.get("others", "restart")
        require(others in ("restart", "down"), "invalid others in host_failure")
        self.down = {s for s in m.service.values() if s in lists[0] or
                     others == "down" and s not in lists[1] and s not in self.takeover}
        limits = spec.get("limits", {})
        require(type(limits) is dict and all(h in m.capacity and type(row) is dict and set(row) <= set(m.resources)
                                             for h, row in limits.items()), "invalid limits in host_failure")
        self.limits = {h: {r: number(limits[h][r], "host_failure", "limits", h, r) if r in limits.get(h, {}) else x for r, x in row.items()}
                       for h, row in m.capacity.items()}
        require(not m.pools, "host_failure does not support pools")

    def starts(self, service):
        """Whether the VMs of this service have to start on another host."""
        return service not in self.takeover and service not in self.down


def after(m, assign, retired, f, loads=None):
    """The snapshot that is left when f fails. loads gives the loads at the end of the plan."""
    react, new = m.failure, {}
    members = {s: [v for v, h in assign.items() if m.service[v] == s] for s in react.takeover}
    extra = {}
    for s, vs in members.items():
        gone = [v for v in vs if assign[v] == f]
        if gone:
            require(len(gone) < len(vs), f"no other VM of {s} can take over")
            extra[s] = {r: sum(m.demand[v][r] for v in gone)/Fraction(len(vs)-len(gone)) for r in react.takeover[s]}
    own = {h: dict.fromkeys(m.resources, Fraction(0)) for h in m.capacity}
    for v in m.vms:
        s, h = m.service[v], assign.get(v)
        row = dict(service=s, demand=m.demand[v], move_cost=m.cost[v])
        if h is None or h == f and not react.starts(s):
            new[v] = row | dict(eligible=[], optional=True)
        elif h == f:
            new[v] = row | dict(eligible=[k for k in m.snapshot["vms"][v].get("eligible", m.capacity)
                                               if k != f and k not in retired])
        else:
            for r, x in m.demand[v].items():
                own[h][r] += x
            more = extra.get(s, {})
            new[v] = row | dict(current=h, eligible=[h], demand={r: x+more.get(r, 0) for r, x in m.demand[v].items()} if more else m.demand[v])
    hosts = {}
    for h, row in react.limits.items():
        left = {}
        if m.sticky and h in m.start and h not in retired:     # What departed VMs did not give back.
            if loads:
                left = {r: loads[h][r]-own[h][r] for r in m.sticky}
            else:
                left = {r: sum(m.demand[v][r] for v in m.vms if m.current[v] == h != assign.get(v))*m.keep[r] for r in m.sticky}
        hosts[h] = {r: x-left.get(r, 0) for r, x in row.items()}
        require(h == f or min(hosts[h].values()) >= 0, f"{h}: capacity")
        hosts[h] = {r: max(x, Fraction(0)) for r, x in hosts[h].items()}
    keep = ("service_caps", "apart", "domains", "domain_caps", "departure_credit")
    out = {k: m.snapshot[k] for k in keep if k in m.snapshot}
    return out | dict(hosts=hosts, vms=new, offline=sorted({f, *retired, *m.offline}), objective=dict(peak_resources=m.peak_resources))


def refill(state, new, tries=TRIES):
    """Hosts for these VMs next to those already placed, as (assignment or None, whether every choice was tried)."""
    m = state.m
    cap = {h: {r: x or 1 for r, x in m.capacity[h].items()} for h in m.hosts}
    new = sorted(new, key=lambda v: (-max((max(x/cap[h][r] for r, x in m.demand[v].items()) for h in m.allowed[v]), default=0), v))

    def go(i):
        nonlocal tries
        if i == len(new):
            return True
        v = new[i]
        fits = [h for h in m.allowed[v] if state.problem(v, h) is None]
        fits.sort(key=lambda h: (-max((state.load[h][r]+x)/cap[h][r] for r, x in m.demand[v].items()), h))
        for h in fits:
            if tries <= 0:
                return None
            tries -= 1
            state.put(v, h)
            found = go(i+1)
            if found is not False:
                return found
            state.undo(v, None)
        return False
    found = go(0)
    return ({v: state.at[v] for v in new} if found else None), found is not None


def no_room(f, due, sure):
    return NoRoom(f"if {f} fails: "+("there is" if sure else "found")+" no room to start "+", ".join(sorted(due)), sure)


class Aftermath:
    """The same judgement as survive() for every host that may fail, without a new snapshot for each. Only the search uses it."""

    def __init__(self, m, assign, retired):
        self.m, self.assign, self.retired = m, assign, set(retired)
        self.load = {h: {r: m.start[h][r]*m.keep[r] for r in m.resources} for h in m.hosts if h not in self.retired}
        self.on, self.of = {h: [] for h in self.load}, {s: [] for s in m.failure.takeover}
        for v, h in assign.items():
            self.on[h].append(v)
            if m.service[v] in self.of:
                self.of[m.service[v]].append(v)
            for r, x in m.demand[v].items():
                self.load[h][r] += x*(1-m.keep[r]) if m.current[v] == h else x
        self.tight = self.above(self.load)

    def above(self, load):
        return {h for h, row in load.items() if any(x > self.m.failure.limits[h][r] for r, x in row.items())}

    def loads(self, f):
        """Loads of the hosts that take over from f."""
        out = {}
        for s, vs in self.of.items():
            gone = [v for v in vs if self.assign[v] == f]
            if gone:
                require(len(gone) < len(vs), f"if {f} fails: no other VM of {s} can take over")
                for r in self.m.failure.takeover[s]:
                    share = sum(self.m.demand[v][r] for v in gone)/Fraction(len(vs)-len(gone))
                    for v in vs:
                        h = self.assign[v]
                        if h != f:
                            out.setdefault(h, dict(self.load[h]))[r] += share
        return out

    def strained(self, f):
        try:
            return self.above(self.loads(f)) | self.tight-{f}
        except ValueError:
            return {f}

    def fail(self, f, home=None):
        """Where the VMs of f start again. Raises ValueError if there is no such place."""
        m = self.m
        hot = self.tight-{f}
        loads = self.loads(f)
        hot |= self.above(loads)
        for h in sorted(hot):
            row = loads.get(h, self.load[h])
            over = next(r for r in m.resources if row[r] > m.failure.limits[h][r])
            raise ValueError(f"if {f} fails: {h}: {over} capacity")
        if m.no_worse:      # Nothing is excused after a failure.
            here = {h: [m.service[v] for v in vs] for h, vs in self.on.items() if h != f}
            require(all(xs.count(s) <= n for xs in here.values() for s, n in m.caps.items()), f"if {f} fails: service cap")
            require(not any(self.assign.get(a) == self.assign.get(b) not in (None, f) for a, b in m.apart), f"if {f} fails: apart")
            at = {v: h for v, h in self.assign.items() if h != f}
            require(all(len(vs) <= n for s, rows in m.zones.items() for _, where, n in rows
                        for vs in m.crowd(s, where, at).values()), f"if {f} fails: domain cap")
        due = [v for v in self.on[f] if m.failure.starts(m.service[v])]
        if not due:
            return {}
        after = copy(m)
        after.hosts = [h for h in self.load if h != f]
        after.capacity, after.over, after.over_service, after.over_zone = m.failure.limits, set(), set(), {}
        after.soft, after.brim = {}, {}
        after.allowed = {v: [h for h in m.snapshot["vms"][v].get("eligible", m.capacity) if h != f and h in self.load] for v in due}
        state = State.__new__(State)
        state.m, state.retired = after, set()
        state.at = {v: h for v, h in self.assign.items() if h != f}
        state.on = {h: set(vs) for h, vs in self.on.items() if h != f}
        state.load = {h: dict(loads.get(h, row)) for h, row in self.load.items() if h != f}
        if home is not None:
            for v in due:
                require(state.problem(v, home[v]) is None, f"if {f} fails: {v} does not fit")
                state.put(v, home[v])
            return {v: home[v] for v in due}
        found, sure = refill(state, due)
        if found is None:
            raise no_room(f, due, sure)
        return found


def recoveries(m, assign, retired):
    """Where VMs start again after each failure. Raises ValueError if a host may not fail."""
    end = Aftermath(m, assign, retired)
    return {f: end.fail(f) for f in m.failure.hosts if f not in retired}


def survive(m, assign, retired, f, home=None, loads=None):
    """(Snapshot after the failure of f, plan for it, its receipt). Raises ValueError if f may not fail."""
    try:
        left = after(m, assign, retired, f, loads)
        model = Model(left)
        due = {v for v in m.vms if assign.get(v) == f and m.failure.starts(m.service[v])}
        stay = {v: h for v, h in assign.items() if h != f}
        for h, row in model.start.items():
            for r, x in row.items():
                require(x <= model.capacity[h][r], f"{h}: {r} capacity")
        if home is None:
            found, sure = refill(State(model, []), due)
            if found is None:
                raise no_room(f, due, sure)
            whole = stay | found
        else:
            fields(home, due)
            whole = stay | home
        plan = dict(assign=whole, retired=[])
        return left, plan, check(left, plan)
    except NoRoom:
        raise
    except ValueError as e:
        raise ValueError(f"if {f} fails: {e}") from None


def survival(m, assign, retired, homes=None, loads=None):
    """For each host that may fail: where VMs start again, and the resource with the least room."""
    homes, out = {} if homes is None else homes, {}
    hosts = [f for f in m.failure.hosts if f not in retired]
    require(type(homes) is dict and set(homes) <= set(hosts), "recovery names a host that cannot fail")
    for f in hosts:
        left, plan, receipt = survive(m, assign, retired, f, homes.get(f), loads)
        rows = []       # A host's limit less what departed VMs left there is its capacity in this snapshot.
        for h, row in receipt["loads"].items():
            for r, x in row.items():
                limit = m.failure.limits[h][r]
                load = Fraction(x)+limit-left["hosts"][h][r]
                rows.append((load/limit if limit else Fraction(0), h, r, load, limit))
        out[f] = dict(restart={v: plan["assign"][v] for v in sorted(assign) if assign[v] == f and v in plan["assign"]})
        down = sorted(v for v in assign if assign[v] == f and m.service[v] in m.failure.down)
        if down:
            out[f]["down"] = down
        if rows:
            _, h, r, load, limit = max(rows)
            out[f]["tightest"] = dict(host=h, resource=r, load=str(load), limit=str(limit))
    return out
