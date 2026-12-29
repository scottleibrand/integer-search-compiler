"""Temporary stops for layouts that fit but have no direct order. No solver needed."""
from fractions import Fraction
from time import monotonic
from . import Model, State, _brimming, _deadlock, check, digest, require


class Late(Exception):
    pass


class Legs:
    """Order the moves of a plan in which some VMs stop at another host on the way.

    stops maps a VM to that host. A VM that the plan leaves in place goes there
    and comes back. only limits the VMs that exist at all, which only makes room.
    """
    def __init__(self, m, plan, stops, until, budget, only=None):
        self.m, self.until, self.budget = m, until, budget
        a = plan["assign"]
        self.state = state = State(m, plan["retired"])
        for v in [*state.at]:
            if only is not None and v not in only:
                h = state.at.pop(v)
                if h in state.on:
                    state.on[h].remove(v)
                    for r, x in m.demand[v].items():
                        state.load[h][r] -= x
        self.legs, self.after = [], {}      # (vm, from, to), and the leg that has to come first.
        for v in m.vms:
            if v not in a or only is not None and v not in only:
                continue
            path = [m.current[v], *([stops[v]] if v in stops else []), a[v]]
            for src, dst in zip(path, path[1:]):
                if src != dst:
                    if src != path[0]:
                        self.after[len(self.legs)] = len(self.legs)-1
                    self.legs.append((v, src, dst))
        self.ends = [self.touch(*leg) for leg in self.legs]
        self.done, self.steps = set(), []

    def touch(self, v, src, dst):
        """The hosts and domains that a leg leaves, and those it enters."""
        left, entered = self.m.crossings(v, src, dst)
        on = self.state.on
        return ({src} & on.keys() | {z[:3] for z in left}, {dst} & on.keys() | {z[:3] for z in entered})

    def groups(self):
        """Legs that share no host, domain or VM have independent orders."""
        at = {}
        for i, (left, entered) in enumerate(self.ends):
            for end in left | entered | {("vm", self.legs[i][0])}:
                at.setdefault(end, []).append(i)
        found, seen = [], set()
        for i in range(len(self.legs)):
            if i in seen:
                continue
            group, todo = set(), [i]
            while todo:
                j = todo.pop()
                if j not in group:
                    group.add(j)
                    for end in self.ends[j][0] | self.ends[j][1] | {("vm", self.legs[j][0])}:
                        todo.extend(at.pop(end, ()))
            seen |= group
            found.append(group)
        return sorted(found, key=len)

    def move(self, i):
        self.state.put(self.legs[i][0], self.legs[i][2])
        self.done.add(i)
        self.steps.append(i)

    def undo(self, n):
        while len(self.steps) > n:
            i = self.steps.pop()
            v, src, dst = self.legs[i]
            self.done.remove(i)
            if src is None:
                self.state.at.pop(v)
                self.state.on[dst].remove(v)
                for r, x in self.m.demand[v].items():
                    self.state.load[dst][r] -= x
            else:
                self.state.undo(v, src)

    def go(self, pending, dead):
        """Whether the pending legs have an order. If not, the state is as before."""
        n = len(self.steps)
        while pending:
            if monotonic() >= self.until:
                raise Late
            leaving = set().union(*(self.ends[i][0] for i in pending))
            wait = self.m.brim and any(self.legs[i][1] is not None for i in pending)    # New VMs go last.
            ready = [i for i in sorted(pending) if not (wait and self.legs[i][1] is None) and self.after.get(i, i) in self.done | {i}]
            fits = [i for i in ready if self.state.problem(self.legs[i][0], self.legs[i][2]) is None]
            # Where nothing is left to depart, what arrives now is there at the end too, so it cannot get in the way.
            # It cannot wait for room either.
            settled = [] if self.m.soft else [i for i in ready if not self.ends[i][1] & leaving]
            if set(settled) - set(fits) or not fits:
                self.undo(n)
                return False
            if not settled:
                break
            for i in settled:
                if self.state.problem(self.legs[i][0], self.legs[i][2]) is not None:
                    self.undo(n)
                    return False
                self.move(i)
            pending = pending - set(settled)
        if not pending:
            return True
        key = frozenset(pending)
        if key not in dead:
            for i in fits:
                self.budget -= 1
                if self.budget < 0:
                    raise Late
                k = len(self.steps)
                self.move(i)
                if self.go(pending - {i}, dead):
                    return True
                self.undo(k)
            dead.add(key)
        self.undo(n)
        return False

    def run(self):
        """(steps, None), or (None, the legs of a group without an order)."""
        try:
            for group in self.groups():
                if not self.go(frozenset(group), set()):
                    return None, group
        except RecursionError:
            raise Late from None
        return [dict(vm=self.legs[i][0], to=self.legs[i][2]) for i in self.steps], None


def detour(snapshot, plan, extra=2, seconds=5):
    """Steps that carry out a plan with as few moves as possible beyond the direct ones, or None.

    At most extra moves are added, and each VM makes at most one temporary stop, on
    a host that may keep it. Every step meets every limit. The result has steps,
    extra_moves, temporary (each stop with the steps that begin and end it) and
    fewest, which says whether the search ruled out fewer extra moves of this kind.
    """
    return _detour(snapshot, plan, extra, monotonic()+seconds)[0]


def _detour(snapshot, plan, extra, until):
    """Return (result of detour, None), or (None, assignments that no layout can have together).

    Whoever is blocked stays blocked wherever the other VMs go. So the VMs of every
    conflict on the way rule out all layouts that send them to the same places.
    """
    require(type(extra) is int and extra >= 0, "extra moves must be a nonnegative integer")
    plan = dict(assign=plan["assign"], retired=plan["retired"])
    receipt, m = check(snapshot, plan), Model(snapshot)
    require(not m.pools, "steps do not support pools")
    a, exact, tried, cited = plan["assign"], True, set(), set()
    whole = {v: a.get(v) for v in m.vms}
    jammed = _brimming(m, a)
    if jammed:
        return None, whole if m.soft else jammed
    full = bool(m.soft or m.retire)     # Whether only the entire layout is known to fail.
    if m.max_moves is not None and extra > m.max_moves-receipt["moves"]:
        extra, full = m.max_moves-receipt["moves"], True
    spare = dict(m.move_caps)
    for v, h in a.items():
        if m.current[v] not in (None, h) and m.service[v] in spare:
            spare[m.service[v]] -= 1
    home = {v: h for v, h in m.current.items() if h in m.limit or h is not None and m.soft}
    price = {v: 1 if a[v] != h else 2 for v, h in home.items()}
    room = {h: min((1-m.start[h][r]/x if x else 0 for r, x in m.capacity[h].items()), default=0) for h in m.hosts}
    # New VMs gain nothing by a stop. Nor do those on offline hosts, except that a
    # soft limit makes no exception for them until their load is known.
    where = {v: [h for h in sorted(m.allowed[v], key=lambda h: (-room[h], h))
                 if h not in (home[v], a[v]) and h not in plan["retired"]] for v in home}

    direct = receipt["loads"]

    def leaves(stops):
        """Whether what VMs leave behind at their stops breaks an end limit."""
        for h, row in m.ends.items():
            back = [v for v, s in stops.items() if s == h or a[v] == h == home[v]] if h not in plan["retired"] else ()
            for r, x in row.items() if back else ():
                if Fraction(direct[h][r])+sum(m.demand[v][r] for v in back)*m.keep[r] > x:
                    return True
        return False

    def order(stops, only=None, budget=20_000):
        return Legs(m, plan, stops, until, budget, only).run()

    def blocked(stops):
        """VMs of which one more has to stop somewhere, or steps if none does."""
        nonlocal exact
        core = _deadlock(m, {v: a.get(v) for v in m.vms if v not in stops}, until=until)
        if core:
            return None, core
        try:
            steps, group = order(stops)
        except Late:
            if monotonic() >= until:
                raise
            exact = False
            return None, ()
        if steps is not None:
            return steps, None
        if m.soft:      # An arrival can help here, so any VM might.
            return None, [*home]
        legs = Legs(m, plan, stops, until, 0)
        touched = set().union(*(legs.ends[i][0] | legs.ends[i][1] for i in group))
        known = {legs.legs[i][0] for i in group}
        known |= {v for v, h in home.items() if h in touched or any(
            (k, zone.get(h), m.service[v]) in touched for k, zone, _ in m.zones.get(m.service[v], ()))}
        return None, known

    def shrink(stops, known):
        """Leave out VMs while the rest still have no order."""
        known = set(known)
        for v in sorted(known, key=lambda v: (v in stops or a.get(v) != m.current[v], v)):
            try:
                if order(stops, known-{v}, 500)[0] is None:
                    known.discard(v)
            except Late:
                if monotonic() >= until:
                    raise
        return known

    def search(stops, left):
        nonlocal full
        key = frozenset(stops.items())
        if (key, left) in tried:
            return None
        tried.add((key, left))
        steps, core = blocked(stops)
        if steps is not None:
            return steps
        if not m.soft and core and not isinstance(core, dict):
            core = shrink(stops, core)
        cited.update(core)
        if left < 1 or not core:
            full |= not core
            return None
        for v in sorted(core, key=lambda v: (price.get(v, 0), m.cost[v], v)):
            s = m.service[v]
            if v not in price or v in stops or price[v] > left:
                continue
            if s in spare and spare[s] < price[v]:
                full = True
                continue
            for h in where[v]:
                if leaves(stops | {v: h}):
                    full = True
                    continue
                if s in spare:
                    spare[s] -= price[v]
                try:
                    found = search(stops | {v: h}, left-price[v])
                finally:
                    if s in spare:
                        spare[s] += price[v]
                if found is not None:
                    return found
        return None
    try:
        for n in range(extra+1):
            steps = search({}, n)
            if steps is not None:
                break
        else:
            return None, whole if full else {v: whole[v] for v in cited}
    except Late:
        return None, whole
    done = plan | dict(steps=steps)
    receipt = check(snapshot, done)
    return dict(snapshot_sha256=digest(snapshot), plan_sha256=digest(done), steps=steps, temporary=stopovers(steps),
                extra_moves=receipt["sequence_moves"]-receipt["moves"], fewest=exact), None


def stopovers(steps):
    """Each temporary stop with the numbers of the steps that begin and end it, counted from 1."""
    found, at = [], {}
    for n, step in enumerate(steps, 1):
        if "swap" in step:
            continue
        v = step["vm"]
        if v in at:
            i = at[v]
            found.append(dict(vm=v, host=steps[i-1]["to"], arrives=i, leaves=n))
        at[v] = n
    return found
