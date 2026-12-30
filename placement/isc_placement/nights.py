"""Split a plan into nightly batches that run one move at a time. No solver needed."""
from bisect import bisect_left
from fractions import Fraction
from heapq import heappop, heappush
from itertools import accumulate, count
from math import ceil
from time import monotonic
from . import Model, State, _order, check, digest, fields, name, number, require

MEASURES = "must_leave", "hosts_to_empty", "violations", "unplaced", "balance"


class Spec:
    """How long each move takes, how long each night is, and how many VMs a host may take per night."""
    def __init__(self, m, spec):
        fields(spec, ["minutes", "window"], ["minutes_by_vm", "arrivals_per_host"])
        usual, own = number(spec["minutes"], "minutes"), spec.get("minutes_by_vm", {})
        require(type(own) is dict and own.keys() <= m.current.keys(), "invalid minutes_by_vm")
        self.minutes = {v: number(own[v], "minutes_by_vm", v) if v in own else usual if h is not None else Fraction(0)
                        for v, h in m.current.items()}
        window = spec["window"]
        self.each = None if type(window) is list else number(window, "window")
        self.windows = [number(x, "window", f"night {i+1}") for i, x in enumerate(window)] if type(window) is list else None
        most = spec.get("arrivals_per_host", {})
        if type(most) is int:
            most = dict.fromkeys(m.hosts, most)
        require(type(most) is dict and all(name(h) and h in m.capacity and type(n) is int and n >= 0
                                           for h, n in most.items()), "invalid arrivals_per_host")
        self.most = most

    def window(self, night):
        """Minutes in a night, counted from 0, or None after the last one."""
        if self.windows is None:
            return self.each
        return self.windows[night] if night < len(self.windows) else None


def movers(step):
    return step["swap"] if "swap" in step else [step["vm"]]


class Progress:
    """What a state still leaves to do. The smaller tuple is the better place to stop.

    In order: VMs on a host they may not stay on, hosts still to empty, exceeded
    limits, the weight of VMs not placed yet, then load over
    capacity for every host and resource, highest first.
    """
    def __init__(self, m, hosts=None):
        self.m, self.hosts = m, sorted(m.hosts if hosts is None else hosts)
        self.stay = {v: set(m.snapshot["vms"][v].get("eligible", m.capacity)) & set(m.hosts) for v in m.vms}
        self.weight = weights(m)
        self.first = {i for i, row in enumerate(m.forbidden) if self.meets(row, m.current)}

    def meets(self, row, at):
        return all(at.get(v) == h for v, h in row.items())

    def excluded(self, at):
        """Whether the state is a forbidden combination that the start was not."""
        return any(i not in self.first and self.meets(row, at) for i, row in enumerate(self.m.forbidden))

    def hotter(self, state):
        """Whether a host is above its end limit and above its starting load."""
        return any(state.load[h][r] > max(x, self.m.start[h][r]) for h, row in self.m.ends.items() for r, x in row.items())

    def __call__(self, state):
        m, at = self.m, state.at
        broken = sum(state.load[h][r] > m.capacity[h][r] for h in self.hosts for r in m.resources)
        broken += sum(state.load[h][r] > x for h in self.hosts for r, x in m.ends.get(h, {}).items())
        for h in self.hosts:
            here = [m.service[v] for v in state.on[h]]
            broken += sum(here.count(s) > n for s, n in m.caps.items() if len(here) > n)
        broken += sum(a in at and at[a] == at.get(b) for a, b in m.apart)
        broken += sum(len(vs) > n for s, rows in m.zones.items() for _, where, n in rows
                      for vs in m.crowd(s, where, at).values())
        broken += sum(self.meets(row, at) for row in m.forbidden)
        heat = sorted((state.load[h][r]/m.capacity[h][r] for h in self.hosts for r in m.peak_resources
                       if m.capacity[h][r]), reverse=True)
        return (sum(h not in self.stay[v] for v, h in at.items()), sum(bool(state.on[h]) for h in state.retired), broken,
                sum(w for v, w in self.weight.items() if v not in at), tuple(heat))


def weights(m):
    """Per VM weights under which one VM outweighs all of lower priority together. Required VMs come first."""
    weight, step = {}, 1
    top = max(m.optional.values(), default=0)+1
    level = {v: m.optional.get(v, top) for v in m.vms if m.current[v] is None}
    for x in sorted(set(level.values())):
        vs = [v for v in level if level[v] == x]
        weight.update(dict.fromkeys(vs, step))
        step *= len(vs)+1
    return weight


def improves(before, after):
    """The first measure that differs, if it got better."""
    return next((k if b < a else None for k, a, b in zip(MEASURES, before, after) if a != b), None)


def check_nights(snapshot, plan, spec, nights):
    """Check a list of nights, each a dict of steps and stop, against the plan. Return the receipt.

    stop says that the plan may end after that night. Then the state has to be better
    than at the last such stop, or at the start, unless the night follows one and is
    idle. The last night ends the plan.
    """
    m = Model(snapshot)
    limits = Spec(m, spec)
    require(type(nights) is list and nights, "no nights")
    for night in nights:
        fields(night, ["steps", "stop"])
        require(type(night["steps"]) is list and type(night["stop"]) is bool, "invalid night")
    require(nights[-1]["stop"], "the last night ends the plan")
    steps = [step for night in nights for step in night["steps"]]
    whole = {k: x for k, x in plan.items() if k != "steps"} | dict(steps=steps)
    receipt = check(snapshot, whole)
    state, progress = State(m, plan["retired"]), Progress(m)
    last, rows = progress(state), []
    for i, night in enumerate(nights):
        used, landed, window = Fraction(0), {}, limits.window(i)
        require(window is not None, f"night {i+1}: no window")
        for step in night["steps"]:
            vs = movers(step)
            to = [step["to"]] if "to" in step else [state.at[vs[1]], state.at[vs[0]]]
            for v, h in zip(vs, to):
                state.put(v, h)
                used += limits.minutes[v]
                landed[h] = landed.get(h, 0)+1
        require(used <= window, f"night {i+1}: {used} of {window} minutes")
        for h, n in landed.items():
            require(n <= limits.most.get(h, n), f"night {i+1}: {n} arrivals at {h}")
        now = progress(state)
        gain = improves(last, now)
        row = dict(night=i+1, steps=night["steps"], minutes=str(used), stop=night["stop"])
        if night["stop"]:
            idle = not night["steps"] and (i == 0 or nights[i-1]["stop"])
            require(i+1 == len(nights) or gain or idle, f"night {i+1}: no better than the last stop")
            require(i+1 == len(nights) or not progress.excluded(state.at), f"night {i+1}: forbidden assignment")
            require(i+1 == len(nights) or not progress.hotter(state), f"night {i+1}: end limit")
            row["improves"] = gain
            last = now
        row["state"] = dict(must_leave=now[0], hosts_to_empty=now[1], violations=now[2],
                            unplaced=sum(v not in state.at for v in m.vms), hottest=str(now[4][0] if now[4] else 0))
        rows.append(row)
    ends = [i+1 for i, night in enumerate(nights) if night["stop"]]
    return dict(snapshot_sha256=digest(snapshot), plan_sha256=digest(whole), plan=receipt, retired=plan["retired"], nights=rows,
                together=[list(range(a+1, b+1)) for a, b in zip([0]+ends, ends) if b > a+1])


class Batches:
    """Search over the sets of steps done so far. Loads depend only on that set, as each VM's steps keep their order.

    A label is a way to reach a set: nights begun, minutes used tonight, joins
    (nights that must not be the last) and the progress at the last stop.
    """
    def __init__(self, m, limits, plan, steps, free):
        self.m, self.limits, self.steps, self.free = m, limits, steps, free
        self.state = State(m, plan["retired"])
        touched = {step["to"] for step in steps if "to" in step}
        touched |= {self.m.current[v] for step in steps for v in movers(step)}
        self.progress = Progress(m, touched & set(m.hosts))
        self.length = [sum(limits.minutes[v] for v in movers(step)) for step in steps]
        self.first, latest = [], {}     # Earlier steps of the same VM, as a bit set.
        for i, step in enumerate(steps):
            self.first.append(sum(1 << j for v in movers(step) for j in latest.get(v, ())))
            for v in movers(step):
                latest.setdefault(v, []).append(i)
        self.done, self.back, self.at = [], {}, 0       # Steps applied to state, how to reverse them, as a bit set.
        self.fit, self.scores = {}, {}
        self.sums = [0, *accumulate(limits.windows or ())]

    def apply(self, i):
        step, state = self.steps[i], self.state
        vs = movers(step)
        old = [state.at.get(v) for v in vs]
        for v, h in zip(vs, [step["to"]] if "to" in step else old[::-1]):
            state.put(v, h)
        self.back[i] = old
        self.done.append(i)

    def revert(self, i):
        for v, h in reversed([*zip(movers(self.steps[i]), self.back[i])]):
            if h is None:
                dest = self.state.at.pop(v)
                self.state.on[dest].remove(v)
                for r, x in self.m.demand[v].items():
                    self.state.load[dest][r] -= x
            else:
                self.state.undo(v, h)

    def go(self, at):
        """Bring the state to a set of steps."""
        if at == self.at:
            return
        for i in reversed(self.done):
            if not at >> i & 1:
                self.revert(i)
        self.done = [i for i in self.done if at >> i & 1]
        have = set(self.done)
        for i in range(len(self.steps)):
            if at >> i & 1 and i not in have:
                self.apply(i)
        self.at = at

    def ready(self, at):
        """Steps that can come next. In a given order that is one, already checked."""
        if not self.free:
            return [at.bit_length()]
        if at not in self.fit:
            self.go(at)
            self.fit[at] = [i for i, step in enumerate(self.steps) if not at >> i & 1 and self.first[i] & ~at == 0 and
                            self.state.problem(step["vm"], step["to"]) is None]
        return self.fit[at]

    def score(self, at):
        """Progress, and whether the state may be kept."""
        if at not in self.scores:
            self.go(at)
            self.scores[at] = self.progress(self.state), not (self.progress.excluded(self.state.at) or self.progress.hotter(self.state))
        return self.scores[at]

    def lands(self, i):
        """Hosts with a limit on arrivals that step i sends a VM to."""
        step = self.steps[i]
        if "to" in step:
            return [step["to"]] if step["to"] in self.limits.most else []
        return [h for h in self.back.get(i, ()) if h in self.limits.most]

    def ends(self, night, used, rest):
        """The first night by whose end the rest can be done, going by time alone. None if there is none."""
        if self.limits.windows is None:
            each = self.limits.each
            if rest <= each-used:
                return night
            return night+ceil((rest-(each-used))/each) if each else None
        ends, base = self.sums, self.sums[night]+used+rest
        i = bisect_left(ends, base)
        return max(night, i-1) if i < len(ends) else None

    def least(self):
        """Joins and nights that no schedule can beat, going by time alone."""
        end = self.ends(0, Fraction(0), sum(self.length))
        return None if end is None else (0, end+1)

    def run(self, until, below=None, width=None):
        """Return ((joins, nights), cuts), None if there is no schedule, or none as good as below. Raises TimeoutError.

        cuts lists each night's steps and whether the plan may stop there. With width, at
        most that many labels are followed per number of steps done, so None proves nothing.
        """
        every, total = (1 << len(self.steps))-1, sum(self.length)
        uneven = self.limits.windows is not None and len(set(self.limits.windows)) > 1
        tick, heaps, seen = count(), [[] for _ in range(len(self.steps)+1 if width else 1)], {}
        spent = {0: Fraction(0)}

        def push(at, night, used, joins, last, tonight, trail):
            end = self.ends(night, used, total-spent[at])
            if end is None or below and (joins, end+1) > below:
                return
            rows = seen.setdefault((at, night, tonight), [])
            if any(j <= joins and u <= used and l >= last for j, u, l in rows):
                return
            rows[:] = [(j, u, l) for j, u, l in rows if not (joins <= j and used <= u and last >= l)]
            rows.append((joins, used, last))
            heappush(heaps[at.bit_count() if width else 0], (joins, end, -at.bit_count(), self.score(at)[0], next(tick),
                            at, night, used, last, tonight, trail))
        # trail is a linked list of step numbers and of booleans that end a night.
        push(0, 0, Fraction(0), 0, self.score(0)[0], (), None)
        level = tried = 0
        while True:
            while level < len(heaps) and (not heaps[level] or tried == width):
                level, tried = level+1, 0
            if level == len(heaps):
                return None
            tried += 1
            if monotonic() > until:
                raise TimeoutError
            joins, end, _, now, _, at, night, used, last, tonight, trail = heappop(heaps[level])
            if at == every:
                cuts, row = [], ([], True)
                while trail:
                    x, trail = trail
                    if type(x) is bool:
                        cuts.append(row)
                        row = [], x
                    else:
                        row[0].insert(0, x)
                return (joins, night+1), [*cuts, row][::-1]
            window = self.limits.window(night)
            for i in self.ready(at):
                if used+self.length[i] > window:
                    continue
                more = tonight
                if self.limits.most:
                    if not self.free:
                        self.go(at | 1 << i)
                    more = tuple(sorted([*tonight, *self.lands(i)]))
                    if any(more.count(h) > self.limits.most[h] for h in set(more)):
                        continue
                to = at | 1 << i
                spent[to] = spent[at]+self.length[i]
                push(to, night, used+self.length[i], joins, last, more, (i, trail))
            if self.limits.window(night+1) is None:
                continue
            if trail and type(trail[0]) is not bool:
                good = now < last and self.score(at)[1]
                push(at, night+1, Fraction(0), joins+(not good), now if good else last, (), (good, trail))
            elif uneven:
                push(at, night+1, Fraction(0), joins, last, (), (not trail or trail[0], trail))


def nightly(snapshot, plan, spec, seconds=10):
    """Split a plan into nights. Return the receipt of check_nights with status and fewest.

    spec has minutes (per move), window (minutes per night, or a list with one
    entry per night), and optionally minutes_by_vm and arrivals_per_host. The
    search orders the moves so that as few nights as possible must be followed
    by another, then uses as few nights as possible. If the plan has steps, the moves
    of one VM keep their order. If they include a swap, all do.
    """
    m = Model(snapshot)
    require(not m.pools, "steps do not support pools")
    limits, until = Spec(m, spec), monotonic()+seconds
    receipt = check(snapshot, plan)
    steps = plan.get("steps")
    if steps is None:
        steps = _order(snapshot, plan, until=until)[0]
        require(steps is not None, "the plan has no direct order, so it needs steps")
    free = not any("swap" in step for step in steps)
    result = dict(snapshot_sha256=digest(snapshot), status="infeasible_unverified", fewest=False)
    if not steps:
        return result | dict(status="feasible", fewest=True, nights=[], together=[], plan=receipt, retired=plan["retired"])
    best = None
    try:
        best = Batches(m, limits, plan, steps, False).run(until)
        if free:
            search = Batches(m, limits, plan, steps, True)
            least = search.least()
            for width in 1, 10, 100:
                if best and best[0] == least:
                    break
                try:
                    best = search.run(min(until, monotonic()+seconds/6), best and best[0], width) or best
                except TimeoutError:
                    break
            if not best or best[0] != least:
                best = search.run(until, best and best[0]) or best
            result["fewest"] = best is not None
    except TimeoutError:
        result["timed_out"] = True
    if best is None:
        return result | (dict(status="unknown") if "timed_out" in result else {})
    nights = [dict(steps=[steps[i] for i in row], stop=stop) for row, stop in best[1]]
    return result | check_nights(snapshot, plan, spec, nights) | dict(status="feasible")
