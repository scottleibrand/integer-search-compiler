"""Loads that vary over time. Every limit holds at every time step, and a VM that
leaves frees what it used at that step, not its own peak.

A timed snapshot is a snapshot in which a VM's demand for a resource may be a
list with one amount per time step. host_load may give the measured load of a
host in the same way. What its VMs do not explain stays on the host.
"""
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import wraps
from math import ceil
from time import monotonic
from . import BadNumber, Model, State, changed, check, digest, number, readable, require
from .advice import explained
from .failures import recoveries, survive
from .tape import Tape

CHUNK = 24      # Time steps per check or Lean file.


def timed(snapshot):
    """The number of time steps of each resource that has them, or {} for an ordinary snapshot."""
    require(type(snapshot) is dict and type(snapshot.get("vms")) is dict and
            type(snapshot.get("host_load", {})) is dict, "invalid snapshot")
    found = {}
    rows = [*(vm.get("demand") for vm in snapshot["vms"].values() if type(vm) is dict), *snapshot.get("host_load", {}).values()]
    for row in rows:
        require(type(row) is dict, "invalid demand or host_load")
        for r, x in row.items():
            if type(x) is list:
                require(x and found.setdefault(r, len(x)) == len(x), f"{r}: every series needs the same number of time steps")
    require(len(set(found.values())) < 2, "every resource needs the same number of time steps")
    require(found or "host_load" not in snapshot, "host_load needs time series")
    return found


def label(r, t, n):
    return f"{r}@{t:0{len(str(n-1))}d}"


def other(h):
    """The stand-in for load that a host has but its VMs do not explain. It never moves."""
    return f"{h} (other load)"


def located(read):
    """If a number cannot be read, name every bad one in a series: the host or VM, the resource and the time step, which counts from 0."""
    @wraps(read)
    def reader(*args, **options):
        try:
            return read(*args, **options)
        except BadNumber:
            snapshot = next(x for x in args if type(x) is dict)
            series, bad = timed(snapshot), []
            for where, rows in (("host_load", snapshot.get("host_load", {})), ("vms", {v: vm.get("demand", {}) for v, vm in snapshot["vms"].items()})):
                for k, row in rows.items():
                    bad += [f"{where}: {k}: {r}: time step {t} of {len(row[r])}: {repr(x)[:60]}" for r in series if type(row.get(r)) is list for t, x in enumerate(row[r]) if not readable(x)]
            if not bad:
                raise
            more = f"\nand {len(bad)-10} more" if len(bad) > 10 else ""
            raise BadNumber("\n".join([f"bad values: {len(bad)}. Use nonnegative integers or exact decimal strings. Time steps count from 0", *bad[:10]])+more) from None
    return reader


@located
def at_steps(snapshot, steps=None, rules=()):
    """The ordinary snapshot in which each of these time steps of a resource is a resource of its own.

    It has those of the rules in end_percentiles that are given, from Tape.cut().
    """
    series = timed(snapshot)
    require(series, "no time series")
    n = next(iter(series.values()))
    steps = range(n) if steps is None else sorted(steps)
    measured = snapshot.get("host_load", {})
    require(not (measured and snapshot.get("retire")), "host_load does not support retire")

    def spread(row, turn=lambda x: x):
        """A value per resource, repeated for every step."""
        out = {}
        for r, x in row.items():
            out.update({label(r, t, n): turn(x) for t in steps} if r in series else {r: turn(x)})
        return out

    def pick(row, v):
        out = {}
        for r, x in row.items():
            if r not in series:
                out[r] = x
                continue
            # One number says nothing about when a VM frees its load.
            require(type(x) is list or snapshot["vms"][v].get("current") is None, f"{v}: {r} needs a time series, as the VM has a host")
            out.update({label(r, t, n): x[t] if type(x) is list else x for t in steps})
        return out
    vms = {v: vm | dict(demand=pick(vm["demand"], v)) for v, vm in snapshot["vms"].items()}
    hosts = snapshot["hosts"]
    require(type(hosts) is dict and all(type(row) is dict and row.keys() >= series.keys() for row in hosts.values()),
            "every host needs a capacity for every resource with time series")
    homes = {}
    for v, vm in snapshot["vms"].items():
        homes.setdefault(vm.get("current"), []).append(v)
    for h, row in measured.items():
        require(h in hosts and all(type(x) is list for x in row.values()), "host_load needs a known host and time series")
        require(other(h) not in vms, f"the VM name {other(h)} is taken")
        if h in snapshot.get("offline", []):
            continue
        rest = spread(dict.fromkeys(hosts[h], 0))
        for r, xs in row.items():
            for t in steps:
                known = sum(number(vms[v]["demand"][label(r, t, n)]) for v in homes.get(h, ()))
                rest[label(r, t, n)] = exact(max(0, number(xs[t])-known))
        vms[other(h)] = dict(service=other(h), current=h, eligible=[h], demand=rest)
    out = {k: x for k, x in snapshot.items() if k not in ("host_load", "end_percentiles")} | (dict(end_rules=list(rules)) if rules else {}) | dict(hosts={h: spread(row) for h, row in hosts.items()}, vms=vms)
    for k in ("soft_limits", "hard_limits", "end_limits", "arrival_limits"):
        if k in snapshot:
            out[k] = {h: spread(row) for h, row in snapshot[k].items()}
    if "host_failure" in snapshot:
        react = snapshot["host_failure"]
        require(type(react) is dict and type(react.get("down", [])) is list, "invalid host_failure")
        out["host_failure"] = react = react | dict(down=react.get("down", [])+[other(h) for h in measured if other(h) in vms])
        if "limits" in react:
            react["limits"] = {h: spread(row) for h, row in react["limits"].items()}
        if "takeover" in react:
            react["takeover"] = {s: list(spread(dict.fromkeys(rs))) for s, rs in react["takeover"].items()}
    if "departure_credit" in snapshot:
        out["departure_credit"] = spread(snapshot["departure_credit"])
    if "peak_resources" in snapshot.get("objective", {}):
        out["objective"] = snapshot["objective"] | dict(
            peak_resources=list(spread(dict.fromkeys(snapshot["objective"]["peak_resources"]))))
    goal = snapshot.get("objective", {})
    if "balance" in goal:       # The highest share at any time step counts.
        aims = goal["balance"]
        require(type(aims) is dict and all(type(x) is dict and type(x.get("of", [])) is list and type(x.get("guest", {})) is dict for x in aims.values()), "invalid balance")
        out["objective"] = out["objective"] | dict(balance={
            k: x | (dict(guest=spread(x["guest"])) if "guest" in x else dict(of=list(spread(dict.fromkeys(x.get("of", [k])))))) for k, x in aims.items()})
    names = [k for r in hosts[next(iter(hosts))] for k in ([label(r, t, n) for t in steps] if r in series else [r])]
    require(len(set(names)) == len(names), "a resource name clashes with a time step")
    return out


def exact(x):
    """An exact amount as an integer or decimal string. Sums of decimals always have one."""
    x = number(0)+x
    if x.denominator == 1:
        return int(x)
    places = next(k for k in range(1, 1000) if 10**k % x.denominator == 0)
    whole = x*10**places
    return f"{int(whole)//10**places}.{int(whole)%10**places:0{places}d}"


def whole(snapshot, plan):
    """The plan with the load that never moves."""
    return plan | dict(assign=plan["assign"] | {other(h): h for h in snapshot.get("host_load", {})
                                                if h not in snapshot.get("offline", [])})


def bare(snapshot, plan):
    gone = {other(h) for h in snapshot.get("host_load", {})}
    return plan | dict(assign={v: h for v, h in plan["assign"].items() if v not in gone})


def chunks(snapshot, size=CHUNK):
    n = next(iter(timed(snapshot).values()))
    return [range(i, min(n, i+size)) for i in range(0, n, size)]


def broken(snapshot, plan, tape=None, until=float("inf")):
    """Time steps at which the plan breaks a rule, with the reason: the worst step of each limit that is exceeded."""
    tape = tape or Tape(snapshot)
    plan = whole(snapshot, plan)
    if not tape.supported:
        return one_by_one(snapshot, plan, until)
    try:
        timeless(snapshot, plan, tape)
    except ValueError as e:
        return {0: str(e)}
    bad = exceeded(tape, plan)[0]
    if not bad and "recovery" in plan:      # Whether the hosts given there are allowed.
        try:
            check(at_steps(snapshot, {0}), plan)
        except ValueError as e:
            return {0: str(e)}
    return bad


def timeless(snapshot, plan, tape):
    """check() for the rules that do not depend on time, with room for any load that does."""
    plain = {k: x for k, x in at_steps(snapshot, {0}).items() if k != "host_failure"}
    names = set(tape.names.values())
    zero = {v: vm | dict(demand={r: 0 if r in names else x for r, x in vm["demand"].items()}) for v, vm in plain["vms"].items()}
    check(plain | dict(vms=zero), {k: x for k, x in plan.items() if k != "recovery"})


def exceeded(tape, plan):
    """({time step: reason}, final loads, peaks, tightest) for a plan that keeps the other rules."""
    bad, load, top = tape.follow(plan)
    tight = {}
    if tape.m.failure and not bad:
        bad, tight = tape.failures(plan, load, plan.get("recovery", {}))
    return bad, load, top, tight


def one_by_one(snapshot, plan, until=float("inf")):
    """Up to one time step per chunk at which check() refuses the plan, with the reason. Slow, but it knows every rule."""
    def why(steps):
        if monotonic() >= until:
            raise TimeoutError("time ran out while a plan was checked")
        try:
            check(at_steps(snapshot, steps), plan)
        except ValueError as e:
            return str(e)
    found = {}
    for steps in chunks(snapshot):
        reason = why(steps)
        while reason and len(steps) > 1:
            half = len(steps)//2
            first = why(steps[:half])
            steps, reason = (steps[:half], first) if first else (steps[half:], why(steps[half:]) or reason)
        if reason:
            found[steps[0]] = reason
    return found


def settle(snapshot, plan, tape=None, until=float("inf")):
    """The plan with one host per VM that starts again after a failure, for all time steps together."""
    if "host_failure" not in snapshot or "recovery" in plan:
        return plan
    tape, used = tape or Tape(snapshot), {0}
    while True:
        if monotonic() >= until:
            raise TimeoutError("time ran out while a plan was checked")
        try:
            m, entire = Model(at_steps(snapshot, used)), whole(snapshot, plan)
            done = plan | dict(recovery=recoveries(m, entire["assign"], entire["retired"]))
        except ValueError as e:
            raise ValueError(f"time step{'s'*(len(used) > 1)} {', '.join(map(str, sorted(used)))}: {e}") from None
        bad = exceeded(tape, whole(snapshot, done))[0] if tape.supported else one_by_one(snapshot, whole(snapshot, done), until)
        if not bad:
            return done
        require(not bad.keys() <= used, explain(bad))
        used |= bad.keys()


def explain(bad):
    return "; ".join(f"time step {t}: {why}" for t, why in sorted(bad.items()))


def check_series(snapshot, plan):
    """check() at every time step. The receipt gives each host's highest loads instead of all of them."""
    return _receipt(snapshot, plan, Tape(snapshot))


def daily(total):
    """How many time steps seem to be a day: of the usual numbers, the one at which the load repeats best. None if it does not repeat."""
    import numpy as np
    best = None
    for d in 24, 48, 96, 144, 288, 1440:
        if 2*d <= len(total):
            x, y = total[:-d]-total[:-d].mean(), total[d:]-total[d:].mean()
            both = float(np.sqrt((x*x).sum()*(y*y).sum()))
            same = float((x*y).sum())/both if both else 0
            if same > .3 and (best is None or same > best[0]+.05):
                best = same, d
    return best and best[1]


def jumps(tape, near=12, most=10):
    """Stretches of time in which half of the hosts or more, and at least 3, are far above what they have around that time.

    Something that runs everywhere at once looks like that, and so do missing samples. "Far" is a tenth of the capacity, and six times what the
    host usually strays. What also happens at that time on most other days is likely real, so it comes last. Before that, most hosts come first.
    """
    try:
        import numpy as np
    except ImportError:
        return []
    hosts, tall, rise, total = list(tape.m.hosts), {}, {}, 0
    if tape.n < 2*near+1 or len(hosts) < 3:
        return []
    for r in tape.series:
        size = np.array([float(tape.cap[h, r]) for h in hosts])
        load = np.array([tape.start[h, r] for h in hosts], dtype=float)/np.where(size > 0, size, 1)[:, None]
        wide = np.lib.stride_tricks.sliding_window_view(np.pad(load, ((0, 0), (near, near)), mode="reflect"), 2*near+1, axis=1)
        above = load-np.median(wide, axis=2)
        tall[r] = (above > np.maximum(.1, 6*np.median(abs(above), axis=1))[:, None]).sum(axis=0)
        rise[r], total = above.mean(axis=0), total+load.sum(axis=0)
    count, day, found, seen = np.max([*tall.values()], axis=0), daily(total), [], set()
    for t in sorted(np.flatnonzero(count >= max(3, len(hosts)/2)).tolist(), key=lambda t: (-count[t], -max(xs[t] for xs in rise.values()), t)):
        if t in seen:
            continue
        r = max(tall, key=lambda r: (tall[r][t], rise[r][t]))
        first = last = t        # The steps beside it that also stand out belong to it.
        while first > 0 and rise[r][first-1] >= rise[r][t]/3:
            first -= 1
        while last < tape.n-1 and rise[r][last+1] >= rise[r][t]/3:
            last += 1
        seen |= {*range(first, last+1)}
        row = dict(time_step=t, first=first, last=last, hosts=int(count[t]), resources=sorted(k for k in tall if tall[k][t] >= max(3, len(hosts)/2)))
        if day:
            others = [u for u in range(t % day, tape.n, day) if u != t]
            row.update(days=len(others), same_on=sum(bool(rise[r][max(0, u-1):u+2].max() >= rise[r][t]/2) for u in others))
        found.append(row)
    return sorted(found, key=lambda x: (2*x.get("same_on", 0) > x.get("days", 0), -x["hosts"], x["time_step"]))[:most]


def doubts(tape):
    """What looks wrong in the input, for a result, or nothing. It is worked out once for a tape."""
    if not hasattr(tape, "doubts"):
        from .inputs import warnings
        found = warnings(tape.snapshot, tape)
        tape.doubts = suspect(tape) | (dict(input_warnings=found) if found else {})
    return tape.doubts


def suspect(tape):
    """That warning, or nothing."""
    found = jumps(tape)
    return dict(many_hosts_jump=dict(of=len(tape.m.hosts), steps=found, note="In these stretches many hosts are far above their load around that time at once. Check that no samples are missing there, "
                                     "first where nearly all hosts are in it and other days do not have it (same_on, of so many days)")) if found else {}


def busiest(tape):
    """The busiest time of every host, to begin with."""
    return {max(range(tape.n), key=tape.start[h, r].__getitem__) for h in tape.m.hosts for r in tape.series}


def accepted(accept, snapshot, plan, steps=None):
    """Whether the caller's accept() takes a plan. It sees what it gets during a search: a time series by its steps, one resource each."""
    if timed(snapshot):
        plan, snapshot = whole(snapshot, plan), at_steps(snapshot, steps)
    small, plan = ({k: x for k, x in y.items() if k not in ("host_failure", "recovery")} for y in (snapshot, plan))
    try:
        receipt = check(small, plan)
    except ValueError:
        return False
    return accept(deepcopy(plan), receipt) is True


def _receipt(snapshot, given, tape, until=float("inf"), brief=False):
    """brief leaves out the check of host failures by check(), which can take long, and any report on them."""
    plan = given
    if "host_failure" in snapshot and "recovery" not in plan:
        first = broken({k: x for k, x in snapshot.items() if k != "host_failure"}, plan)
        require(not first, explain(first))
        plan = settle(snapshot, plan, tape, until)
    entire = whole(snapshot, plan)
    if not tape.supported:
        bad = one_by_one(snapshot, entire, until)
        require(not bad, explain(bad))
        receipt, top, tight = check(at_steps(snapshot), entire), peaks(snapshot, plan), {}
    else:
        timeless(snapshot, entire, tape)
        bad, load, top, tight = exceeded(tape, entire)
        require(not bad, explain(bad))
        # check() judges the plan too, at the time steps that decide the peak.
        m = tape.m
        hosts = set(m.hosts)
        steps = {0, tape.busiest(load, hosts, tape.names.values())}
        if m.changed_only:
            still = [k for k in load if load[k] != tape.start[k] and m.keep[tape.names[k[1]]]]
            hosts = set(changed(m, entire["assign"])) | {h for h, _ in still}
            steps |= {next(t for t in range(tape.n) if load[k][t] != tape.start[k][t]) for k in still}
        steps |= {tape.busiest(load, hosts, m.peak_resources)}
        steps |= {max(late, key=lambda t: tape.start[k][t]) for k, late in tape.over.items()}
        judged = at_steps(snapshot, steps-{None})
        if brief:
            judged, entire = [{k: x for k, x in y.items() if k not in ("host_failure", "recovery")} for y in (judged, entire)]
        receipt = check(judged, entire)
        for f, (share, row) in tight.items() if not brief else ():
            now = receipt["host_failures"][f].get("tightest")
            if now is None or share >= _share(now):
                receipt["host_failures"][f]["tightest"] = row
        if m.balance:
            receipt["balance"], _ = tape.balance(load, receipt["loads"], receipt.get("sequence_cost", receipt.get("cost", receipt["moves"])))
        if m.targets:
            missed = tape.unmet(load)
            receipt["targets"] = dict(met=[h for h in m.targets if h not in missed], unmet=[h for h in m.targets if h in missed])
        for x in tape.rules:
            from .percentiles import report
            row = report(x, [load[x.host, x.resource][t] for t in x.steps])
            rows = receipt.setdefault("end_percentiles", {}).setdefault(x.host, {})
            if type(snapshot["end_percentiles"][x.host][x.resource]) is list:
                rows.setdefault(x.resource, []).append(row)
            else:
                rows[x.resource] = row
    receipt.pop("loads")
    receipt.pop("loads_by_split", None)
    n = tape.n
    back = {label(r, t, n): (r, t) for r in tape.series for t in range(n)}
    for row in receipt.get("host_failures", {}).values():
        if "tightest" in row and row["tightest"]["resource"] in back:
            row["tightest"]["resource"], row["tightest"]["time_step"] = back[row["tightest"]["resource"]]
    return receipt | dict(snapshot_sha256=digest(snapshot), plan_sha256=digest(given), time_steps=n, peaks=top)


def _share(row):
    return Fraction(row["load"])/Fraction(row["limit"]) if Fraction(row["limit"]) else Fraction(0)


def peaks(snapshot, plan):
    """For each host that changes, the highest load at the start, after any step and at the end.

    Each is a pair of the load and its time step. Without steps, `during` is left
    out. Resources without time series have no time step.
    """
    m = Model(at_steps(snapshot))
    if m.pools:
        return {}
    series = timed(snapshot)
    n = next(iter(series.values()))
    plan = whole(snapshot, plan)
    names = {r: [(label(r, t, n), t) for t in range(n)] if r in series else [(r, None)]
             for r in next(iter(snapshot["hosts"].values()))}

    def top(row, r):
        x, t = max(((row[k], t) for k, t in names[r]), key=lambda p: p[0])
        return dict(load=exact(x)) | (dict(time_step=t) if t is not None else {})
    state, out = State(m, plan["retired"]), {}
    changed = {h for v, g in plan["assign"].items() if g != m.current[v] for h in (g, m.current[v])}

    def note(kind, hosts):
        for h in hosts & state.load.keys():
            for r in names:
                now = top(state.load[h], r)
                row = out.setdefault(h, {}).setdefault(r, {})
                if kind not in row or number(now["load"]) > number(row[kind]["load"]):
                    row[kind] = now
    walk = plan["steps"] if "steps" in plan else [dict(vm=v, to=h) for v, h in plan["assign"].items() if h != m.current[v]]
    for step in walk:
        changed |= {step["to"]} if "to" in step else set()
    note("start", changed)
    kinds = ["during"] if "steps" in plan else []
    for kind in kinds:
        note(kind, changed)
    for step in walk:
        moves = [(step["vm"], step["to"])] if "to" in step else [
            (step["swap"][0], state.at[step["swap"][1]]), (step["swap"][1], state.at[step["swap"][0]])]
        for v, h in moves:
            state.put(v, h)
        for kind in kinds:
            note(kind, {h for _, h in moves})
    note("end", changed)
    return dict(sorted(out.items()))


def overcounted(snapshot, tape=None):
    """By how much the VMs of a host add up to more than its measured load, at worst."""
    tape, out = tape or Tape(snapshot), {}
    for h, row in snapshot.get("host_load", {}).items():
        for r, xs in row.items():
            if (h, r) in tape.start:    # Where the VMs add up to more, that is the load.
                more = max(Fraction(x, tape.unit[r])-number(y) for x, y in zip(tape.start[h, r], xs))
                if more > 0:
                    out.setdefault(h, {})[r] = exact(more)
    return out


@explained
def propose_series(snapshot, seconds=60, *, start=(), _start=None, _tape=None, _floor=None, **options):
    """propose() for a timed snapshot.

    It searches with a few time steps, checks the plan at all of them, and adds those that
    it breaks. Steps left out only remove limits. So if no plan fits the steps used,
    none fits them all, and a best plan for them that passes everywhere is best.
    The result has the time_steps_used, and overcounted if VMs add up to more than host_load.
    start is a list of plans with steps, such as one per target. With targets, the search goes on from them. The result says in
    `start` for each how many targets it meets, or why it cannot be used.
    """
    from .advice import by_step, where_stuck
    from .quick import quick, standstill
    from .solve import Search, plainly, propose
    require(options.get("_cuts") is None, "unsupported option")
    until, series = monotonic()+seconds, timed(snapshot)
    require(series, "no time series")
    n = next(iter(series.values()))
    entered, spent, slow = monotonic(), Counter(), Counter()

    def clock(stage, f, *args, **more):
        began = monotonic()
        try:
            return f(*args, **more)
        finally:
            spent[stage] += monotonic()-began
    tape = _tape or clock("reading", Tape, snapshot)      # A caller may have read it, and may have a bound.
    m = tape.m
    used = busiest(tape)
    extra = dict(time_steps=n)
    ticks = tape.busy()     # The time steps of each rule in end_percentiles that the search sees.
    more = overcounted(snapshot, tape)
    if more:
        extra["overcounted"] = more
    extra |= clock("reading", doubts, tape)
    fast = None
    if not _start:
        fast, takers, still = standstill(snapshot, m, tape)
        extra |= takers
        if still and (options.get("executable") or options.get("extra_moves") or options.get("accept") or m.brim):
            part = {k: x for k, x in snapshot.items() if k != "arrival_limits"}
            other = propose_series(part, min(3, seconds/20), workers=options.get("workers", 1)) if "plan" in still else {}
            if any(h != m.current[v] for v, h in other.get("plan", dict(assign={}))["assign"].items()):
                seen = used | set(other["time_steps_used"])
                still["fits_without_order"] = dict(assign=other["plan"]["assign"], retired=[], unplaced=[], **where_stuck(
                    Model(at_steps(snapshot, seen)), whole(snapshot, other["plan"])))
                still = by_step(still, {label(r, t, n): (r, t) for r in series for t in seen})
            return still | extra | dict(seconds=dict(total=round(monotonic()-entered, 3)))

    floor = _floor      # No plan has a lower score. Time steps that were left out can only raise it.
    noted = None        # What the search last said about a layout without an order.
    best, good, weight, checked, late, done = None, None, Search(m, 1).weight, 0, False, False
    try:
        # Without a better plan, leaving everything as it is may do.
        if _start or not m.retire and not m.pools and all(h is not None or v in m.optional for v, h in m.current.items()):
            stay = bare(snapshot, _start or dict(assign={v: h for v, h in m.current.items() if h is not None}, retired=[]))
            try:
                stay = clock("checking", settle, snapshot, stay, tape, until)
                now = clock("checking", _receipt, snapshot, stay, tape, until, True)
                good = stay
            except ValueError:
                pass
    except TimeoutError:
        late = True
    once, each = spent["checking"], 0       # What it takes to check a plan.
    fewest, cheapest = [Fraction(0)], {}     # Bounds on what is left out, and on the cost of plans that leave out so much.
    if m.targets and tape.supported:        # What has to leave each target gives bounds that need no search.
        from .percentiles import leaving
        if not hasattr(tape, "leaving"):
            tape.leaving = {h: clock("bound", leaving, tape, h) for h in m.targets}
            for x in tape.rules:
                if x.host in tape.leaving:
                    x.needs = tape.leaving[x.host][0] if tape.leaving[x.host] else len(m.vms)+1
        can = [x for x in tape.leaving.values() if x]
        counts, costs = sorted(n for n, _ in can), sorted(Fraction(ceil(c-1e-6)) for _, c in can)
        fewest[0] = Fraction(len(m.targets)-max(i for i in range(len(can)+1) if m.max_moves is None or sum(counts[:i]) <= m.max_moves))
        cheapest = {Fraction(len(m.targets)-i): sum(costs[:i], Fraction(0)) for i in range(len(can)+1)}
    require(not start or m.targets and not _start, "start needs targets")
    known = []
    if start:
        extra["start"] = []
        for plan in start:
            began = monotonic()
            try:
                plan = bare(snapshot, plan)
                steps = plan.get("steps", ())
                require(all(x.keys() == {"vm", "to"} for x in steps) and {x["vm"] for x in steps} == {v for v, h in plan["assign"].items() if h != m.current.get(v)}
                        and len({x["vm"] for x in steps}) == len(steps), "it has to have steps that move each VM once")
                plan = clock("checking", settle, snapshot, plan, tape, float("inf"))
                first = clock("checking", _receipt, snapshot, plan, tape, float("inf"), True)
            except (KeyError, TypeError, AttributeError, ValueError) as e:
                extra["start"].append(dict(error=str(e) or "not a plan"))
                continue
            each = max(each, monotonic()-began)
            extra["start"].append(dict(met=first["targets"]["met"], cost=first.get("cost", first["moves"])))
            known.append((plan, first))
    if not _start and not late and (m.targets or not good and (m.ends or tape.rules)):
        from .quick import Quick
        fast = fast or Quick(m, tape)
        top = (len(now["targets"]["unmet"]), now.get("cost", now["moves"])) if good and m.targets else None
        for plan, first in known:
            mark = len(first["targets"]["unmet"]), first.get("cost", first["moves"])
            if (top is None or mark < top) and (not options.get("accept") or accepted(options["accept"], snapshot, plan, used)):
                good, top = plan, mark
        plans = fast.relieved(monotonic()+(until-monotonic())/(2 if len(m.targets) > 2 else 3), known=[x["steps"] for x, _ in known]) if fast.ok else iter(())
        while True:
            plan = clock("quick", next, plans, None)
            if plan is None:
                break
            if top and fast.met is not None and (len(m.targets)-fast.met, sum(m.cost[x["vm"]] for x in plan["steps"])) >= top:
                continue
            began = monotonic()
            try:
                plan = clock("checking", settle, snapshot, bare(snapshot, plan), tape, until)
                first = clock("checking", _receipt, snapshot, plan, tape, until, True)
            except ValueError:
                continue
            except TimeoutError:
                break
            finally:
                each = max(each, monotonic()-began)
            mark = len(first.get("targets", {}).get("unmet", ())), first.get("cost", first["moves"])
            if (top is None or mark < top) and (not options.get("accept") or accepted(options["accept"], snapshot, plan, used)):
                good, top = plan, mark
    # Time to check a plan at every time step, and for one last check with every host failure.
    spare, last = max(once, each), 0
    if m.failure and m.failure.hosts and good:
        began, entire = monotonic(), whole(snapshot, good)
        f = m.failure.hosts[0]
        survive(m, entire["assign"], [], f, entire["recovery"].get(f))
        last = 2.5*len(m.failure.hosts)*(monotonic()-began)
    elif m.failure:
        last = 1.5*len(m.failure.hosts)*len(m.vms)*2e-4

    def score(found):
        x = found["receipt"]
        if m.targets:
            return len(x["targets"]["unmet"]), *((Fraction(x["balance"]["value"]), x.get("cost", x["moves"])) if m.balance else (x.get("cost", x["moves"]), Fraction(x["peak"])))
        if m.balance:
            return sum(weight[v] for v in x.get("unplaced", ())), Fraction(x["balance"]["value"]), x.get("cost", x["moves"])
        return sum(weight[v] for v in x.get("unplaced", ())), x.get("cost", x["moves"]), Fraction(x["peak"])

    def mark(plan):
        return score(dict(receipt=_receipt(snapshot, plan, tape, float("inf"), True)))[:2]

    def finish(result):
        if m.targets and not m.balance and "receipt" in result and "objectives" not in result:
            x = result["receipt"]
            result = result | dict(objectives=[dict(name=k, value=str(v), at_least=None, proven=False) for k, v in (
                ("targets", len(x["targets"]["unmet"])), ("cost", x.get("cost", x["moves"])), ("peak", x["peak"]))])
        if not m.balance and result.get("objectives"):
            rows = [dict(x) for x in result["objectives"]]
            *before, cost = [x for x in rows if x["name"] != "peak"]
            for x in before:
                x["at_least"] = str(min(fewest[0], Fraction(x["value"])))
                x["proven"] = fewest[0] >= Fraction(x["value"])
            low = cheapest.get(Fraction(before[0]["value"]) if before else 0)
            if low is not None and all(x["proven"] for x in before):
                cost.update(at_least=str(min(low, Fraction(cost["value"]))), proven=low >= Fraction(cost["value"]))
            result = result | dict(objectives=rows)
        elif m.targets and result.get("objectives"):
            first, *rest = result["objectives"]
            low = max(fewest[0], Fraction(first["at_least"] or 0))
            result = result | dict(objectives=[first | dict(at_least=str(min(low, Fraction(first["value"]))), proven=low >= Fraction(first["value"])), *rest])
        if "receipt" in result and m.failure:
            result["receipt"] = clock("receipt", _receipt, snapshot, result["plan"], tape)
        times = Counter({k: x for k, x in spent.items() if k != "total"})
        times["total"] = monotonic()-entered
        result = result | extra | dict(time_steps_used=sorted(used), seconds={k: round(x, 3) for k, x in times.items()})
        result.update((k, x) for k, x in slow.items() if x)
        if not result["status"].startswith("infeasible") and not result.get("proven_optimal"):
            if not done:
                result["stopped"] = "time limit"
            result["plans_checked"] = checked
        if m.balance and "receipt" in result:
            from .balance import bounded
            result = bounded(m, result, floor, tape)
        if noted and result["status"] == "unknown":
            result["fits_without_order"] = noted
        names = {label(r, t, n): (r, t) for r in series for t in used}
        return by_step(plainly(snapshot, result), names)

    def search(share):
        nonlocal noted, floor
        found = propose(at_steps(snapshot, used, tape.cut(ticks)), max(0, share), _start=whole(snapshot, good) if good else None, _brief=True, **options)
        for k, x in found.pop("seconds", {}).items():
            if k != "total":
                spent[k] += x
        noted = found.get("fits_without_order", noted)
        first = next(iter(found.get("objectives", ())), {})
        if first.get("name") == "balance" and first["at_least"] is not None:
            floor = max(floor or 0, Fraction(first["at_least"]))
        # A search sees some time steps only, so its plans have fewer rules to keep. What it proves of their cost holds for the others too.
        rows = found.get("objectives", ())
        if not m.balance and rows:
            *before, cost = [x for x in rows if x["name"] != "peak"]
            for x in before:
                fewest[0] = max(fewest[0], Fraction(x["at_least"] or 0))
            if cost["at_least"] is not None and all(x["proven"] for x in before):
                k = Fraction(before[0]["value"]) if before else 0
                cheapest[k] = max(cheapest.get(k, 0), Fraction(cost["at_least"]))
        slow["solver_overruns"] += found.pop("solver_overruns", 0)
        return found
    ordered = options.get("executable") or options.get("extra_moves")
    asked = options.get("accept")
    if callable(asked) and tape.supported and not m.failure:
        def first(plan, receipt):       # A plan that fails at a time step the search does not see is not worth asking about. The next round has that step.
            return True if exceeded(tape, whole(snapshot, bare(snapshot, plan)))[0] else asked(plan, receipt)
        options = options | dict(accept=first)

    def started(plan, until=until):
        """A result for a plan that was not searched for here, or None if it needs steps and has none."""
        if ordered and "steps" not in plan:
            if any(h != m.current.get(v) for v, h in plan["assign"].items()):
                return None
            plan = plan | dict(steps=[])
        if not ordered:
            plan = {k: x for k, x in plan.items() if k != "steps"}
        return dict(status="feasible", snapshot_sha256=digest(snapshot), proven_optimal=False, plan=plan,
                    receipt=clock("receipt", _receipt, snapshot, plan, tape, until, True))
    accept = asked
    if m.balance and not late:
        try:
            best = good and started(good)
            half = monotonic()+(until-monotonic())/2
            for _, plan in clock("quick", quick, m, monotonic()+(until-monotonic())/6, tape, q=fast) if not _start else ():
                if monotonic() >= half:
                    break
                try:
                    now = started(clock("checking", settle, snapshot, bare(snapshot, plan), tape, half), half)
                except ValueError:
                    continue
                if accept and not accepted(accept, snapshot, plan, used):
                    continue
                if not best or score(now) < score(best):
                    best, good = now, now["plan"]
                    if tape.supported:      # The search has to see the time steps that decide this plan.
                        used |= tape.balance(tape.follow(whole(snapshot, good))[1], None, 0)[1]
                break
        except TimeoutError:
            pass
    if m.balance and not late and _floor is None:
        from .relaxed import relaxed
        goal = best and Fraction(best["receipt"]["balance"]["value"])
        low = clock("bound", relaxed, m, monotonic()+min(20, (until-monotonic())/8), tape, goal)
        floor = low and low[0]
    found = None
    while not late:
        left = until-monotonic()-3*spare-last
        if left <= 0 and (found is not None or good) or best and left < seconds/20:
            break
        # Later rounds may need more time steps, or improve on this plan.
        found = search(left if left < seconds/8 else left/4 if m.targets else left*2/3)
        if found["status"] != "feasible":
            if found["status"].startswith("infeasible"):
                return finish(found)
            if left < seconds/8:
                break
            continue
        plan, began = bare(snapshot, found["plan"]), monotonic()
        try:
            entire = whole(snapshot, plan)
            bad = clock("checking", exceeded, tape, entire)[0] if tape.supported else clock(
                "checking", one_by_one, snapshot, entire, until)
            if bad:
                wider = tape.widen(ticks)
                rules = {late[0] for late in tape.hit.values()}
                require(wider or not bad.keys()-rules <= used, "a plan failed at a time step that it was made for")
                used |= bad.keys()-rules
                continue
            receipt = clock("checking", _receipt, snapshot, plan, tape, until, True)
        except TimeoutError:
            break
        finally:
            spare = max(spare, monotonic()-began)
        checked += bool(receipt["moves"] or any(m.current.get(v) is None for v in plan["assign"]))
        def height(x):
            return x["balance"]["value"] if m.balance else x["peak"]
        peak, proven = height(found["receipt"]), found.get("proven_optimal")
        now = found | dict(plan=plan, receipt=receipt, snapshot_sha256=digest(snapshot))
        if m.targets and receipt["targets"] != found["receipt"]["targets"]:
            # A target is missed at time steps that the search did not see.
            missed = tape.unmet(tape.follow(entire)[1])
            wider = tape.widen(ticks)
            more = {t for h, row in missed.items() if h not in found["receipt"]["targets"]["unmet"] for r, t in row.items() if t is not None and not any(
                (tape.rules[i].host, tape.rules[i].resource) == (h, r) for i in tape.hit)}
            require(wider or not more <= used, "a target was missed at a time step that the plan was made for")
            used |= more
            unproved(now)
            if not best and good and not m.balance and mark(good) < score(now)[:2]:
                continue        # The plan to begin with is better.
            if not best or score(now) < score(best):
                best, good = now, plan
            continue
        if m.balance:
            if proven and height(receipt) == peak:
                return finish(now)      # The best at these time steps, and no worse at the others.
            if height(receipt) != peak:
                unproved(now)
                # Include the time steps that make the difference.
                used |= tape.balance(tape.follow(entire)[1], None, 0)[1] if tape.supported else {
                    x["time_step"] for row in receipt["balance"]["resources"].values() for x in row.values() if "time_step" in x}
            if not best or score(now) < score(best):
                best, good = now, plan
            continue
        if best and (score(now), not proven) >= (score(best), not best.get("proven_optimal")):
            if not proven:
                continue
            done = True
            break       # Equal but for the peak, and that is higher at a step that was left out.
        best, good = now, plan
        if height(receipt) != peak:
            unproved(best)      # The peak was bounded at fewer time steps than it is measured at.
        elif proven:
            return finish(best)
        if not proven:
            continue
        # The peak at another time step is higher, so include it.
        load = tape.follow(entire)[1]
        hosts = receipt["peaks"].keys() if m.changed_only else m.hosts
        t = tape.busiest(load, hosts, m.peak_resources)
        if t is None or t in used:
            continue
        used.add(t)
    if best is None and good:
        best = started(good, float("inf"))
    return finish(best or dict(status="unknown", reason="time ran out before any plan was checked at every time step"))


def unproved(result):
    """The peak was bounded at fewer time steps than it is measured at."""
    result["proven_optimal"] = False
    for row in result.get("objectives", ()):
        if row["name"] == "peak":
            row.update(value=result["receipt"]["peak"], proven=False)
        elif row["name"] == "balance":
            row.update(value=result["receipt"]["balance"]["value"], proven=False)
        elif row["name"] == "targets":
            row.update(value=str(len(result["receipt"]["targets"]["unmet"])), proven=False)
        elif row["name"] == "cost" and ("balance" in result["receipt"] or "targets" in result["receipt"]):
            row.update(at_least=None, proven=False)


def replays(snapshot, plan, size=CHUNK):
    """Lean sources that together check the plan at every time step, size steps in each."""
    from .proof import replay
    plan = settle(snapshot, plan)
    entire, shares = whole(snapshot, plan), None
    if "balance" in snapshot.get("objective", {}):
        tape = Tape(snapshot)
        end = check(at_steps(snapshot, {0}), entire)["loads"]
        shares = tape.shares(tape.follow(entire)[1], end)[0]
    if "end_percentiles" in snapshot:
        from .percentiles import source
        tape = Tape(snapshot)
        extra = source(snapshot, bare(snapshot, plan), tape)
        if extra:
            yield extra
    for steps in chunks(snapshot, size):
        yield replay(at_steps(snapshot, steps), entire, shares=shares)


def nightly_series(snapshot, plan, spec, seconds=10):
    """nightly() with every limit and stop judged at every time step."""
    from .nights import nightly
    result = nightly(at_steps(snapshot, None, Tape(snapshot).rules), whole(snapshot, plan), spec, seconds)
    result.pop("plan", None)
    return result | dict(snapshot_sha256=digest(snapshot))
