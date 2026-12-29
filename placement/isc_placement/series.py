"""Loads that vary over time. Every limit holds at every time step, and a VM that
leaves frees what it used at that step, not its own peak.

A timed snapshot is a snapshot in which a VM's demand for a resource may be a
list with one amount per time step. host_load may give the measured load of a
host in the same way. What its VMs do not explain stays on the host.
"""
from fractions import Fraction
from time import monotonic
from . import Model, State, check, digest, number, require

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


def at_steps(snapshot, steps=None):
    """The ordinary snapshot in which each of these time steps of a resource is a resource of its own."""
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
    out = {k: x for k, x in snapshot.items() if k != "host_load"} | dict(hosts={h: spread(row) for h, row in hosts.items()}, vms=vms)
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


def broken(snapshot, plan):
    """Up to one time step per chunk at which the plan breaks a rule, with the reason."""
    plan = whole(snapshot, plan)

    def why(steps):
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


def settle(snapshot, plan):
    """The plan with one host per VM that starts again after a failure, for all time steps together."""
    if "host_failure" not in snapshot or "recovery" in plan:
        return plan
    if broken({k: x for k, x in snapshot.items() if k != "host_failure"}, plan):
        return plan
    used = {0}
    while True:
        try:
            receipt = check(at_steps(snapshot, used), whole(snapshot, plan))
        except ValueError as e:
            raise ValueError(f"time step{'s'*(len(used) > 1)} {', '.join(map(str, sorted(used)))}: {e}") from None
        done = plan | dict(recovery={f: x["restart"] for f, x in receipt["host_failures"].items()})
        bad = broken(snapshot, done)
        if not bad:
            return done
        require(not bad.keys() <= used, "; ".join(f"time step {t}: {why}" for t, why in bad.items()))
        used |= bad.keys()


def check_series(snapshot, plan, _checked=False):
    """check() at every time step. The receipt gives each host's highest loads instead of all of them."""
    given, plan = plan, settle(snapshot, plan)
    bad = {} if _checked else broken(snapshot, plan)
    if bad:
        raise ValueError("; ".join(f"time step {t}: {why}" for t, why in bad.items()))
    full = at_steps(snapshot)
    receipt = check(full, whole(snapshot, plan))
    receipt.pop("loads")
    receipt.pop("loads_by_split", None)
    receipt.update(snapshot_sha256=digest(snapshot), plan_sha256=digest(given))
    series = timed(snapshot)
    n = next(iter(series.values()))
    back = {label(r, t, n): (r, t) for r in series for t in range(n)}
    for row in receipt.get("host_failures", {}).values():
        if "tightest" in row and row["tightest"]["resource"] in back:
            row["tightest"]["resource"], row["tightest"]["time_step"] = back[row["tightest"]["resource"]]
    return receipt | dict(time_steps=next(iter(timed(snapshot).values())), peaks=peaks(snapshot, plan))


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


def overcounted(snapshot):
    """By how much the VMs of a host add up to more than its measured load, at worst."""
    n, out = next(iter(timed(snapshot).values())), {}
    for h, row in snapshot.get("host_load", {}).items():
        here = [vm["demand"] for vm in snapshot["vms"].values() if vm.get("current") == h]
        for r, xs in row.items():
            more = max(sum(number(d[r][t]) for d in here)-number(xs[t]) for t in range(n))
            if more > 0:
                out.setdefault(h, {})[r] = exact(more)
    return out


def propose_series(snapshot, seconds=60, **options):
    """propose() for a timed snapshot.

    It searches with a few time steps, checks the plan at all of them, and adds those that
    it breaks. Steps left out only remove limits. So if no plan fits the steps used,
    none fits them all, and a best plan for them that passes everywhere is best.
    The result has the time_steps_used, and overcounted if VMs add up to more than host_load.
    """
    from .solve import Search, propose
    require(options.get("_cuts") is None and options.get("_start") is None, "unsupported option")
    until, series = monotonic()+seconds, timed(snapshot)
    require(series, "no time series")
    n = next(iter(series.values()))
    # Start with the busiest time of every host.
    began = monotonic()
    m = Model(at_steps(snapshot))
    used = {max(range(n), key=lambda t: m.start[h][label(r, t, n)]) for h in m.hosts for r in series}
    extra = dict(time_steps=n)
    more = overcounted(snapshot)
    if more:
        extra["overcounted"] = more
    # Without a better plan, leaving everything as it is may do.
    good = None
    if not m.retire and not m.pools and all(h is not None or v in m.optional for v, h in m.current.items()):
        stay = bare(snapshot, dict(assign={v: h for v, h in m.current.items() if h is not None}, retired=[]))
        try:
            stay = settle(snapshot, stay)
            good = None if broken(snapshot, stay) else stay
        except ValueError:
            pass
    # The time that it takes to check a plan at every time step, held back from the search.
    spare = monotonic()-began
    best, weight = None, Search(m, 1).weight

    def score(found):
        x = found["receipt"]
        return sum(weight[v] for v in x.get("unplaced", ())), x.get("cost", x["moves"]), Fraction(x["peak"])

    def keep(found, plan, checked):
        """Judge a plan at every time step. Return its receipt, or None if best is better."""
        nonlocal best
        receipt = check_series(snapshot, plan, checked)
        now = found | extra | dict(plan=plan, receipt=receipt, time_steps_used=sorted(used))
        if "snapshot_sha256" in found:
            now["snapshot_sha256"] = digest(snapshot)
        if best is None or score(now) < score(best) or score(now) == score(best) and now.get("proven_optimal"):
            best = now
            return receipt
        return None
    found = None
    while True:
        left = until-monotonic()-2*spare
        if left <= 0 and found is not None or best and left < seconds/20:
            break
        # Later rounds may need more time steps, or improve on this plan.
        share = left if left < seconds/8 else left*2/3
        found = propose(at_steps(snapshot, used), max(0, share), _start=whole(snapshot, good) if good else None, **options)
        if found["status"] != "feasible":
            if found["status"].startswith("infeasible"):
                return found | extra | dict(time_steps_used=sorted(used))
            if left < seconds/8:
                break
            continue
        plan = bare(snapshot, found["plan"])
        began = monotonic()
        bad = broken(snapshot, plan)
        spare = max(spare, monotonic()-began)
        if bad:
            require(not bad.keys() <= used, "a plan failed at a time step that it was made for")
            used |= bad.keys()
            continue
        peak, proven = found["receipt"]["peak"], found.get("proven_optimal")
        receipt = keep(found, plan, True)
        if receipt is None:
            if not proven:
                continue
            break       # Equal but for the peak, and that is higher at a step that was left out.
        good = plan
        if receipt["peak"] != peak:
            unproved(best)      # The peak was bounded at fewer time steps than it is measured at.
        elif proven:
            return best
        if not proven:
            continue
        # The peak at another time step is higher, so include it.
        loads = check(at_steps(snapshot), whole(snapshot, plan))["loads"]
        among = receipt["peaks"] if m.changed_only else loads
        used.add(max(set(range(n))-used, key=lambda t: max(
            (Fraction(loads[h][k])/m.capacity[h][k] for h in among for r in series
             if (k := label(r, t, n)) in m.peak_resources and m.capacity[h][k]), default=Fraction(0))))
    if best is None and good:
        found = propose(at_steps(snapshot, used), 0, _start=whole(snapshot, good), **options)
        if found["status"] == "feasible":
            keep(found, good | {k: x for k, x in found["plan"].items() if k == "steps"}, True)
            unproved(best)
    return best or dict(status="unknown", reason="time ran out before a plan passed every time step",
                        time_steps_used=sorted(used)) | extra


def unproved(result):
    """The peak was bounded at fewer time steps than it is measured at."""
    result["proven_optimal"] = False
    for row in result.get("objectives", ()):
        if row["name"] == "peak":
            row.update(value=result["receipt"]["peak"], proven=False)


def replays(snapshot, plan, size=CHUNK):
    """Lean sources that together check the plan at every time step, size steps in each."""
    from .proof import replay
    plan = settle(snapshot, plan)
    for steps in chunks(snapshot, size):
        yield replay(at_steps(snapshot, steps), whole(snapshot, plan))


def nightly_series(snapshot, plan, spec, seconds=10):
    """nightly() with every limit and stop judged at every time step."""
    from .nights import nightly
    result = nightly(at_steps(snapshot), whole(snapshot, plan), spec, seconds)
    result.pop("plan", None)
    return result | dict(snapshot_sha256=digest(snapshot))
