"""How many VMs of one kind fit, and how many new hosts a list of VMs needs."""
from fractions import Fraction
from time import monotonic

from . import Model, digest, require
from .fit import NAME, lenient


def _names(taken, base, n):
    while any(k == base or k.startswith(base+" ") for k in taken):
        base += "_"
    return [f"{base} {i+1}" for i in range(n)]


def _with(snapshot, vms):
    """The snapshot with these VMs, which all have to get a place, and no goal but few moves and then a low peak."""
    goal = {k: x for k, x in snapshot.get("objective", {}).items() if k not in ("balance", "min_gain")}
    out = {k: x for k, x in lenient(snapshot).items() if k != "objective"} | dict(vms=snapshot["vms"] | vms)
    return out | (dict(objective=goal) if goal else {})


def _ready(snapshot, vms):
    """Refuse what neither search supports. Return its model at one time step, propose() or propose_series(), and a test by totals."""
    from .series import at_steps, propose_series, timed
    from .solve import propose, shortage
    for vm in vms:
        require(type(vm) is dict and not vm.keys() & {"current", "optional", "priority", "move_cost"}, "a request takes no current, optional or move_cost")
    part = _with(snapshot, {})
    series = timed(_with(snapshot, dict(zip(_names(snapshot["vms"], NAME, len(vms)), vms))))
    m = Model(at_steps(part, {0}) if timed(part) else part)
    require(not m.retire and not m.pools, "neither retire nor pools is supported")
    require(all(h is not None for h in m.current.values()), "every VM but the requests must have a current host")

    def short(s):
        s = at_steps(s, {0}) if series else s
        return shortage({k: x for k, x in s.items() if k != "host_failure"})
    return m, propose_series if series else propose, short


def _row(found):
    receipt = found["receipt"]
    return dict(moves=receipt.get("sequence_moves", receipt["moves"]), cost=receipt.get("sequence_cost", receipt.get("cost", receipt["moves"])),
                lowest_cost=any(x["name"] == "cost" and x["proven"] for x in found.get("objectives", ())), plan=found["plan"], receipt=receipt)


def _limit(out, blocked):
    """Say why there is no more, and whether that was checked without the solver."""
    if blocked:
        out.update({k: blocked[k] for k in ("time_steps_used",) if k in blocked})
        out["no_order"] = "fits_without_order" in blocked
        out["certified"] = blocked["status"] == "infeasible"
        out["reason"] = ("they fit, but no order of direct moves leads to that" if "fits_without_order" in blocked else blocked.get("reason", ""))
    return out


def copies(snapshot, vm, n):
    """The snapshot with n copies of a VM that all have to get a place."""
    return _with(snapshot, {k: vm for k in _names(snapshot["vms"], NAME, n)})


def how_many(snapshot, vm, most, seconds=60, **options):
    """How many of up to `most` copies of a VM fit: `now`, and in `rows` with the fewest moves found for each number above that.

    If n fit then so do n-1, with no more moves. So the first number that is impossible rules out every higher one.
    options are those of propose().
    """
    require(type(most) is int and most > 0, "ask for at least one VM")
    began = monotonic()
    until = began+seconds
    m, run, short = _ready(snapshot, [vm])
    # Without a copy its peers would have to carry more, so fewer copies could be harder to place than more.
    require(not m.failure or vm.get("service") not in m.failure.takeover, "the service of the VM cannot be one of host_failure's takeover")
    names, blocked, rows = _names(snapshot["vms"], NAME, most), None, {}

    def part(n, **more):
        return copies(snapshot, vm, n) | more
    high = most
    while high:
        cert = short(part(high))
        if not cert:
            break
        high, blocked = high-1, dict(status="infeasible", shortage=cert)
    if blocked:
        from .advice import shortfall
        blocked["reason"] = shortfall(blocked["shortage"])

    def attempt(n, share, **more):
        return run(part(n, **more), max(0, min(share, until-monotonic())), executable=True, **options)

    # As things stand. This is quick, as only the copies have a choice.
    now, top, sure = 0, high, True
    while now < top and monotonic() < until:
        n = (now+top+1)//2
        found = attempt(n, (until-monotonic())/4, max_moves=0)
        if "plan" in found:
            now, rows[n] = n, _row(found)
        else:
            top, sure = n-1, sure and found["status"].startswith("infeasible")
    sure = sure and now == top
    low, hard = now, set()
    while low < high and monotonic() < until:
        left, open_ = until-monotonic(), [n for n in range(low+1, high+1) if n not in hard]
        if not open_:
            break
        # The next number first. If that is too hard, the highest may be easy to rule out.
        n = open_[0] if not hard or open_[0] < min(hard) else open_[-1]
        found = attempt(n, left/min(len(open_)+1, 3))
        if "plan" in found:
            low, rows[n] = n, _row(found)
        elif found["status"].startswith("infeasible"):
            high, blocked = n-1, found
        else:
            hard.add(n)
    if low < high and monotonic() < until:       # Spend what is left on the next number.
        found = attempt(low+1, until-monotonic())
        if "plan" in found:
            low, rows[low+1] = low+1, _row(found)
        elif found["status"].startswith("infeasible"):
            high, blocked = low, found
    # A plan for more copies is one for fewer.
    for n in range(low-1, now, -1):
        if n not in rows or rows[n]["cost"] > rows[n+1]["cost"]:
            rows[n] = _fewer(snapshot, part(n), rows[n+1], names[n]) | (dict(lowest_cost=False))
    out = dict(snapshot_sha256=digest(snapshot), asked=most, now=now, now_proven=sure, most=low, at_most=high, proven=low == high,
               rows=[dict(count=n) | rows[n] for n in range(max(now, 1), low+1)])
    if low == high < most:
        _limit(out, blocked)
    elif low < high:
        out["reason"] = "time ran out"
    out["verdict"] = ("fits_now" if now == most else "fits_after_moves" if low == most else "undecided" if low < high else
                      "some_fit" if low else "no_order" if out["no_order"] else "full")
    return out | dict(seconds=round(monotonic()-began, 3))


def _fewer(snapshot, part, row, name):
    """The row of a plan without one of its new VMs, checked again."""
    from . import check
    from .series import check_series, timed
    plan = dict(assign={v: h for v, h in row["plan"]["assign"].items() if v != name}, retired=[],
                steps=[x for x in row["plan"]["steps"] if x.get("vm") != name])
    if "recovery" in row["plan"]:
        plan["recovery"] = {f: {v: h for v, h in x.items() if v != name} for f, x in row["plan"]["recovery"].items()}
    return row | dict(plan=plan, receipt=(check_series if timed(part) else check)(part, plan))


def _listed(snapshot, requests):
    """{name: VM} with one entry for each of a request's count."""
    vms = {}
    for k, vm in requests.items():
        require(type(vm) is dict, "a request is a VM")
        vm, n = {x: y for x, y in vm.items() if x != "count"}, vm.get("count", 1)
        require(type(n) is int and n > 0, "bad count")
        for v in [k] if n == 1 else [f"{k} {i+1}" for i in range(n)]:
            require(v not in snapshot["vms"] and v not in vms, f"there is a VM {v} already")
            vms[v] = vm
    return vms


def grown(snapshot, requests, host, n):
    """The snapshot with the requested VMs and n new hosts."""
    vms, hs, react = _listed(snapshot, requests), _names(snapshot["hosts"], "new", n), snapshot.get("host_failure", {})
    out = _with(snapshot, {v: x | (dict(eligible=[h for h in x["eligible"] if h != "new"]+hs*("new" in x["eligible"])) if "eligible" in x else {})
                           for v, x in vms.items()})
    out["hosts"] = snapshot["hosts"] | {h: host["capacity"] for h in hs}
    for k in ("end_limits", "arrival_limits"):
        if host.get(k):
            out[k] = snapshot.get(k, {}) | {h: host[k] for h in hs}
    if "domains" in snapshot:
        out["domains"] = {k: row | {h: host["domains"][k] for h in hs} for k, row in snapshot["domains"].items()}
    if "hosts" in react:
        out["host_failure"] = react | dict(hosts=[*react["hosts"], *hs])
    return out


def new_hosts(snapshot, requests, host, most=20, seconds=60, **options):
    """The fewest new hosts with which all the requested VMs fit, and the moves for it.

    requests is {name: VM}. A VM can have a `count`. If it has an `eligible` list, "new" stands for the new hosts there.
    host has the `capacity` of a new host, and its `end_limits`, `arrival_limits` and `domains` if the snapshot has those.
    VMs of the snapshot use the new hosts too, unless they have an `eligible` list. Set max_moves to 0 to leave them where they are.
    """
    require(type(requests) is dict and requests, "no requests")
    require(type(most) is int and most >= 0, "bad most")
    require(type(host) is dict and "capacity" in host and not host.keys()-{"capacity", "end_limits", "arrival_limits", "domains"},
            "host takes capacity, end_limits, arrival_limits and domains")
    for k in ("end_limits", "arrival_limits"):
        require(k not in snapshot or k in host, f"say which {k} a new host has, or {{}}")
    require("soft_limits" not in snapshot, "new_hosts does not support soft_limits")
    require(set(host.get("domains", {})) == set(snapshot.get("domains", {})), "say which domains a new host is in")
    began = monotonic()
    until, vms = began+seconds, _listed(snapshot, requests)

    def part(n):
        return grown(snapshot, requests, host, n)
    m, run, short = _ready(snapshot, [{k: x for k, x in vm.items() if k != "eligible"} for vm in vms.values()])
    low, blocked = 0, None
    while low <= most:
        cert = short(part(low))
        if not cert:
            break
        low, blocked = low+1, dict(status="infeasible", shortage=cert)
    if blocked:
        from .advice import shortfall
        blocked["reason"] = shortfall(blocked["shortage"])
    low, high, best, blocked = _fewest(run, part, low, most, until, blocked, options)
    out = dict(snapshot_sha256=digest(snapshot), at_least=low, proven=high == low)
    if high is None:
        out |= dict(status="infeasible" if low > most else "unknown", reason=f"more than {most} new hosts would be needed" if low > most else "time ran out")
        if low > most:
            _limit(out, blocked)
            out["reason"] = f"{most} new hosts are not enough: "+out["reason"]
        return out | dict(seconds=round(monotonic()-began, 3))
    out |= dict(status="feasible", hosts=high, new=_names(snapshot["hosts"], "new", high)) | best
    if low == high and blocked:
        _limit(out, blocked)
    return out | dict(seconds=round(monotonic()-began, 3))


def _fewest(run, part, low, most, until, blocked, options, known=None):
    """The fewest new hosts, from `low` on: (at least, enough or None, its row, why one less is not enough). known is a (number that is enough, its row)."""
    n, wide, (high, best) = low, 1, known or (None, None)

    def attempt(n, share):
        nonlocal low, high, best, blocked
        found = run(part(n), (until-monotonic())*share, executable=True, **options)
        if "plan" in found:
            high, best = n, _row(found)
        elif found["status"].startswith("infeasible"):
            low, blocked = n+1, found
        else:
            return False
        return True
    while n <= most and monotonic() < until and (high is None or n < high):
        if attempt(n, 1/3):
            n = low
        elif high is not None or n == most:
            break
        else:       # With more hosts it is easier to find a plan.
            n, wide = min(most, n+wide), wide*2
    n = high-1 if high is not None else low-1
    while n >= low and monotonic() < until:     # Whether fewer do, among them those that were too hard.
        attempt(n, 1/(n-low+1))
        n -= 1
    return low, high, best, blocked


def _files(works, plan, fails, result):
    """Lean files: the plan passes, and the next number is impossible, if a short proof of that is found."""
    from .proof import detour_replay, replay, unordered
    from .series import at_steps, replays, timed
    out = []
    if plan:
        series = timed(works)
        out += list(replays(works, plan)) if series else [detour_replay(works, plan)[0] if len(plan["steps"]) > len({x.get("vm") for x in plan["steps"]})
                                                          and not any("swap" in x for x in plan["steps"]) else replay(works, plan)]
    if fails:
        if timed(fails):
            fails = at_steps(fails, result.get("time_steps_used", range(next(iter(timed(fails).values())))))
        try:
            found = unordered(fails) if result.get("no_order") else replay(fails)
        except (ValueError, TimeoutError):
            found = None
        out += [found] if found else []
    return out


def sources(snapshot, vm, result):
    """Lean files for how_many(): the plan for the most copies, and that one more is impossible."""
    n = result["most"]
    return _files(copies(snapshot, vm, n), result["rows"][-1]["plan"] if n else None,
                  copies(snapshot, vm, n+1) if result["proven"] and n < result["asked"] else None, result)


def host_sources(snapshot, requests, host, result):
    """Lean files for new_hosts(): the plan, and that one host less is not enough."""
    n = result.get("hosts")
    if n is None:
        return []
    return _files(grown(snapshot, requests, host, n), result["plan"],
                  grown(snapshot, requests, host, n-1) if result["proven"] and n else None, result)


def headroom(snapshot, limits=None, host=None, most=20, seconds=60, **options):
    """How much load has to go, or how much room has to come, before every host can end at or below a limit.

    limits is {resource: amount, or {host: amount}}. Without it, the targets of the balance count. For each resource, `resources` has the load of all hosts
    at the time step where it is worst, and what `must_leave` at least, however well the rest is spread. `if_nothing_moves` is how far each host is over at
    its own worst step, added up. The truth is between the two. With the `capacity` of a new host, and what it can hold at most in `limits`, the search
    also finds how many new hosts are enough, and the moves. A host whose VMs that may not leave are over the limit is in `cannot_reach`. It only has to get
    down to those, and the numbers are for the rest. If time runs out, new_hosts can be more than needed, and at_least is proven. VMs that may go to more than one host may go to the new ones too.
    """
    from math import ceil

    from . import number
    from .series import propose_series, suspect, timed
    from .solve import propose
    from .tape import Tape
    began = monotonic()
    until = began+seconds
    series = timed(snapshot)
    tape = Tape(snapshot) if series else None
    m = tape.m if series else Model(snapshot)
    require(not m.retire and not m.pools and all(h is not None for h in m.current.values()), "headroom supports no retire, pools or VMs without a host")
    names = {r: tape.names[r] for r in series} if series else {}
    if limits is None:
        limits = {r: {h: aim.target*m.capacity[h][names.get(r, r)] for h in m.hosts}
                  for r in {k: 0 for k in [*names, *m.resources] if k not in names.values()} for aim in m.balance.values()
                  if aim.target is not None and names.get(r, r) in aim.of}
        require(limits, "no limits, and the balance has no target")
    else:
        require(type(limits) is dict and limits and all(r in names or r in m.resources for r in limits), "limits is {resource: amount, or {host: amount}}")
        limits = {r: {h: number(x[h] if type(x) is dict else x, "limits", r, h) for h in m.hosts} for r, x in limits.items()}
    rows, low, held = {}, 0, {}
    here = {h: [v for v, x in snapshot["vms"].items() if x.get("current") == h and len(x.get("eligible", (0, 0))) > 1] for h in m.hosts}      # They may leave.
    for r, row in limits.items():
        for h in m.hosts:
            if r in names:
                gone = [tape.freed(v, r) for v in here[h]]
                stays = Fraction(max(x-sum(xs) for x, *xs in zip(tape.start[h, r], *gone)), tape.unit[r])
            else:
                stays = m.start[h][r]-sum((m.demand[v][r]*(1-m.keep[r]) for v in here[h]), Fraction(0))
            if stays > row[h]:
                held.setdefault(h, {})[r] = dict(stays=str(stays), limit=str(row[h]), over=str(stays-row[h]))
                row[h] = stays      # As low as it can get. The rest is sized around that.
    for r, most_ in limits.items():
        load = {h: [Fraction(x, tape.unit[r]) for x in tape.start[h, r]] if r in names else [m.start[h][r]] for h in m.hosts}
        total, limit = [sum(xs) for xs in zip(*load.values())], sum(most_.values())
        t = max(range(len(total)), key=total.__getitem__)
        over = {h: max(xs)-most_[h] for h, xs in load.items() if max(xs) > most_[h]}
        rows[r] = dict(load=str(total[t]), limit=str(limit), must_leave=str(max(0, total[t]-limit)), if_nothing_moves=str(sum(over.values(), Fraction(0))), hosts_over=len(over)) | (
            dict(time_step=t) if r in names else {})
    out = dict(snapshot_sha256=digest(snapshot), hosts=len(m.hosts), resources=rows) | (dict(cannot_reach=held) if held else {}) | (suspect(tape) if tape else {})
    if host is None:
        return out | dict(seconds=round(monotonic()-began, 3))
    require(type(host) is dict and host.keys() == {"capacity", "limits"} and type(host["limits"]) is dict and host["limits"].keys() == limits.keys(), "host takes capacity, and limits for the same resources")
    own = {r: number(x, "host", "limits", r) for r, x in host["limits"].items()}
    require(all(x > 0 for x in own.values()), "a new host needs a limit above 0")
    low = max(ceil(Fraction(row["must_leave"])/own[r]) for r, row in rows.items())
    out["at_least_by_total"] = low

    def part(n):
        return _roomier(snapshot, m, tape, limits, host, n)
    run, known = propose_series if series else propose, None
    if not options.get("accept"):
        known = _relieved(part, snapshot["hosts"], most)
    low, high, best, _ = _fewest(run, part, low, most, until, None, options, known)
    if known and best is known[1] and best["moves"] and monotonic() < until:       # Fewer moves may do.
        found = run(part(high), (until-monotonic())/3, executable=True, _start={k: best["plan"][k] for k in ("assign", "retired", "steps")}, **options)
        if "plan" in found:
            best = min(_row(found), best, key=lambda x: Fraction(x["cost"]))
    out |= dict(at_least=low, proven=high == low, status="feasible" if high is not None else "infeasible" if low > most else "unknown")
    if high is None:
        out["reason"] = f"{most} new hosts are not enough" if low > most else "time ran out"
    return out | (dict(new_hosts=high) | best if high is not None else {}) | dict(seconds=round(monotonic()-began, 3))


def _relieved(part, hosts, most):
    """(A number of new hosts that is enough, its row) from one quick try, or None."""
    from .quick import Quick
    from .series import bare, check_series, settle, timed
    from .tape import Tape

    def attempt(n):
        s = part(n)
        tape = Tape(s) if timed(s) else None
        if tape and not tape.supported:
            return None
        q = Quick(tape.m if tape else Model(s), tape)
        plan = q.relieve(s["hosts"].keys()-hosts.keys()) if q.ok else None
        if not plan:
            return None
        try:
            plan = settle(s, bare(s, plan), tape, float("inf")) if tape else plan
            return plan, (check_series if tape else check)(s, plan)
        except ValueError:
            return None
    found, n = attempt(most), most
    while found:
        used = len(set(found[0]["assign"].values())-hosts.keys())
        best = n, _row(dict(plan=found[0], receipt=found[1]))
        if used >= n:
            return best
        found, n = attempt(used), used
    return best if n < most else None


def _roomier(snapshot, m, tape, limits, host, n):
    """The snapshot with n new hosts, where every host has to end within the limits."""
    from .solve import decimal
    names = tape.names if tape else {}
    new = _names(snapshot["hosts"], "new", n)
    goal = {k: x for k, x in snapshot.get("objective", {}).items() if k not in ("balance", "min_gain")}
    out = {k: x for k, x in snapshot.items() if k not in ("objective", "targets", "existing_end_violations")} | (dict(objective=goal) if goal else {})
    out["vms"] = {v: x | dict(eligible=[*x["eligible"], *new]) if len(x.get("eligible", ())) > 1 else x for v, x in snapshot["vms"].items()}
    hosts = {}
    for h, row in snapshot["hosts"].items():        # A host may be over its capacity now. That only has to end.
        hosts[h] = dict(row)
        for r in row if h in m.start else ():
            top = Fraction(max(tape.start[h, r]), tape.unit[r]) if r in names else m.start[h][r]
            if top > m.capacity[h][names.get(r, r)]:
                hosts[h][r] = decimal(top)
    ends = {h: dict(snapshot.get("end_limits", {}).get(h, {})) for h in m.hosts}
    for r, row in limits.items():
        for h, x in row.items():
            ends[h][r] = decimal(min(x, m.asked_ends.get(h, {}).get(names.get(r, r), x)))
    out["hosts"] = hosts | {h: host["capacity"] for h in new}
    out["end_limits"] = ends | {h: host["limits"] for h in new}
    return out

