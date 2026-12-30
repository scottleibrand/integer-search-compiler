"""Does one more VM fit: as things stand, after some moves, or not at all?"""
from fractions import Fraction
from time import monotonic

from . import Model, check, digest, require

NAME = "request"


def lenient(snapshot):
    """The snapshot for a question that is not about its targets. Hosts over their end limits may stay so."""
    if "targets" not in snapshot:
        return snapshot
    return {k: x for k, x in snapshot.items() if k != "targets"} | dict(existing_end_violations="no_worse")


def asked(snapshot, vm):
    """The snapshot with the VM added, which has to get a place."""
    require(type(vm) is dict and not vm.keys() & {"current", "optional", "move_cost"}, "a request takes no current, optional or move_cost")
    name = NAME
    while name in snapshot["vms"]:
        name += "_"
    goal = {k: x for k, x in snapshot.get("objective", {}).items() if k not in ("balance", "min_gain")}
    out = {k: x for k, x in lenient(snapshot).items() if k != "objective"} | dict(vms=snapshot["vms"] | {name: vm})
    return out | (dict(objective=goal) if goal else {}), name


def fit(snapshot, vm, seconds=20, *, direct=False, **options):
    """Judge one request, such as {"service": "db", "demand": {"cpu": 8}}. Every other VM must have a host.

    The verdict is "fits_now", "fits_after_moves", "no_order" (an arrangement fits, but no order of direct moves leads
    to it), "full" (no arrangement fits) or "undecided". options are those of propose().
    With direct it tries no moves, which is quick, and says "not_now" if no host has room.
    If the snapshot has a balance, that decides between hosts with room. Otherwise the lowest peak does.
    """
    from .series import at_steps, check_series, propose_series, timed
    from .solve import propose
    until = monotonic()+seconds
    part, name = asked(snapshot, vm)
    series = timed(part)
    judge = check_series if series else check
    whole = part | {k: x for k, x in snapshot.items() if k == "objective"}
    m = Model(at_steps(whole, {0}) if series else whole)
    require(not m.retire and not m.pools, "fit supports neither retire nor pools")
    require(all(h is not None for v, h in m.current.items() if v != name), "every VM but the request must have a current host")
    here = {v: h for v, h in m.current.items() if v != name}
    try:
        judge({k: x for k, x in lenient(snapshot).items() if k != "objective"}, dict(assign=here, retired=[]))
    except ValueError as e:
        raise ValueError(f"the current placement breaks a rule already ({e}). Fix that first, or set existing_violations to no_worse") from None
    out, hosts, best = dict(snapshot_sha256=digest(snapshot), vm=name), [], None
    for h in m.reach[name]:
        plan = dict(assign=here | {name: h}, retired=[])
        if monotonic() >= until and best:
            break
        try:
            receipt = judge(part | (dict(objective=snapshot["objective"]) if m.balance else {}), plan)
        except ValueError:
            continue
        key = Fraction(receipt["balance"]["end"]) if m.balance else 0, Fraction(receipt["peak"])
        hosts.append((key, h))
        if best is None or key < best[2]:
            best = plan, receipt, key
    if best:
        return out | dict(verdict="fits_now", moves=0, cost=0, lowest_cost=True, hosts=[h for _, h in sorted(hosts)], plan=best[0] | dict(steps=[dict(vm=name, to=best[0]["assign"][name])]),
                          receipt=best[1], seconds=round(seconds-(until-monotonic()), 3))
    if direct:
        return out | dict(verdict="not_now", seconds=round(seconds-(until-monotonic()), 3))
    found = (propose_series if series else propose)(part, max(0, until-monotonic()), executable=True, **options)
    out |= {k: found[k] for k in ("reason", "raise_limits", "certificate", "shortage", "fits_without_order", "time_steps_used",
                                  "solver_overruns", "temporary", "stopped") if k in found}
    if "plan" in found:
        out.pop("reason", None)
        cost = next(row for row in found["objectives"] if row["name"] == "cost") if found.get("objectives") else {}
        receipt = found["receipt"]
        out.update(verdict="fits_after_moves", moves=receipt.get("sequence_moves", receipt["moves"]),
                   cost=receipt.get("sequence_cost", receipt.get("cost", receipt["moves"])), lowest_cost=bool(cost.get("proven")),
                   plan=found["plan"], receipt=receipt)
        if not out["lowest_cost"] and cost.get("at_least") is not None:
            out["cost_at_least"] = cost["at_least"]
    elif found["status"].startswith("infeasible"):
        # Without a certificate only the solver says so.
        out.update(verdict="no_order" if "fits_without_order" in found else "full", certified=found["status"] == "infeasible")
        if out["verdict"] == "no_order":
            out["reason"] = "an arrangement fits, but no order of direct moves leads to it"
    else:
        out["verdict"] = "undecided"
        if "fits_without_order" in found:
            out["reason"] = "an arrangement fits, but time ran out before an order was found for it or for another one"
    return out | dict(seconds=round(seconds-(until-monotonic()), 3))


def fit_many(snapshot, requests, seconds=20, **options):
    """fit() for each request {name: VM}, on its own, or how_many() if it has a count. seconds applies to each. Return the results and how many had each verdict."""
    require(type(requests) is dict and requests, "no requests")
    rows = {}
    for k, vm in requests.items():
        if type(vm) is dict and "count" in vm:
            from .several import how_many
            require(not options.get("direct"), "a count does not go with direct")
            rows[k] = how_many(snapshot, {x: y for x, y in vm.items() if x != "count"}, vm["count"], seconds,
                               **{x: y for x, y in options.items() if x != "direct"})
        else:
            rows[k] = fit(snapshot, vm, seconds, **options)
    counts = {}
    for row in rows.values():
        counts[row["verdict"]] = counts.get(row["verdict"], 0)+1
    return dict(snapshot_sha256=digest(snapshot), verdicts=counts, requests=rows)


def sources(snapshot, vm, result):
    """Lean files that show the verdict: that the plan works, or that there is none. Empty if Lean cannot show it."""
    if "count" in vm:
        from .several import sources as counted
        return counted(snapshot, {k: x for k, x in vm.items() if k != "count"}, result)
    from .proof import detour_replay, replay, unordered
    from .series import at_steps, replays, timed
    part, _ = asked(snapshot, vm)
    series = timed(part)
    if "plan" in result:
        if series:
            return list(replays(part, result["plan"]))
        return [detour_replay(part, result["plan"])[0] if result.get("temporary") else replay(part, result["plan"])]
    if result["verdict"] not in ("full", "no_order"):
        return []
    if series:
        part = at_steps(part, result["time_steps_used"])
    try:
        found = unordered(part) if result["verdict"] == "no_order" else replay(part)
    except (ValueError, TimeoutError):
        return []
    return [found] if found else []
