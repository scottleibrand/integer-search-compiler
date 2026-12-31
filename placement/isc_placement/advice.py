"""Say in plain words why there is no plan, or which moves block each other."""
from fractions import Fraction
from functools import wraps
from random import Random
from time import monotonic

from . import Model, State


def shortfall(cert):
    """The reason in a certificate of solve.shortage()."""
    where = ", ".join(cert["hosts"]) if len(cert["hosts"]) <= 6 else f"these {len(cert['hosts'])} hosts together"
    if cert["kind"] == "no_destination":
        return f"{len(cert['vms'])} VMs may only go to {where}, and all of these hosts retire"
    what = cert["resource"] if cert["kind"] == "capacity" else f"places for service {cert['service']}"
    still = [v for v in cert["vms"] if v.endswith(" (other load)")]      # Not VMs, but what no VM explains. See series.other().
    n = len(cert["vms"])-len(still)
    who = " and ".join([f"the {n} VMs that may go nowhere else"]*bool(n)+[f"the load that no VM explains on {len(still)} hosts"]*bool(still))
    return f"{where} can end with {cert['available']} {what} at most, and {who} need {cert['need']}"


def wording(changes):
    out = []
    for c in changes:
        if "host" in c:
            kind = dict(capacity="capacity", end_limit="end limit")[c["limit"]]
            text = f"the {c['resource']} {kind} of {c['host']}"
        else:
            text = c["limit"]+(f" of service {c['service']}" if "service" in c else "")
        out.append(f"{text} by {c['increase']}"+(f" at time step {c['time_step']}" if "time_step" in c else ""))
    return "; ".join(out)


def start_over(snapshot, tape=None):
    """Limits that the current placement exceeds already, by host and resource, each at its worst time step."""
    from .series import timed
    rows = []
    if timed(snapshot):
        from .tape import Tape
        tape = tape or Tape(snapshot)
        m, back = tape.m, {name: r for r, name in tape.names.items()}
    else:
        m, back, tape = Model(snapshot), {}, None
    for h in m.hosts:
        for name in m.resources:
            r = back.get(name)
            for kind, limit in ("capacity", None if m.no_worse else m.capacity[h][name]), ("end_limits", None if m.excused(h) else m.asked_ends.get(h, {}).get(name)):
                if limit is None:
                    continue
                load, t = (Fraction(max(tape.start[h, r]), tape.unit[r]), tape.start[h, r].index(max(tape.start[h, r]))) if r else (m.start[h][name], None)
                if load > limit:
                    rows.append(dict(host=h, resource=r or name, kind=kind, load=str(load), limit=str(limit)) | ({} if t is None else dict(time_step=t)))
    for x in tape.rules if tape else ():
        if not m.excused(x.host) and x.over(x.start, x.limit) > x.most:
            rows.append(dict(host=x.host, resource=x.resource, kind="end_percentiles", load=str(Fraction(x.value(x.start), x.unit)), limit=str(Fraction(x.limit, x.unit))))
    return rows


def explained(search):
    """Add starts_over to a result without a plan, if the current placement is over a limit that a plan has to meet."""
    @wraps(search)
    def run(snapshot, *args, **options):
        result = search(snapshot, *args, **options)
        if options.get("_brief") or "plan" in result or "unchanged" in result or result.get("curve"):
            return result
        rows = start_over(snapshot, options.get("_tape"))
        if not rows:
            return result
        if "over a limit already" in result.get("reason", ""):
            return result | dict(starts_over=rows)
        first = "; ".join(f"{x['host']}: {x['resource']} {float(Fraction(x['load'])):g} of {float(Fraction(x['limit'])):g}" +
                          (f" at time step {x['time_step']}" if "time_step" in x else "")+dict(end_limits=" (end limit)", end_percentiles=" (end percentile)").get(x["kind"], "") for x in rows[:3])
        ends = any(x["kind"] != "capacity" for x in rows)
        return result | dict(starts_over=rows, reason=(result.get("reason", "")+". " if result.get("reason") else "") +
                             f"The current placement is over a limit already: {first}"+(f", and {len(rows)-3} more" if len(rows) > 3 else "")) | (
            dict(hint="to meet as many end limits as possible, list those hosts in targets. To let hosts stay over them, set existing_end_violations to no_worse") if ends else {})
    return run


def why_none(snapshot, until, workers, failing=()):
    """{reason, and raise_limits if raising those limits lets a layout fit}. Uses the time that is left."""
    from .solve import explain
    left = until-monotonic()
    late = dict(reason="no layout fits every limit, and no time was left to find out which limits are in the way")
    if left < .02:
        return late
    part = {k: x for k, x in snapshot.items() if k != "host_failure"}
    try:
        found = explain(part, left*.8, workers=workers)
    except (ValueError, TimeoutError):
        return dict(reason="no layout fits every limit")
    if found["status"] == "relaxed":
        rows = found["raise_limits"]
        return dict(raise_limits=rows, reason=("no layout fits every limit. " +
                    ("At least this has to be raised: " if found["fewest"] else "Raising these is enough, though fewer may do: ")+wording(rows)))
    if found["status"] == "feasible" and "host_failure" in snapshot:
        return dict(reason="layouts fit, but in none can the other hosts take over the VMs of any one host that fails" +
                    (f". It went wrong for {', '.join(sorted(failing))}" if failing else ""))
    if found["status"] == "infeasible_unverified":
        return dict(reason="no layout fits even with higher limits. Look at the hosts each VM may use, the VMs that must be apart, "
                           "the caps per domain, the forbidden assignments and the hosts to retire")
    return late


def where_stuck(m, plan, tries=20):
    """Carry out as many moves of a layout without an order as possible, then say what blocks each of the others."""
    best, rng = None, Random(0)
    moves = sorted(v for v, h in plan["assign"].items() if m.current[v] not in (None, h))
    for _ in range(tries):
        state, left, steps = State(m, plan["retired"]), list(moves), []
        go = True
        while go:
            go = False
            rng.shuffle(left)
            for v in list(left):
                if state.problem(v, plan["assign"][v]) is None:
                    state.put(v, plan["assign"][v])
                    left.remove(v)
                    steps.append(dict(vm=v, to=plan["assign"][v]))
                    go = True
        if best is None or len(steps) > len(best[0]):
            best = steps, left, state
    steps, left, state = best
    rows = []
    for v in sorted(left):
        h = plan["assign"][v]
        row = dict(vm=v, to=h, why=state.problem(v, h))
        short = {r: str(state.load[h][r]+x-m.capacity[h][r]) for r, x in m.demand[v].items() if x and state.load[h][r]+x > m.capacity[h][r]}
        rows.append(row | (dict(short=short) if short else {}))
    return dict(steps=steps, blocked=rows)


def by_step(result, names):
    """Name time steps in what the search said about a snapshot that has one resource for each. names: label -> (resource, step)."""
    out = dict(result)
    if "raise_limits" in out:
        old = out["raise_limits"]
        out["raise_limits"] = rows = [c | dict(zip(("resource", "time_step"), names[c["resource"]])) if c.get("resource") in names else c for c in old]
        out["reason"] = out["reason"].replace(wording(old), wording(rows))
    if "shortage" in out and out["shortage"].get("resource") in names:
        r, t = names[out["shortage"]["resource"]]
        out["reason"] = shortfall(out["shortage"] | dict(resource=f"{r} at time step {t}"))
    if "fits_without_order" in out:
        rows = []
        for row in out["fits_without_order"].get("blocked", ()):
            row = dict(row)
            for r, (name, t) in names.items():
                if row["why"].startswith(r+" "):
                    row["why"] = f"{name} {row['why'][len(r)+1:]} at time step {t}"
            if "short" in row:
                most = {}
                for r, x in row["short"].items():
                    name, t = names.get(r, (r, None))
                    if name not in most or Fraction(x) > Fraction(most[name]["amount"]):
                        most[name] = dict(amount=x) | ({} if t is None else dict(time_step=t))
                row["short"] = most
            rows.append(row)
        out["fits_without_order"] = out["fits_without_order"] | dict(blocked=rows)
    return out
