"""Warnings about a snapshot that passes as valid but looks wrong, such as a limit of 0, missing samples or mixed units.

Nothing here changes a snapshot or stops a search. Each check looks for what a mistake looks like, so a warning can be about
something real, and a wrong number that looks like the others gives none.
"""
from fractions import Fraction
from importlib.util import find_spec
from statistics import median

from . import Model, digest, number

MOST = 10       # So many places are named for each warning.
NOTES = dict(
    zero_limit="A limit of 0 for something that is in use there, or that most hosts have. Often no data, and not a real limit.",
    capacity_differs="Capacity more than 10 times above or below that of the usual host. Check the units.",
    never_fits="The VM needs more than any host has. Check the units.",
    far_over_capacity="The load at the start is more than 1.5 times the capacity. Check the units, and whether the capacity is right.",
    limit_above_capacity="A limit for the end that is above the capacity never counts. Check the units, such as percent instead of cores.",
    zero_samples="Readings of 0 in a load that is never near 0 otherwise. They are likely missing samples, which make a host look less busy than it is.",
    no_load="Always 0, while most others have some load. Likely no data.",
    stuck="The same value many times in a row, in a load that hardly ever repeats one. Likely a gap that was filled.",
    flat="The same value at all times, while most others vary. Likely an average or a default, and not measurements.",
    spike="One or two readings more than 5 times above nearly all others. Likely a glitch, and it sets the peak of the host.",
    same_series="Two that have the very same readings. Likely one was copied, or a name was mixed up.",
    overcounted="The VMs of the host add up to more than its measured load, by over 5% of its capacity. Check that both are measured in the same way and at the same times.",
    unexplained="More than half of the measured load comes from none of the listed VMs, unlike on the usual host. VMs may be missing, and that load never moves.",
    no_host_load="No host_load, while other hosts have it. Only the listed VMs count there, so the host can look less busy than it is.",
    few_steps="The percentile covers less than half as many time steps as most others do. Likely missing history, and a percentile of few readings says little.")


def short(x):
    return float(f"{float(x):.4g}")


def runs(same):
    """The (first, last) of each stretch in which this is true."""
    import numpy as np
    edge = np.flatnonzero(np.diff(np.concatenate([[0], same.astype(np.int8), [0]])))
    return list(zip(edge[::2].tolist(), (edge[1::2]-1).tolist()))


def odd(xs, room):
    """What is wrong with one series: {kind: details}. room is a load that matters."""
    import numpy as np
    out, n = {}, len(xs)
    if n < 12 or not xs.any() or (xs == xs[0]).all():
        return out
    some = xs[xs > 0]
    zeros = xs == 0
    if zeros.any() and len(some) >= n/2 and np.quantile(some, .01) >= np.median(some)/4:
        gaps = runs(zeros)
        a, b = max(gaps, key=lambda x: x[1]-x[0])
        out["zero_samples"] = dict(steps=int(zeros.sum()), first=a, last=b)
    # How likely a stretch like the longest one is, if a value repeats as often as it does elsewhere.
    same = xs[1:] == xs[:-1]
    long = [(a, b+1) for a, b in runs(same & (xs[1:] > 0))]
    if long:
        a, b = max(long, key=lambda x: x[1]-x[0])
        often = (int(same.sum())-(b-a)+1)/n
        if b-a >= 5 and n*often**(b-a) < .001:
            out["stuck"] = dict(steps=b-a+1, first=a, last=b, value=short(xs[a]))
    usual = np.quantile(xs, .99) if n >= 200 else np.sort(xs)[-3]
    high = runs(xs > 5*usual)
    if usual > 0 and high and xs.max() > room and all(b-a < 2 for a, b in high) and len(high) <= 2:
        out["spike"] = dict(time_step=int(xs.argmax()), value=short(xs.max()), usual_top=short(usual))
    return out


def limits(snapshot):
    """Every (kind, host, resource, limit, number of time steps or None) for the end or for arrivals."""
    fail = snapshot.get("host_failure") or {}
    for kind, table in ("end_limits", snapshot.get("end_limits")), ("arrival_limits", snapshot.get("arrival_limits")), ("host_failure limits", fail.get("limits")):
        for h, row in (table or {}).items():
            for r, x in row.items():
                yield kind, h, r, number(x), None
    for h, row in (snapshot.get("end_percentiles") or {}).items():
        for r, x in row.items():
            for i, y in enumerate(x if type(x) is list else [x]):
                yield "end_percentiles"+(f" ({i})" if type(x) is list else ""), h, r, number(y["limit"]), len(y["steps"]) if "steps" in y else None


def warnings(snapshot, tape=None):
    """[{kind, resource, note, count, places}] for a snapshot that is valid, with the worst places first. Time steps count from 0."""
    m = tape.m if tape else Model(snapshot)
    found = {}

    def add(kind, r, size, **where):
        found.setdefault((kind, r), []).append((-float(size), where))
    timed, hosts = tape.series if tape else {}, [h for h in snapshot["hosts"] if h in m.start]
    resources = list(next(iter(snapshot["hosts"].values())))
    cap = {r: {h: number(row[r]) for h, row in snapshot["hosts"].items()} for r in resources}
    unit = {r: tape.unit[r] if r in timed else 1 for r in resources}
    peak = {(h, r): Fraction(max(tape.start[h, r]), unit[r]) if r in timed else m.start[h][r] for h in hosts for r in resources}
    needs = {(v, r): Fraction(max(tape.use[v, r]), unit[r]) if r in timed else m.demand[v][r] for v in snapshot["vms"] for r in resources}
    for r in resources:
        has = [x for x in cap[r].values() if x]
        usual, top = median(has) if has else 0, max(has, default=0)
        for h in hosts:
            x = cap[r][h]
            if not x and (peak[h, r] or 2*len(has) > len(cap[r])):
                add("zero_limit", r, 1e9+peak[h, r], host=h, limit="capacity", load=short(peak[h, r]))
            elif x and len(has) >= 3 and not usual/10 <= x <= usual*10:
                add("capacity_differs", r, max(x/usual, usual/x), host=h, capacity=short(x), usual=short(usual))
            elif x and 2*peak[h, r] > 3*x:
                add("far_over_capacity", r, peak[h, r]/x, host=h, load=short(peak[h, r]), capacity=short(x))
        for v in snapshot["vms"]:
            if top and needs[v, r] > top:
                add("never_fits", r, needs[v, r]/top, vm=v, demand=short(needs[v, r]), largest_host=short(top))
    counts = {}
    for kind, h, r, x, steps in limits(snapshot):
        if h in hosts:
            if not x:
                if peak[h, r] or any(needs[v, r] for v in m.vms):
                    add("zero_limit", r, peak[h, r], host=h, limit=kind, load=short(peak[h, r]))
            elif x > cap[r][h] and not kind.startswith("host_failure"):
                add("limit_above_capacity", r, x/cap[r][h] if cap[r][h] else 1e9, host=h, limit=kind, value=short(x), capacity=short(cap[r][h]))
            if steps:
                counts.setdefault(r, []).append((steps, h, kind))
    for r, rows in counts.items():
        usual = median(x for x, _, _ in rows)
        for steps, h, kind in rows:
            if 2*steps < usual:
                add("few_steps", r, usual/steps, host=h, limit=kind, steps=steps, usual=short(usual))
    if timed:
        try:
            over_time(snapshot, tape, hosts, cap, add)
        except ImportError:     # These take numpy, which comes with the solve extra.
            pass
    order = list(NOTES)
    out = []
    for (kind, r), rows in sorted(found.items(), key=lambda x: (order.index(x[0][0]), x[0][1])):
        rows.sort(key=lambda x: (x[0], sorted((k, str(y)) for k, y in x[1].items())))
        out.append(dict(kind=kind, resource=r, note=NOTES[kind], count=len(rows), places=[x for _, x in rows[:MOST]]))
    return out


def over_time(snapshot, tape, hosts, cap, add):
    """The checks of whole series."""
    import numpy as np
    m, measured = tape.m, snapshot.get("host_load", {})
    for r in tape.series:
        unit = tape.unit[r]
        rows = [("vm", v, m.current[v], np.array(tape.use[v, r], dtype=float)/unit) for v in snapshot["vms"] if m.current[v] in hosts]
        known = {h: np.array([float(x) for x in measured[h][r]]) for h in hosts if r in measured.get(h, {})}
        added = {h: np.zeros(tape.n) for h in hosts}
        for _, _, h, xs in rows:
            added[h] += xs
        rows += [("host", h, h, xs) for h, xs in known.items()]
        same = {}
        for kind in "vm", "host":
            mine = [x for x in rows if x[0] == kind]
            level = [x for x in mine if (x[3] == x[3][0]).all()]
            idle = [x for x in level if not x[3][0]]
            steady = [x for x in level if x[3][0]]
            if 2*len(idle) < len(mine):
                for _, k, _, _ in idle:
                    add("no_load", r, 0, **{kind: k})
            if tape.n >= 12 and 2*len(level) < len(mine):
                for _, k, _, xs in steady:
                    add("flat", r, xs[0], **{kind: k}, value=short(xs[0]))
        for kind, k, h, xs in rows:
            for what, row in odd(xs, float(cap[r][h])/20).items():
                add(what, r, row.get("steps", row.get("value")), **{kind: k}, **row)
            if len(np.unique(xs)) >= 10:
                same.setdefault((kind, xs.tobytes()), []).append(k)
        for (kind, _), ks in same.items():
            if len(ks) > 1:
                add("same_series", r, len(ks), **{kind+"s": ks[:MOST]})
        if known:
            rest = {}
            for h in hosts:
                if h not in known:
                    if added[h].any():
                        add("no_host_load", r, added[h].max(), host=h)
                    continue
                size, up = float(cap[r][h]), known[h] > 0      # A reading of 0 has its own warning.
                late = (added[h]-known[h] > .05*size) & up
                if size and late.mean() > .05:
                    add("overcounted", r, late.mean(), host=h, share_of_time=short(late.mean()), usual_gap=short(np.median((added[h]-known[h])[late])))
                if up.any():
                    rest[h] = float(np.median(1-np.minimum(1, added[h][up]/known[h][up]))), float(np.median(known[h][up]))
            usual = median(x for x, _ in rest.values()) if rest else 1
            for h, (x, load) in rest.items():
                if x > .5 and usual < .25 and load > float(cap[r][h])/20:
                    add("unexplained", r, x, host=h, share_of_load=short(x), usual=short(usual))


def inspect(snapshot):
    """Whether a snapshot is valid, with what is wrong if not, and warnings about what looks wrong. It takes no solver and makes no plan."""
    from .series import suspect, timed
    from .tape import Tape
    out = dict(valid=False, warnings=[])
    try:
        tape = Tape(snapshot) if timed(snapshot) else None
        found = warnings(snapshot, tape)
    except (ValueError, KeyError, TypeError, AttributeError) as e:
        return out | dict(error=str(e) if isinstance(e, ValueError) else f"not a snapshot: {type(e).__name__}: {e}")
    out.update(snapshot_sha256=digest(snapshot), valid=True, warnings=found, hosts=len(snapshot["hosts"]), vms=len(snapshot["vms"]))
    if tape:
        out |= dict(time_steps=tape.n) | suspect(tape)
        if find_spec("numpy") is None:
            out["not_checked"] = "whole series, as that needs numpy"
    return out
