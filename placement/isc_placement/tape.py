"""The load rules at every time step at once, in whole units. Exact, and much faster than check() step by step.

Rules that do not depend on time are left to check() at one step. So is everything about
soft limits and pools, which this does not support.
"""
from collections import Counter
from copy import copy
from fractions import Fraction
from math import lcm
from operator import add, sub

from . import Model, State, number, require


class Tape:
    def __init__(self, snapshot):
        from .series import located
        located(self.read)(snapshot)

    def read(self, snapshot):
        from .series import at_steps, label, timed
        self.snapshot, self.series = snapshot, timed(snapshot)
        self.n = n = next(iter(self.series.values()))
        self.m = m = Model(at_steps(snapshot, {0}))      # Everything but the time.
        self.supported = not (m.soft or m.pools)
        self.names = {r: label(r, 0, n) for r in self.series}
        self.unit, self.use, self.start, self.over = {}, {}, {}, {}
        self.cap, self.end, self.brim, self.fail = {}, {}, {}, {}
        measured = snapshot.get("host_load", {})
        vms = {v: vm for v, vm in snapshot["vms"].items()}
        limits = [(self.cap, m.capacity), (self.end, m.asked_ends), (self.brim, m.brim)] + (
            [(self.fail, m.failure.limits)] if m.failure else [])
        for r, name in self.names.items():
            rows = {v: numbers(vm["demand"][r], n) for v, vm in vms.items()}
            known = {h: numbers(row[r], n) for h, row in measured.items() if r in row and h in m.start}
            caps = [row[name] for _, table in limits for row in table.values() if name in row]
            unit = self.unit[r] = lcm(m.keep[name].denominator, *(x.denominator for x in caps), *{
                x.denominator for xs in (*rows.values(), *known.values()) for x in xs if type(x) is not int})
            unit = self.unit[r] = unit*m.keep[name].denominator

            def whole(xs):
                return [int(x*unit) for x in xs]
            for v, xs in rows.items():
                self.use[v, r] = whole(xs)
            for h in m.hosts:
                total = [0]*n
                for v, vm in vms.items():
                    if vm.get("current") == h:
                        total = list(map(add, total, self.use[v, r]))
                self.start[h, r] = list(map(max, total, whole(known[h]))) if h in known else total
            for out, table in limits:
                out.update({(h, r): int(row[name]*unit) for h, row in table.items() if name in row})
            if m.no_worse:
                for h in m.hosts:
                    late = [t for t, x in enumerate(self.start[h, r]) if x > self.cap[h, r]]
                    if late:
                        self.over[h, r] = late

        self.rules, self.hit = [], {}       # hit: the time steps at which the last plan judged was over, by number of the rule.
        if "end_percentiles" in snapshot:
            from .percentiles import read_rules
            require(self.supported, "end_percentiles support no pools or soft_limits")
            self.rules = read_rules(self, snapshot["end_percentiles"])

    def like(self, snapshot):
        """This tape for a snapshot that differs only in max_moves and min_gain, without reading the loads again."""
        out = copy(self)
        out.snapshot, out.m, out.hit = snapshot, copy(self.m), {}
        out.m.snapshot, out.m.max_moves = snapshot, snapshot.get("max_moves")
        if self.m.balance:
            out.m.min_gain = number(snapshot["objective"]["min_gain"])
        return out

    def busy(self):
        """Time steps of each rule to begin with: those that are busiest now."""
        many = Counter((x.host, x.resource) for x in self.rules)
        return {i: set(self.highest(x, self.start)[:3*x.most+16 if many[x.host, x.resource] < 3 else 2*x.most+4]) for i, x in enumerate(self.rules)}

    def highest(self, rule, load):
        """The time steps of a rule, from the busiest."""
        return sorted(rule.steps, key=lambda t: (-load[rule.host, rule.resource][t], t))

    def cut(self, ticks=None):
        """The rules at these time steps, or at all."""
        return self.rules if ticks is None else [x.at(ticks[i]) for i, x in enumerate(self.rules)]

    def unmet(self, load):
        """{target that is not met: {resource: its worst time step over the end limit}} with these final loads. Rules that are missed go to `hit`."""
        out = {}
        for h in self.m.targets:
            for r in self.names:
                if (h, r) in self.end and max(load[h, r]) > self.end[h, r]:
                    out.setdefault(h, {})[r] = load[h, r].index(max(load[h, r]))
            for name, x in self.m.asked_ends.get(h, {}).items():
                if name not in self.names.values() and self.fixed[h][name] > x:
                    out.setdefault(h, {})[name] = None
        self.hit = {}
        for i, x in enumerate(self.rules):
            if x.host in self.m.targets:
                if x.broken([load[x.host, x.resource][t] for t in x.steps]):
                    self.hit[i] = self.highest(x, load)
                    out.setdefault(x.host, {}).setdefault(x.resource, self.hit[i][0])
        return out

    def widen(self, ticks):
        """Add time steps of the rules in `hit` until the search has to see that they are broken. True if there are any."""
        grown = False
        for i, late in self.hit.items():
            most = self.rules[i].most
            if not ticks[i].issuperset(late[:most+1]):
                ticks[i] |= set(late[:most+10])
                grown = True
        return grown

    def name(self, r, t):
        from .series import label
        return label(r, t, self.n)

    def freed(self, v, r):
        keep = self.m.keep[self.names[r]]
        xs = self.use[v, r]
        return [x*(keep.denominator-keep.numerator)//keep.denominator for x in xs] if keep else xs

    def follow(self, plan, recovery=None):
        """({time step: broken rule}, final loads, peaks) of a plan that passes check() at some time step.

        Of each limit that is exceeded this gives the worst time step only.
        """
        m, bad, load = self.m, {}, dict(self.start)
        a, state, peaks = plan["assign"], State(self.m, plan["retired"]), {}
        fixed = [r for r in m.resources if r not in self.names.values()]

        def worst(xs, cap, why, r, use=None):
            if max(xs) > cap:
                t = max((t for t in range(self.n) if use is None or use[t]), key=lambda t: xs[t], default=None)
                if t is not None and xs[t] > cap:
                    bad.setdefault(t, why.format(self.name(r, t)))

        def arrive(v, h, leaving, why):
            for r in self.names:
                use = self.use.get((v, r))
                if not use or not any(use) or (h, r) not in load:
                    continue
                late = next((t for t in self.over.get((h, r), ()) if use[t]), None)
                if late is not None:
                    bad.setdefault(late, why.format(self.name(r, late))+" capacity")
                now = list(map(add, load[h, r], use))
                if leaving:
                    now = list(map(sub, now, self.freed(leaving, r)))
                worst(now, self.cap[h, r], why+" capacity", r, use)
                if (h, r) in self.brim and state.at.get(v) is not None:
                    worst(now, self.brim[h, r], why+" arrival limit", r, use)

        def put(v, h):
            src = state.at.get(v)
            for r in self.names:
                if (src, r) in load:
                    load[src, r] = list(map(sub, load[src, r], self.freed(v, r)))
                if (h, r) in load:
                    load[h, r] = list(map(add, load[h, r], self.use[v, r]))
            state.put(v, h)

        moved = [(v, h) for v, h in a.items() if h != m.current[v]]
        changed = {h for v, g in moved for h in (g, m.current[v])} | {s["to"] for s in plan.get("steps", ()) if "to" in s}

        def note(kind, hosts):
            for h in hosts & state.load.keys():
                rows = {r: ((x := max(xs)), dict(time_step=xs.index(x))) for r in self.names for xs in [load[h, r]]}
                for r in [*rows, *fixed]:
                    x, step = (Fraction(rows[r][0], self.unit[r]), rows[r][1]) if r in rows else (state.load[h][r], {})
                    row = peaks.setdefault(h, {}).setdefault(r, {})
                    if kind not in row or x > row[kind][0]:
                        row[kind] = x, step
        note("start", changed)
        if "steps" in plan:
            note("during", changed)
            for i, step in enumerate(plan["steps"], 1):
                if "swap" in step:
                    v, u = step["swap"]
                    legs = [(v, state.at[u], u), (u, state.at[v], v)]
                else:
                    legs = [(step["vm"], step["to"], None)]
                for v, h, leaving in legs:
                    arrive(v, h, leaving, f"step {i}: {v} to {h}: "+"{}")
                for v, h, _ in legs:
                    put(v, h)
                note("during", {h for _, h, _ in legs})
        else:
            for v, h in moved:
                for r in self.names:
                    late = next((t for t in self.over.get((h, r), ()) if self.use[v, r][t]), None)
                    if late is not None:
                        bad.setdefault(late, f"{v}: forbidden destination")
                put(v, h)
        note("end", changed)
        for h, r in list(load):
            if h in plan["retired"]:
                load[h, r] = [0]*self.n
                continue
            cap, late = self.cap[h, r], self.over.get((h, r))
            if late and cap:
                t = next((t for t in range(self.n) if load[h, r][t] > max(cap, self.start[h, r][t])), None)
                if t is not None:
                    bad.setdefault(t, f"{h}: {self.name(r, t)} capacity")
            else:
                worst(load[h, r], cap, h+": {} capacity", r)
            if (h, r) in self.end:
                end, first = self.end[h, r], self.start[h, r]
                if m.excused(h) and max(first) > end:
                    t = next((t for t in range(self.n) if load[h, r][t] > max(end, first[t])), None)
                    if t is not None:
                        bad.setdefault(t, f"{h}: {self.name(r, t)} end limit")
                else:
                    worst(load[h, r], end, h+": {} end limit", r)
        self.hit, self.fixed = {}, state.load
        for i, x in enumerate(self.rules):
            now, most = [load[x.host, x.resource][t] for t in x.steps], x.raised if m.excused(x.host) else x.limit
            if x.broken(now, most):
                self.hit[i] = self.highest(x, load)
                bad.setdefault(self.hit[i][0], x.why(now, most))
        out = {h: {r: {k: dict(load=_exact(x)) | step for k, (x, step) in row.items()} for r, row in rows.items()}
               for h, rows in sorted(peaks.items())}
        return bad, load, out

    def failures(self, plan, load, recovery):
        """({time step: broken rule}, {host that may fail: its tightest resource with time steps}) at the end of a plan."""
        m, a, bad, tight = self.m, plan["assign"], {}, {}
        react, up = m.failure, [h for h in m.hosts if h not in plan["retired"]]
        base = {k: max(xs) for k, xs in load.items()}
        for f in react.hosts:
            if f in plan["retired"]:
                continue
            extra = {}      # (host, resource, survivors) -> load that is shared among so many
            for s, resources in react.takeover.items():
                vs = [v for v, h in a.items() if m.service[v] == s]
                gone, left = [v for v in vs if a[v] == f], [a[v] for v in vs if a[v] != f]
                for r, name in self.names.items() if gone and left else ():
                    if name in resources:
                        lost = [sum(ys) for ys in zip(*(self.use[v, r] for v in gone))]
                        for h in left:
                            row = extra.get((h, r, len(left)))
                            extra[h, r, len(left)] = list(map(add, row, lost)) if row else lost
            back = {}
            for v, h in recovery.get(f, {}).items():
                for r in self.names:
                    if (v, r) in self.use:      # check() refuses any other VM.
                        back[h, r] = list(map(add, back[h, r], self.use[v, r])) if (h, r) in back else self.use[v, r]
            more = {}
            for h, r, k in extra:
                more.setdefault((h, r), []).append((k, extra[h, r, k]))
            best = None
            for h in up:
                for r in self.names if h != f else ():
                    k, times, xs = (h, r), 1, load[h, r]
                    if k in back:
                        xs = list(map(add, xs, back[k]))
                    if k in more:
                        times = lcm(*(j for j, _ in more[k]))
                        xs = [x*times for x in xs]
                        for j, ys in more[k]:
                            xs = [x+y*(times//j) for x, y in zip(xs, ys)]
                    cap, high = self.fail[k]*times, base[k] if xs is load[k] else max(xs)
                    if high > cap:
                        t = xs.index(high)
                        bad.setdefault(t, f"if {f} fails: {h}: {self.name(r, t)} capacity")
                    share = Fraction(high, cap) if cap else Fraction(0)
                    if best is None or (share, h, r) > best[0]:
                        t = xs.index(high)
                        best = (share, h, r), dict(host=h, resource=r, load=str(Fraction(xs[t], self.unit[r]*times)),
                                                   limit=str(Fraction(self.fail[k], self.unit[r])), time_step=t)
            if best:
                tight[f] = best[0][0], best[1]
        return bad, tight

    def balance(self, load, end, cost):
        """(Balance in a receipt, time steps that decide it). end has the final loads of the other resources."""
        from .balance import report
        m, steps, (tops, when) = self.m, set(), self.shares(load, end)
        for k, aim in m.balance.items():
            row = tops[1][k]
            high = max(row.values())
            if aim.guest:
                steps |= {when[1][k, h] for h, x in row.items() if x}
                continue
            steps |= {when[1][k, h] for h, x in row.items() if x == high or aim.target is not None and x > aim.target}
        out = report(m, *tops, cost)
        for k, row in out["resources"].items():
            if m.balance[k].guest:
                continue
            for at, side in zip(when, ("start", "end")):
                t = at[k, row[side]["host"]]
                if t is not None:
                    row[side]["time_step"] = t
        return out, steps-{None}

    def shares(self, load, end):
        """The highest share of each host per balanced resource, before and after, and the time step of each."""
        from .balance import fitting, roof
        m, back, tops, when = self.m, {name: r for r, name in self.names.items()}, [], []
        for table, rest in (self.start, m.start), (load, end):
            out, at = {}, {}
            for k, aim in m.balance.items():
                for h in m.hosts:
                    if aim.guest:
                        free = fitting(m, aim, h, dict.fromkeys(aim.guest, 0))
                        best = Fraction(0), None
                        for r, x in aim.guest.items():
                            real, t = Fraction(rest[h][r]) if rest and r not in back else Fraction(0), None
                            if r in back:
                                xs = table[h, back[r]]
                                real = Fraction(max(xs), self.cap[h, back[r]])*m.capacity[h][r] if m.capacity[h][r] else Fraction(0)
                                t = xs.index(max(xs))
                            best = max(best, (Fraction(free-max(0, min(free, (roof(m, h, r)-real)//x))), t), key=lambda x: x[0])
                        out.setdefault(k, {})[h], at[k, h] = best
                        continue
                    best = Fraction(0), None
                    for r in aim.of:
                        if not m.capacity[h][r]:
                            continue
                        if r in back:
                            xs = table[h, back[r]]
                            x = max(xs)
                            row = Fraction(x, self.cap[h, back[r]]), xs.index(x)
                        else:
                            row = Fraction(rest[h][r])/m.capacity[h][r] if rest else Fraction(0), None
                        best = max(best, row, key=lambda x: x[0])
                    out.setdefault(k, {})[h], at[k, h] = best
            tops.append(out)
            when.append(at)
        return tops, when

    def busiest(self, load, hosts, resources):
        """The time step at which one of these hosts is fullest, or None."""
        best = None
        for h, r in load:
            if h in hosts and self.names[r] in resources and self.cap[h, r]:
                x = max(load[h, r])
                share = Fraction(x, self.cap[h, r])
                if best is None or share > best[0]:
                    best = share, load[h, r].index(x)
        return best and best[1]


def numbers(xs, n):
    if type(xs) is not list:
        xs = [xs]*n
    return xs if all(type(x) is int and x >= 0 for x in xs) else [number(x) for x in xs]


def _exact(x):
    from .series import exact
    return exact(x)
