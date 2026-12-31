"""End limits that may be exceeded at some time steps, such as a 95th percentile over business hours."""
from fractions import Fraction
from math import ceil

from . import number, require


class Rule:
    """At most `most` of these time steps end above `limit` on a host. Loads are in whole units, 1/unit of the resource each.

    With `part`, the percentile lies between two ranks: that much of the way from the highest load once `most` are left out to the one above it.
    With fewer time steps than the whole rule has, it allows more, never less, as loads are never below 0.
    """
    def __init__(self, host, resource, limit, most, steps, start, table, unit, raised=None, part=0):
        self.part = part
        self.host, self.resource, self.limit, self.most, self.steps, self.unit = host, resource, limit, most, list(steps), unit
        self.start, self.table, self.memo = start, table, {}
        # What the host may have instead if it need not get better.
        self.raised = max(limit, self.value(start)) if raised is None else raised

    def __str__(self):
        return f"{self.host}: {self.resource} at most {self.limit}/{self.unit} at all but {self.most} of the time steps {self.steps}"
    __repr__ = __str__

    def value(self, loads):
        """The percentile: the highest load once the `most` highest are left out, or between that and the next above."""
        xs = sorted(loads, reverse=True)[:self.most+1]
        low = xs[self.most] if len(xs) > self.most else 0
        return low+self.part*(xs[self.most-1]-low) if self.part and len(xs) >= self.most else low

    def use(self, v):
        if v not in self.memo:
            xs = self.table.get((v, self.resource))      # None: load that never moves, which start has.
            self.memo[v] = None if xs is None else [xs[t] for t in self.steps]
        return self.memo[v]

    def at(self, steps):
        """The same rule at some of its time steps."""
        keep = [i for i, t in enumerate(self.steps) if t in steps]
        return Rule(self.host, self.resource, self.limit, self.most, [self.steps[i] for i in keep], [self.start[i] for i in keep], self.table, self.unit, self.raised, self.part)

    def loads(self, moved):
        """The loads after these [(VM, from, to)]."""
        out = self.start
        for v, src, dst in moved:
            if self.host in (src, dst) and src != dst and self.use(v):
                sign = 1 if dst == self.host else -1
                out = [x+sign*y for x, y in zip(out, self.use(v))]
        return out

    def over(self, loads, limit):
        return sum(x > limit for x in loads)

    def broken(self, loads, limit=None):
        return self.value(loads) > (self.limit if limit is None else limit)

    def why(self, loads, limit):
        """What to say if these loads break it."""
        what = f"{self.host}: {self.resource} end percentile: "
        return what+(f"{float(Fraction(self.value(loads), self.unit)):g} is over {float(Fraction(limit, self.unit)):g}" if self.part else
                     f"{self.over(loads, limit)} time steps over the limit, {self.most} may be")


def read_rules(tape, spec):
    """The rules of end_percentiles: {host: {resource: {limit, percentile or may_exceed, steps, interpolate}, or a list of those}}."""
    m, out = tape.m, []
    require(type(spec) is dict and all(h in m.capacity and type(row) is dict for h, row in spec.items()), "invalid end_percentiles")
    for h, row in spec.items():
        for r, x, what in ((r, y, f"end_percentiles: {h}: {r}"+(f" ({i})" if type(x) is list else "")) for r, x in row.items() for i, y in enumerate(x if type(x) is list and x else [x])):
            require(r in tape.series, f"{what} needs a time series")
            require(type(x) is dict and "limit" in x and not x.keys()-{"limit", "percentile", "may_exceed", "steps", "interpolate"} and ("percentile" in x) != ("may_exceed" in x),
                    f"{what} takes a limit, percentile or may_exceed, steps and interpolate")
            between, part = x.get("interpolate", False), 0
            require(type(between) is bool and (not between or "percentile" in x), f"{what}: interpolate is true or false, and goes with percentile")
            steps = x.get("steps", list(range(tape.n)))
            require(type(steps) is list and steps and all(type(t) is int and 0 <= t < tape.n for t in steps) and len(set(steps)) == len(steps),
                    f"{what}: steps must be different numbers from 0 to {tape.n-1}")
            if "percentile" in x:
                p = number(x["percentile"], what, "percentile")
                require(0 < p <= 100, f"{what}: percentile must be above 0 and at most 100")
                most = len(steps)-ceil(p*len(steps)/100)
                if between:         # As in Prometheus, and the usual way elsewhere.
                    at = p*(len(steps)-1)/100
                    most, part = len(steps)-1-at.numerator//at.denominator, at-at.numerator//at.denominator
            else:
                most = x["may_exceed"]
                require(type(most) is int and 0 <= most < len(steps), f"{what}: may_exceed must be a number of time steps below that of steps")
            require(not m.keep[tape.names[r]], f"{what} does not support departure_credit")
            limit = number(x["limit"], what, "limit")
            if h in m.start:
                steps, unit = sorted(steps), tape.unit[r]
                out.append(Rule(h, r, limit*unit if part else limit.numerator*unit//limit.denominator, most, steps, [tape.start[h, r][t] for t in steps], tape.use, unit, part=part))
    return out


def report(rule, now):
    """What a receipt says about a rule, with the loads at all of its time steps."""
    from .series import exact
    return dict(limit=exact(Fraction(rule.limit, rule.unit)), start=exact(Fraction(rule.value(rule.start), rule.unit)), end=exact(Fraction(rule.value(now), rule.unit)),
                steps_over=rule.over(now, rule.limit), may_exceed=rule.most, of=len(rule.steps))


def source(snapshot, plan, tape):
    """A Lean file that proves the rules for a plan, or None without rules."""
    from .proof import library
    m, rows = tape.m, []
    moved = [(v, m.current[v], h) for v, h in plan["assign"].items() if h != m.current[v]]

    def many(xs):
        return "["+", ".join(map(str, xs))+"]"
    for rule in tape.rules:
        limit = rule.raised if m.excused(rule.host) and rule.broken(rule.loads(moved)) else rule.limit
        come = [many(rule.use(v)) for v, a, b in moved if b == rule.host and rule.use(v)]
        go = [many(rule.use(v)) for v, a, b in moved if a == rule.host and rule.use(v)]
        # A load that at most `most` steps exceed, and one that fewer do.
        xs = sorted(rule.loads(moved), reverse=True)
        low, high = (xs[rule.most], xs[rule.most-1]) if rule.part else (limit, limit)
        limit, part = Fraction(limit), Fraction(rule.part)
        whole = part.denominator*limit.denominator
        rows.append(f"  -- {len(rows)}\n  ⟨{many(rule.start)},\n   [{', '.join(come)}],\n   [{', '.join(go)}],\n   {low}, {rule.most}, {high}, {int(part*whole)}, {whole}, {int(limit*whole)}⟩")
    if not rows:
        return None
    return library("Percentile")+"\n\nnamespace Site\nopen Percentile\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\ndef rules : List Rule := [\n"+",\n".join(rows)+"""]

/-- On every host with a rule, the percentile is within the limit. Both are times `whole`. -/
theorem within : ∀ r ∈ rules, r.value ≤ r.limit := all_within rules (by decide +kernel)

end Site
"""
