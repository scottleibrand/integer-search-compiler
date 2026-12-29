"""Search for a proof that no plan scores better, and write it for Lean.

As in refute.py nothing here is trusted. The main tool is a set of prices on
limits, moves and retired hosts, taken from a linear program if OR-Tools is
installed. Optimal.lean recomputes the resulting bound in whole numbers.
"""
from fractions import Fraction
from time import monotonic
from .refute import Refuter, _Stop


class Bounder(Refuter):
    """Refute every plan that meets goal = dict(weights, missed, cost, peak)."""
    def __init__(self, case, goal, budget, until):
        super().__init__(case, budget, until)
        self.goal = goal
        self.tight = list(self.most)
        if goal["peak"] is not None:
            n, d = goal["peak"]
            self.tight = [min(m, (l["cap"]*n-1)//d if l["cap"] else 0) if l["selected"] else m
                          for m, l in zip(self.most, self.limits)]
        self.edited = {x["src"] for x in self.jobs if x["src"] and x["before"] != x["after"]}
        self.duals = None

    @staticmethod
    def stop(reason):
        return f".stop ({reason})" if reason.startswith((".roof", ".full", ".price")) else f".stop (.base ({reason}))"

    def touched(self, h, v=None):
        """Facts showing that h counts toward the peak, or None. v is about to be placed on h."""
        if not self.c["changed_only"] or h in self.edited or (v is not None and self.jobs[v]["src"] != h):
            return set()
        for u, g in self.at.items():
            if self.jobs[u]["src"] != g and h in (g, self.jobs[u]["src"]):
                return {(u, g)}
        return None

    def top(self, k, v):
        if self.tight[k] < self.most[k]:
            facts = self.touched(self.limits[k]["host"], v)
            if facts is not None:
                return self.tight[k], f".roof {k}", facts
        return super().top(k, v)

    def overall(self):
        found = super().overall()
        if found:
            return found
        roofs = [t if t < m and self.touched(l["host"]) is not None else m
                 for t, m, l in zip(self.tight, self.most, self.limits)]
        full = {}
        for k, l in enumerate(self.limits):
            if l["sticky"] and self.start[k] > roofs[k]:
                full.setdefault(l["host"], k)
        if len(full) > self.c["remove"]:
            return f".full [{','.join(map(str, full.values()))}]", set(self.at.items())
        for h, here in self.on.items():
            for k in self.rows.get(h, ()):
                # A host can start to count toward the peak after its VMs were placed.
                l = self.limits[k]
                load = self.start[k] if l["sticky"] else 0
                load += sum(self.jobs[u]["after"][l["dim"]] for u in here
                            if not l["sticky"] or self.jobs[u]["src"] != h)
                if load > roofs[k]:
                    return f".roof {k}", set(self.at.items())
        for p in self.candidates(roofs):
            got = self.price(p, roofs)
            if got:
                return got, set(self.at.items())
        return None

    def candidates(self, roofs):
        none = dict(missed=0, cost=0, move=0, pools=[0]*len(self.c["pools"]), rows={})
        if self.goal["missed"] is not None:
            yield none | dict(missed=1)
        if self.goal["cost"] is not None:
            yield none | dict(cost=1)
        if self.duals:
            yield self.duals
        found = self.program(roofs)
        if found:
            self.duals = found
            yield found
        elif found is None:
            for d in sorted({l["dim"] for l in self.limits}):
                yield none | dict(rows={k: 1 for k, l in enumerate(self.limits) if l["dim"] == d})

    def spare(self, k, roofs):
        """Room for arrivals, or for every resident too unless the limit keeps departed load."""
        return roofs[k]-(self.start[k] if self.limits[k]["sticky"] else 0)

    def choices(self, v):
        return [self.at[v]] if v in self.at else self.options[v]

    def price(self, p, roofs):
        """The ending as Lean source if these prices refute the goal, else None. Mirrors Optimal.lean."""
        c, g, jobs = self.c, self.goal, self.jobs
        rows = {k: w for k, w in p["rows"].items() if w and self.spare(k, roofs) >= 0}
        on = {}
        for k, w in rows.items():
            on.setdefault(self.limits[k]["host"], []).append((k, w))
        fee = {i: w for (i, _), w in zip(c["pools"], p["pools"])}
        left = sum(w*r for (_, r), w in zip(c["pools"], p["pools"])) + p["missed"]*(g["missed"] or 0)
        left += p["cost"]*(g["cost"] or 0) + p["move"]*(c["max_moves"] or 0)
        left += sum(w*self.spare(k, roofs) for k, w in rows.items())
        shut = {h: sum(w*self.spare(k, roofs) for k, w in on.get(h, ())) for h in self.online if h not in self.on}
        total, stuck = 0, []
        for v, x in enumerate(jobs):
            best = other = None
            src = x["src"]
            for h in self.choices(v):
                if h:
                    pay = p["cost"]*x["cost"]+p["move"] if src and src != h else 0
                    for k, w in on.get(h, ()):
                        if not (src == h and self.limits[k]["sticky"]):
                            pay += w*x["after"][self.limits[k]["dim"]]
                else:
                    pay = (p["missed"]*g["weights"][v] if x["optional"] else 0) + fee.get(x["pool"], 0)
                best = pay if best is None else min(best, pay)
                if h != src:
                    other = pay if other is None else min(other, pay)
            if best is None:
                return None
            total += best
            if src in shut:
                if other is None:
                    stuck.append(src)
                else:
                    shut[src] += other-best
        # A host with a VM that cannot leave never retires. Any price above the rest says so.
        big = 1+total+left+sum(shut.values())
        for h in stuck:
            shut[h] += big
        t = sorted(shut.values())[c["remove"]-1] if 0 < c["remove"] <= len(shut) else 0
        if left+sum(max(0, t-w) for w in shut.values()) >= total+c["remove"]*t:
            return None
        prices = ",".join(f"({k},{w})" for k, w in sorted(rows.items()))
        return (f'.price ⟨{p["missed"]},{p["cost"]},{p["move"]},[{",".join(map(str, p["pools"]))}],'
                f'[{prices}],{t},{2*big}⟩')

    def program(self, roofs):
        """Whole-number prices from a linear relaxation. False if it has a solution, None without OR-Tools."""
        try:
            from ortools.linear_solver import pywraplp
        except ImportError:
            return None
        lp = pywraplp.Solver.CreateSolver("GLOP")
        left = self.until-monotonic()
        if lp is None or left <= 0:
            raise _Stop
        lp.set_time_limit(int(left*1000)+1)
        inf, c, g = lp.infinity(), self.c, self.goal
        # z stretches every limit at once. The relaxation is empty exactly if z must be positive.
        z = lp.NumVar(0, inf, "")
        off = {h: lp.NumVar(0, 0 if h in self.on else 1, "") for h in self.online}
        row = lp.Constraint(c["remove"], c["remove"])
        for y in off.values():
            row.SetCoefficient(y, 1)

        def limit(most):
            size = max(1, most)
            r = lp.Constraint(-inf, most/size)
            r.SetCoefficient(z, -1)
            return r, size
        named = {}
        if g["missed"] is not None:
            named["missed"] = limit(g["missed"])
        if g["cost"] is not None:
            named["cost"] = limit(g["cost"])
        if c["max_moves"] is not None:
            named["move"] = limit(c["max_moves"])
        pools = {i: limit(r) for i, r in c["pools"]}
        possible = {}
        for v, x in enumerate(self.jobs):
            for h in self.choices(v):
                for k in self.rows.get(h, ()):
                    if h and not (self.limits[k]["sticky"] and x["src"] == h):
                        possible[k] = possible.get(k, 0)+x["after"][self.limits[k]["dim"]]
        rows = {}
        for k, need in possible.items():
            room = self.spare(k, roofs)
            if room >= 0 and (need > room or c["remove"]):
                rows[k] = r, size = limit(room)
                r.SetCoefficient(off[self.limits[k]["host"]], room/size)
        for v, x in enumerate(self.jobs):
            one = lp.Constraint(1, 1)
            for h in self.choices(v):
                a = lp.NumVar(0, inf, "")
                one.SetCoefficient(a, 1)
                if not h:
                    if x["optional"] and "missed" in named:
                        r, size = named["missed"]
                        r.SetCoefficient(a, g["weights"][v]/size)
                    if x["pool"]:
                        r, size = pools[x["pool"]]
                        r.SetCoefficient(a, 1/size)
                    continue
                if x["src"] and x["src"] != h:
                    for name, amount in (("cost", x["cost"]), ("move", 1)):
                        if name in named and amount:
                            r, size = named[name]
                            r.SetCoefficient(a, amount/size)
                if x["src"] == h and c["remove"]:
                    r = lp.Constraint(-inf, 1)
                    r.SetCoefficient(a, 1)
                    r.SetCoefficient(off[h], 1)
                for k in self.rows.get(h, ()):
                    if k in rows and not (self.limits[k]["sticky"] and x["src"] == h):
                        amount = x["after"][self.limits[k]["dim"]]
                        if amount:
                            r, size = rows[k]
                            r.SetCoefficient(a, amount/size)
        lp.Minimize(z)
        if lp.Solve() != pywraplp.Solver.OPTIMAL:
            raise _Stop
        if z.solution_value() < 1e-9:
            return False
        every = [*named.values(), *pools.values(), *rows.values()]
        scale = 10**6*max((size for _, size in every), default=1)

        def whole(entry):
            r, size = entry
            return max(0, round(-r.dual_value()/size*scale))
        return dict(missed=0, cost=0, move=0) | {k: whole(r) for k, r in named.items()} | dict(
            pools=[whole(pools[i]) for i, _ in c["pools"]], rows={k: whole(r) for k, r in rows.items()})


def bound(case, goal, *, budget=200_000, seconds=5):
    """Lean items refuting every plan that meets the goal, or None."""
    r = Bounder(case, goal, budget, monotonic()+seconds)
    try:
        found = r.prove(False) or r.prove(True)
    except (_Stop, RecursionError):
        return None
    return found and found[0]


def goals(weights, missed, cost, peak):
    """One goal per objective. Refuting all three proves the lexicographic optimum. None needs no proof."""
    peak = Fraction(peak)
    row = dict(weights=weights, missed=missed, cost=None, peak=None)
    return [row | dict(missed=missed-1) if missed else None, row | dict(cost=cost-1) if cost else None,
            row | dict(cost=cost, peak=(peak.numerator, peak.denominator)) if peak else None]
