"""Search for a proof that no plan scores better, and write it for Lean.

As in refute.py nothing here is trusted. The main tool is a set of prices on
limits, moves and retired hosts, taken from a linear program if OR-Tools is
installed. Optimal.lean recomputes the resulting bound in whole numbers.
"""
from fractions import Fraction
from time import monotonic
from .refute import Refuter, _Stop


class Bounder(Refuter):
    """Refute every plan that meets goal = dict(weights, missed, cost, peak, ordered)."""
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
        return f".stop ({reason})" if reason.startswith((".roof", ".full", ".price", ".jam")) else f".stop (.base ({reason}))"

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
            if self.base[k] > roofs[k]:
                full.setdefault(l["host"], k)
        if len(full) > self.c["remove"]:
            return f".full [{','.join(map(str, full.values()))}]", set(self.at.items())
        for h, here in self.on.items():
            for k in self.rows.get(h, ()):
                # A host can start to count toward the peak after its VMs were placed.
                if self.base[k]+sum(self.adds(u, k) for u in here) > roofs[k]:
                    return f".roof {k}", set(self.at.items())
        if self.goal["ordered"]:
            found = self.deadlock()
            if found:
                return found
        for p in self.candidates(roofs):
            got = self.price(p, roofs)
            if got:
                return got, set(self.at.items())
        return None

    def blocked(self, v, there, wait, stay):
        """Whether v cannot arrive while wait and stay are where they started and there have arrived."""
        h = self.at[v]
        rests = {u for u in (*wait, *stay) if u != v and self.jobs[u]["src"] == h and (u in wait or self.at[u] == h)}
        for _, j, where, most, packed in self.crossed(v, h):
            if packed or most <= sum(u != v and (
                    where.get(self.jobs[u]["src"]) == j and (u in wait or u in stay and where.get(self.at[u]) == j) or
                    u in there and where.get(self.at[u]) == j) for u in self.members[self.jobs[v]["service"]]):
                return True
        came = [u for u in there if self.at[u] == h]
        for k in self.rows.get(h, ()):
            l = self.limits[k]
            if l["last"]:
                continue        # Moves may exceed it.
            d = l["dim"]
            need = self.jobs[v]["after"][d]*self.unit[k]
            if need and ((self.c["no_worse"] and self.start[k] > l["cap"]) or
                         need+self.base[k]+sum(self.jobs[u]["after"][d] for u in rests)*l["free"] +
                         sum(self.adds(u, k) for u in came) > l["cap"]):
                return True
        others = {*rests, *came}
        return any(u in others and u != v for _, u in self.partners.get(v, ()))

    def settled(self):
        """Known VMs that stay on their host, or in one of their domains."""
        return {v for v, h in self.at.items() if h and (h == self.jobs[v]["src"] or any(
            where.get(h) == where.get(self.jobs[v]["src"]) for _, where, *_ in self.zones.get(self.jobs[v]["service"], ())))}

    def ends(self, v):
        """The hosts and domains whose room depends on when v moves."""
        src, dst = self.jobs[v]["src"], self.at[v]
        return {h for h in (src, dst) if h} | {
            (k, j) for k, where, *_ in self.zones.get(self.jobs[v]["service"], ())
            if where.get(src) != where.get(dst) for j in (where.get(src), where.get(dst)) if j is not None}

    def movers(self):
        return {v for v, h in self.at.items() if h and h != self.jobs[v]["src"]}

    def deadlock(self):
        """Few VMs that block each other whichever goes first, whatever the others do."""
        group = self.movers()
        stay = self.settled()

        def shrink(group, stay):
            while True:
                free = {v for v in group if not self.blocked(v, (), group, stay)}
                if not free:
                    return group
                group = group-free
        group = shrink(group, stay)
        if not group:
            return None
        ends, crowded = {self.at[v] for v in group}, {self.jobs[v]["service"] for v in group} & self.zones.keys()
        stay = {v for v in stay-group if self.at[v] in ends or self.jobs[v]["service"] in crowded}
        for v in sorted(group | stay, key=lambda v: (v in group, v)):
            if v in stay:
                if shrink(group, stay-{v}) == group:
                    stay = stay-{v}
            elif v in group:
                group = shrink(group-{v}, stay) or group
        return f".jam [{','.join(map(str, sorted(group)))}]", {(v, self.at[v]) for v in group | stay}

    def leaf(self):
        """Try every order of moves that share hosts. Lean repeats the same walk."""
        if not self.goal["ordered"]:
            return None
        todo, stay = self.movers(), self.settled()
        while todo:
            group, grew = {todo.pop()}, True
            while grew:
                ends = set().union(*map(self.ends, group))
                more = {v for v in todo if self.ends(v) & ends}
                todo -= more
                group |= more
                grew = bool(more)
            steps = 5_000

            def jam(there, wait):
                nonlocal steps
                steps -= len(wait)
                return steps > 0 and bool(wait) and all(
                    self.blocked(v, there, wait, stay) or jam((v, *there), wait-{v}) for v in sorted(wait))
            if jam((), frozenset(group)):
                return f".jam [{','.join(map(str, sorted(group)))}]", set(self.at.items())
        return None

    def candidates(self, roofs):
        none = dict(missed=0, cost=0, move=0, groups=[0]*len(self.c["move_caps"]), pools=[0]*len(self.c["pools"]), areas={}, rows={})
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
        """Room beyond what the host's own VMs leave behind."""
        return roofs[k]-self.base[k]

    def choices(self, v):
        return [self.at[v]] if v in self.at else self.options[v]

    def price(self, p, roofs):
        """The ending as Lean source if these prices refute the goal, else None. Mirrors Optimal.lean."""
        c, g, jobs = self.c, self.goal, self.jobs
        rows = {k: w for k, w in p["rows"].items() if w and self.spare(k, roofs) >= 0}
        on = {}
        for k, w in rows.items():
            on.setdefault(self.limits[k]["host"], []).append((k, w))
        fee = {i: w for (i, *_), w in zip(c["pools"], p["pools"])}
        toll = {i: w for (i, _), w in zip(c["move_caps"], p["groups"])}
        left = sum(w*r for (_, r, *_), w in zip(c["pools"], p["pools"])) + p["missed"]*(g["missed"] or 0)
        left += sum(w*n for (_, n), w in zip(c["move_caps"], p["groups"]))
        left += p["cost"]*(g["cost"] or 0) + p["move"]*(c["max_moves"] or 0)
        left += sum(w*self.spare(k, roofs) for k, w in rows.items())
        areas = {(k, j): w for (k, j), w in p["areas"].items() if w}
        left += sum(w*most[j] for zones in self.zones.values() for k, _, most, _ in zones
                    for j in range(len(most)) if (w := areas.get((k, j))))
        shut = {h: sum(w*self.spare(k, roofs) for k, w in on.get(h, ())) for h in self.online if h not in self.on}
        total, stuck = 0, []
        for v, x in enumerate(jobs):
            best = other = None
            src = x["src"]
            for h in self.choices(v):
                if h:
                    pay = p["cost"]*x["cost"]+p["move"]+toll.get(x["group"], 0) if src and src != h else 0
                    for k, w in on.get(h, ()):
                        pay += w*self.adds(v, k)
                    if areas:
                        pay += sum(areas.get((k, where[h]), 0) for k, where, *_ in self.zones.get(x["service"], ()))
                else:
                    pay = (p["missed"]*g["weights"][v] if x["optional"] and p["missed"] else 0) + fee.get(x["pool"], 0)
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
        fences = [[areas.get((k, j), 0) for j in range(len(c["domains"][kind]))] for k, (kind, *_) in enumerate(c["spreads"])]
        fences = ",".join(f"[{','.join(map(str, ws))}]" for ws in fences) if areas else ""
        prices = ",".join(f"({k},{w})" for k, w in sorted(rows.items()))
        return (f'.price ⟨{p["missed"]},{p["cost"]},{p["move"]},[{",".join(map(str, p["groups"]))}],'
                f'[{",".join(map(str, p["pools"]))}],'
                f'[{fences}],[{prices}],{t},{2*big}⟩')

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
        groups = {i: limit(n) for i, n in c["move_caps"]}
        pools = {i: limit(r) for i, r, *_ in c["pools"]}
        areas = {}
        for s, zones in self.zones.items():
            for k, where, most, _ in zones:
                for j, n in enumerate(most):
                    if sum(any(where.get(h) == j for h in self.choices(v)) for v in self.members.get(s, ())) > n:
                        areas[k, j] = limit(n)
        possible = {}
        for v, x in enumerate(self.jobs):
            for h in self.choices(v):
                for k in self.rows.get(h, ()):
                    if h:
                        possible[k] = possible.get(k, 0)+self.adds(v, k)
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
                    if x["group"] in groups:
                        r, size = groups[x["group"]]
                        r.SetCoefficient(a, 1/size)
                if x["src"] == h and c["remove"]:
                    r = lp.Constraint(-inf, 1)
                    r.SetCoefficient(a, 1)
                    r.SetCoefficient(off[h], 1)
                for k, where, *_ in self.zones.get(x["service"], ()):
                    if (k, where[h]) in areas:
                        r, size = areas[k, where[h]]
                        r.SetCoefficient(a, 1/size)
                for k in self.rows.get(h, ()):
                    if k in rows:
                        amount = self.adds(v, k)
                        if amount:
                            r, size = rows[k]
                            r.SetCoefficient(a, amount/size)
        lp.Minimize(z)
        if lp.Solve() != pywraplp.Solver.OPTIMAL:
            raise _Stop
        if z.solution_value() < 1e-9:
            return False
        every = [*named.values(), *groups.values(), *pools.values(), *areas.values(), *rows.values()]
        scale = 10**6*max((size for _, size in every), default=1)

        def whole(entry):
            r, size = entry
            return max(0, round(-r.dual_value()/size*scale))
        return dict(missed=0, cost=0, move=0) | {k: whole(r) for k, r in named.items()} | dict(
            groups=[whole(groups[i]) for i, _ in c["move_caps"]],
            pools=[whole(pools[i]) for i, *_ in c["pools"]], areas={k: whole(r) for k, r in areas.items()},
            rows={k: whole(r) for k, r in rows.items()})


def bound(case, goal, *, budget=200_000, seconds=5):
    """Lean items refuting every plan that meets the goal, or None."""
    r = Bounder(case, goal, budget, monotonic()+seconds)
    try:
        found = r.prove(False) or r.prove(True)
    except (_Stop, RecursionError):
        return None
    return found and found[0]


def goals(weights, missed, cost, peak, ordered=False):
    """One goal per objective. Refuting all three proves the lexicographic optimum. None needs no proof.

    With ordered, only plans whose moves have a direct order need refuting.
    """
    peak = Fraction(peak)
    row = dict(weights=weights, missed=missed, cost=None, peak=None, ordered=ordered)
    return [row | dict(missed=missed-1) if missed else None, row | dict(cost=cost-1) if cost else None,
            row | dict(cost=cost, peak=(peak.numerator, peak.denominator)) if peak else None]


NO_ORDER = dict(weights=[], missed=None, cost=None, peak=None, ordered=True)
