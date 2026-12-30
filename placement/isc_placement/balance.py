"""Even out load over hosts: what the goal is worth, and a search by direct moves that needs no solver.

The score of a resource is its weight times the share used on its fullest host, plus how far
all hosts together are above the target, if it has one. An aim with a guest counts instead how
many whole guests the load takes the place of, on all hosts. A plan has to pay `min_gain` per move.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from time import monotonic

from . import fields, name, names, number, require


@dataclass
class Aim:
    weight: Fraction
    target: Fraction | None
    of: list        # The highest of these resources counts, such as one per time step.
    guest: dict     # What one typical VM needs of each of them, or empty.
    keep: int       # How many guests should fit on all hosts together, and what each one short of that adds to the score.
    keep_weight: Fraction


def read_aims(rows, resources):
    require(type(rows) is dict and rows, "balance names no resource")
    out = {}
    for k, row in rows.items():
        require(name(k), "invalid balance")
        fields(row, [], ["weight", "target", "of", "guest", "keep", "keep_weight"])
        guest = row.get("guest", {})
        require("guest" not in row or type(guest) is dict and guest and not row.keys() & {"of", "target"},
                "a guest names what it needs of each resource, and takes no of or target")
        keep, extra = row.get("keep", 0), number(row.get("keep_weight", 0), "balance", k, "keep_weight")
        require(("keep" in row) == ("keep_weight" in row) and ("keep" not in row or "guest" in row and type(keep) is int and keep > 0 and extra > 0),
                "keep takes a number of guests, and needs keep_weight and a guest")
        guest = {r: number(x, "balance", k, "guest", r) for r, x in guest.items()}
        require(all(x > 0 for x in guest.values()), "a guest needs more than 0 of each resource it names")
        of = list(guest) or row.get("of", [k])
        require(names(of, resources) and of, f"balance: unknown resource {k}")
        weight = number(row.get("weight", 1), "balance", k, "weight")
        require(weight > 0, "a balance weight must be above 0")
        out[k] = Aim(weight, number(row["target"], "balance", k, "target") if "target" in row else None, of, guest, keep, extra)
    return out


def roof(m, h, r):
    """What h may hold of r at the end of a plan."""
    return min(m.capacity[h][r], m.asked_ends.get(h, {}).get(r, m.capacity[h][r]))


def fitting(m, aim, h, load):
    """How many more whole guests fit on h with this load, going by capacity and end limits alone."""
    return max(0, min((roof(m, h, r)-load[r])//x for r, x in aim.guest.items()))


def judge(m, tops):
    """(Score, details per resource) where tops has the highest share of each host per resource."""
    score, out = Fraction(0), {}
    for k, aim in m.balance.items():
        if aim.guest:
            score += aim.weight*sum(tops[k].values())
            empty = dict.fromkeys(aim.guest, 0)
            left = {h: int(fitting(m, aim, h, empty)-x) for h, x in tops[k].items()}
            out[k] = dict(guests=sum(left.values()), by_host=left)
            if aim.keep:
                out[k]["short"] = max(0, aim.keep-out[k]["guests"])
                score += aim.keep_weight*out[k]["short"]
            continue
        h = max(sorted(tops[k]), key=tops[k].get)
        row = out[k] = dict(peak=str(tops[k][h]), host=h)
        part = tops[k][h]
        if aim.target is not None:
            over = sum((x-aim.target for x in tops[k].values() if x > aim.target), Fraction(0))
            row.update(above_target=str(over), hosts_above=sorted(h for h, x in tops[k].items() if x > aim.target))
            part += over
        score += aim.weight*part
    return score, out


def tops(m, loads):
    return {k: {h: Fraction(fitting(m, aim, h, dict.fromkeys(aim.guest, 0))-fitting(m, aim, h, loads[h])) for h in m.hosts} if aim.guest else {h: max((loads[h][r]/m.capacity[h][r] for r in aim.of if m.capacity[h][r]), default=Fraction(0)) for h in m.hosts}
            for k, aim in m.balance.items()}


def report(m, before, after, cost):
    """The part of a receipt about balance. before and after are as from tops()."""
    (old, first), (new, last) = judge(m, before), judge(m, after)
    return dict(start=str(old), end=str(new), price=str(m.min_gain*cost), value=str(new+m.min_gain*cost),
                resources={k: dict(start=first[k], end=last[k]) for k in first})


def least(m, tape=None):
    """A score, prices of moves included, that no plan gets below, or None if this has no form for the goal.

    With n moves the hosts can lose n VMs in all, and each lowers the share of its host by at most what it uses there. For n moves the fullest host is brought
    down first, and the excess over the target by the largest VMs. What VMs add elsewhere is left out, but for the total, which has to go somewhere.
    """
    if m.optional or m.retire or m.pools:
        return None
    back = {name: r for r, name in tape.names.items()} if tape else {}

    def start(h, r):
        return tape.start[h, back[r]] if r in back else [m.start[h][r]]

    def size(h, r):
        return tape.cap[h, back[r]] if r in back else m.capacity[h][r]

    def leaves(v, r):
        return max(tape.freed(v, back[r])) if r in back else m.demand[v][r]*(1-m.keep[r])
    free = [v for v in m.vms if any(h != m.current[v] for h in m.reach[v])]
    n = len(free) if m.max_moves is None else min(m.max_moves, len(free))
    scores, cost = [], Fraction(0)
    for c in [0, *sorted(m.cost[v] for v in free)[:n]]:
        cost += c
        scores.append(m.min_gain*cost)
    for aim in m.balance.values():
        if aim.guest:
            continue        # At least 0.
        now = {h: max((Fraction(max(start(h, r)))/size(h, r) for r in aim.of if size(h, r)), default=Fraction(0)) for h in m.hosts}
        parts = {h: [] for h in m.hosts}
        for v in free:
            h = m.current[v]
            parts[h].append(max((Fraction(leaves(v, r))/size(h, r) for r in aim.of if size(h, r)), default=Fraction(0)))
        base, rest = Fraction(0), Fraction(0)       # What the total load needs, however well it is spread.
        for r in aim.of:
            sizes = [size(h, r) for h in m.hosts]
            if all(sizes):
                total, room = max(map(sum, zip(*(start(h, r) for h in m.hosts)))), sum(sizes)
                base = max(base, Fraction(total)/room)
                rest = max(rest, (total-aim.target*room)/max(sizes)) if aim.target is not None else rest
        cuts = []       # How much each VM can take off the excess. They get smaller on each host, so the largest of all are best.
        for h, xs in parts.items():
            xs.sort(reverse=True)
            over = max(Fraction(0), now[h]-aim.target) if aim.target is not None else Fraction(0)
            for x in xs:
                cuts.append(min(x, over))
                over -= cuts[-1]
        cuts.sort(reverse=True)
        over = sum((x-aim.target for x in now.values() if x > aim.target), Fraction(0)) if aim.target is not None else Fraction(0)
        later = {h: iter(xs) for h, xs in parts.items()}
        for i in range(n+1):
            scores[i] += aim.weight*(max(base, *now.values())+max(rest, over))
            if i < n:
                over -= cuts[i]
                h = max(now, key=now.get)
                x = next(later[h], None)
                if x is not None:       # Else the fullest host can get no lower.
                    now[h] = max(Fraction(0), now[h]-x)
    return min(scores)


def bounded(m, result, floor, tape=None):
    """The result with this bound on the score, or the one from least() if that is better."""
    rows = [dict(x) for x in result.get("objectives", ())] or [dict(name="balance", value=result["receipt"]["balance"]["value"], at_least=None, proven=False)]
    if rows[0]["name"] != "balance" or rows[0]["proven"]:
        return result
    known = [x for x in (floor, rows[0]["at_least"], least(m, tape)) if x is not None]
    if not known:
        return result
    value = Fraction(rows[0]["value"])
    low = min(value, max(map(Fraction, known)))
    rows[0].update(at_least=str(low), proven=low == value)
    return result | dict(objectives=rows)


class Descent:
    """Final loads of a plan in the solver's units, while VMs move one or two at a time."""

    def __init__(self, search, plan, room, stays):
        self.s, self.m, self.room, self.stays = search, search.m, room, stays
        m, self.at = self.m, dict(plan["assign"])
        self.hosts = [h for h in m.hosts if h not in plan["retired"]]
        size = len(m.resources)
        self.load = {h: [0]*size for h in self.hosts}
        self.share = {h: dict.fromkeys(search.goals, 0) for h in self.hosts}
        self.on = {h: set() for h in self.hosts}
        self.near = {}
        for a, b in m.apart:
            self.near.setdefault(a, set()).add(b)
            self.near.setdefault(b, set()).add(a)
        for v, h in m.current.items():
            if h in self.load:
                self.add(h, search.kept[v])
        for v, h in self.at.items():
            self.on[h].add(v)
            self.add(h, self.parts(v, h))
        self.sharp = True       # Count whole guests only.
        self.moves = Counter(m.service[v] for v, h in self.at.items() if m.current[v] not in (None, h))

    def parts(self, v, h):
        return self.s.parts(v, h)

    def add(self, h, xs, sign=1):
        self.load[h] = [a+sign*x for a, x in zip(self.load[h], xs)]
        row = self.share[h]
        for i in self.s.goals:
            if xs[i]:
                row[i] += sign*self.s.ticks(xs[i], h, i)

    def heat(self, h, less=(), more=()):
        """What h adds to the stand-in goal, after VMs leave and arrive."""
        row, s = self.share[h], self.s
        total = 0
        if s.guests:
            load = list(self.load[h])
            for vs, sign in (less, -1), (more, 1):
                for v in vs:
                    part = self.parts(v, h)
                    for i in s.sized:
                        load[i] += sign*part[i]
            for (_, sizes, roofs, most, *_), w in zip(s.guests, self.worth):
                left = [(roofs[h][i]-load[i])/x for i, x in sizes]
                total += w*(most[h]-max(0, int(min(left)//1) if self.sharp else min(left)))
        for w, target, level, of in self.levels:
            top = 0
            for i in of:
                x = row[i]
                for v in less:
                    d = self.parts(v, h)[i]
                    x -= s.ticks(d, h, i) if d else 0
                for v in more:
                    d = self.parts(v, h)[i]
                    x += s.ticks(d, h, i) if d else 0
                top = max(top, x)
            if target is not None and top > target:
                total += w*(top-target)
            if top > level:
                total += w*(top-level)
        return total

    def fits(self, v, h, leaving=None):
        m, s = self.m, self.m.service[v]
        if h not in self.s.fits[v] or h not in self.load:
            return False
        less = self.parts(leaving, h) if leaving else [0]*len(m.resources)
        if any(x and a-b+x > c for a, b, x, c in zip(self.load[h], less, self.parts(v, h), self.room[h])):
            return False
        if self.near.get(v, set()) & (self.on[h]-{leaving}):
            return False
        if s in m.caps and m.current[v] != h and sum(m.service[u] == s for u in self.on[h] if u != leaving) >= m.caps[s]:
            return False
        return True

    def price(self, v, h):
        """What it changes in move cost if v goes to h instead of where the plan has it."""
        m = self.m
        return self.s.gain*m.cost[v]*((m.current[v] not in (None, h))-(m.current[v] not in (None, self.at[v])))

    def allowed(self, *moves):
        m, count, total = self.m, Counter(), 0
        for v, h in moves:
            d = (m.current[v] not in (None, h))-(m.current[v] not in (None, self.at[v]))
            count[m.service[v]] += d
            total += d
        return ((m.max_moves is None or total <= 0 or self.moves.total()+total <= m.max_moves) and
                all(d <= 0 or s not in m.move_caps or self.moves[s]+d <= m.move_caps[s] for s, d in count.items()))

    def put(self, *moves):
        for v, h in moves:
            m, src = self.m, self.at[v]
            self.moves[m.service[v]] += (m.current[v] not in (None, h))-(m.current[v] not in (None, src))
            self.add(src, self.parts(v, src), -1)
            self.on[src].remove(v)
            self.add(h, self.parts(v, h))
            self.on[h].add(v)
            self.at[v] = h

    def run(self, cut, until, rng):
        """Bring hosts towards a level that is `cut` below the highest share, by the best move or exchange each time."""
        s = self.s
        self.levels, self.sharp = [], rng.random() < .5
        self.worth = []
        for w, sizes, roofs, _, keep, extra in s.guests:     # Guests count for more while there are too few.
            fit = sum(max(0, min((roofs[h][i]-self.load[h][i])//x for i, x in sizes)) for h in self.hosts)
            self.worth.append(w+extra*(fit <= keep))
        for w, target, of in s.aims:
            top = max(max(self.share[h][i] for i in of) for h in self.hosts)
            self.levels.append((w, target, int(top*(1-cut)), of))
        while monotonic() < until:
            now = {h: self.heat(h) for h in self.hosts}
            hot = [h for h in self.hosts if now[h]]
            best, single = (0, 0), []
            for h in hot:
                for v in sorted(self.on[h]-self.stays):
                    if monotonic() >= until:
                        return
                    left = self.heat(h, [v])-now[h]
                    for g in s.fits[v]:
                        if g == h or g not in self.load:
                            continue
                        d = left+self.heat(g, (), [v])-now[g]+self.price(v, g)
                        key = d, rng.random()
                        if d < 0 and key < best and self.fits(v, g) and self.allowed((v, g)):
                            best, single = key, [(v, g)]
            if not single:
                for h in hot:
                    for v in sorted(self.on[h]-self.stays):
                        if monotonic() >= until:
                            return
                        for g in s.fits[v]:
                            if g == h or g not in self.load:
                                continue
                            for u in self.on[g]-self.stays:
                                if h not in s.fits[u]:
                                    continue
                                if self.price(v, g)+self.price(u, h) >= now[h]+now[g]:
                                    continue
                                d = (self.heat(h, [v], [u])-now[h]+self.heat(g, [u], [v])-now[g] +
                                     self.price(v, g)+self.price(u, h))
                                if d < best[0] and self.fits(v, g, u) and self.fits(u, h, v) and self.allowed((v, g), (u, h)):
                                    best, single = (d, 0), [(v, g), (u, h)]
            if not single:
                return
            self.put(*single)
