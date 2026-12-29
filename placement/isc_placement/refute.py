"""Search for a proof that no final assignment exists, and write it for Lean.

Nothing here is trusted by the Lean replay. Refute.lean rechecks every step
against the same numeric case that a plan's replay uses.
"""
from functools import cached_property
from time import monotonic


class _Stop(Exception):
    pass


class Refuter:
    """Case split over destinations. A fact is (VM number, host number), with host 0 for unplaced.

    Each proof is (items, facts used). Splits whose fact a branch never used
    are dropped, so a small conflict in a large fleet stays a small proof.
    """
    def __init__(self, case, budget, until):
        self.c, self.budget, self.until = case, budget, until
        self.jobs, self.limits = case["jobs"], case["limits"]
        self.online = case["online"]
        on = set(self.online)
        self.must = [not x["optional"] and (not x["pool"] or not x["src"]) for x in self.jobs]
        self.options = [[0]*(not must) + [h for h in x["allowed"] if h in on]
                        for x, must in zip(self.jobs, self.must)]
        self.unit = [l["stay"]+l["free"] for l in self.limits]
        self.start, self.base, self.most, self.excused = [], [], [], []
        self.rows = {}
        for k, l in enumerate(self.limits):
            mine = [x for x in self.jobs if x["src"] == l["host"]]
            start = sum(x["before"][l["dim"]] for x in mine)*self.unit[k]
            excused = case["no_worse"] and not l["last"] and start > l["cap"] and (not l["physical"] or l["cap"] != 0)
            self.start.append(start)
            self.base.append(sum(x["after"][l["dim"]] for x in mine)*l["stay"])
            self.excused.append(excused)
            self.most.append(start if excused else l["cap"])
            self.rows.setdefault(l["host"], []).append(k)
        self.partners = {}
        for k, (a, b) in enumerate(case["apart"]):
            self.partners.setdefault(a, []).append((k, b))
            self.partners.setdefault(b, []).append((k, a))
        self.banned = {}
        for k, row in enumerate(case["forbidden"]):
            for v, h in row:
                self.banned.setdefault((v, h), []).append((k, row))
        self.at, self.on = {}, {}
        self.zones, self.members = {}, {}     # service -> [(spread, {host: domain}, most VMs, whether it starts over)]
        for v, x in enumerate(self.jobs):
            self.members.setdefault(x["service"], []).append(v)
        for k, (kind, s, cap) in enumerate(case["spreads"]):
            where = {h: j for j, hs in enumerate(case["domains"][kind]) for h in hs if h in on}
            begin = [0]*len(case["domains"][kind])
            for v in self.members.get(s, ()):
                if self.jobs[v]["src"] in where:
                    begin[where[self.jobs[v]["src"]]] += 1
            packed = [case["no_worse"] and n > cap for n in begin]
            self.zones.setdefault(s, []).append((k, where, [n if p else cap for n, p in zip(begin, packed)], packed))

    def crossed(self, v, h):
        """The domains v would enter by going to h: (spread, domain, where, most, whether it starts over)."""
        x = self.jobs[v]
        return [(k, where[h], where, most[where[h]], packed[where[h]])
                for k, where, most, packed in self.zones.get(x["service"], ())
                if h in where and where[h] != where.get(x["src"])]

    def within(self, s, where, js):
        """VMs of service s that must end in the domains js: those without another option, and the other known ones."""
        sure, known = [], []
        for u in self.members[s]:
            if self.must[u] and self.options[u] and all(where[g] in js for g in self.options[u]):
                sure.append(u)
            elif where.get(self.at.get(u)) in js:
                known.append(u)
        return sure, known

    def adds(self, v, k):
        """Load that v adds to limit k by being on its host, beyond what the host's own VMs leave behind."""
        x, l = self.jobs[v], self.limits[k]
        return x["after"][l["dim"]]*(l["free"] if x["src"] == l["host"] else self.unit[k])

    @staticmethod
    def stop(reason):
        return f".stop ({reason})"

    def top(self, k, v):
        """The most limit k permits once v is on its host, the reason to cite, and facts needed for it."""
        return self.most[k], f".limit {k}", set()

    def clash(self, v, h):
        """A reason v cannot be on h given the current facts, with the other facts it needs."""
        for k, row in self.banned.get((v, h), ()):
            if all(self.at.get(u) == g for u, g in row if u != v) and all(g == h for u, g in row if u == v):
                return f".row {k}", {p for p in row if p[0] != v}
        x, c = self.jobs[v], self.c
        if h:
            here = self.on.get(h, ())
            for k in self.rows.get(h, ()):
                need = self.adds(v, k)
                if need and self.excused[k] and x["src"] != h:
                    return f".limit {k}", set()
                most, why, facts = self.top(k, v)
                room = most-self.base[k]-need
                if room < 0:
                    return why, facts
                sizes = sorted(((self.adds(u, k), u) for u in here), reverse=True)
                if sum(s for s, _ in sizes) > room:
                    for s, u in sizes:
                        facts.add((u, h))
                        room -= s
                        if room < 0:
                            return why, facts
            for k, u in self.partners.get(v, ()):
                if self.at.get(u) == h and not (c["no_worse"] and x["src"] == h == self.jobs[u]["src"]):
                    return f".apart {k}", {(u, h)}
            for k, j, _, _, packed in self.crossed(v, h):
                if packed:
                    return f".entry {k} {j}", set()
            for k, where, most, _ in self.zones.get(x["service"], ()):
                j = where[h]
                sure, known = self.within(x["service"], where, {j})
                short = most[j]-len(sure)+(v in sure)       # How many others may join v.
                if len(known) >= max(0, short):
                    return f".spread {k} [{j}]", {(u, self.at[u]) for u in known[:max(0, short)]}
            if h not in self.on and len(self.on)+1+c["remove"] > len(self.online):
                return (f".hosts [{','.join(map(str, [h, *self.on]))}]",
                        {(us[0], g) for g, us in self.on.items()})
            if c["max_moves"] is not None and x["src"] and x["src"] != h:
                away = [u for u, g in self.at.items() if self.gone(u, g)]
                if self.stuck+len(away)+(not self.counted(v)) > c["max_moves"]:
                    return ".moves 0", {(u, self.at[u]) for u in away}
            if x["src"] and x["src"] != h:
                for g, most in c["move_caps"]:
                    if g == x["group"]:
                        away = [u for u, i in self.at.items() if self.gone(u, i) and self.jobs[u]["group"] == g]
                        if self.leavers(g)+len(away)+(not self.counted(v)) > most:
                            return f".group {g} {most}", {(u, self.at[u]) for u in away}
        if x["pool"]:
            k, (_, remove, _) = next((k, p) for k, p in enumerate(c["pools"]) if p[0] == x["pool"])
            same = [u for u, y in enumerate(self.jobs) if y["pool"] == x["pool"]]
            facts = {(u, self.at[u]) for u in same if u in self.at and bool(self.at[u]) == bool(h)}
            if len(facts)+1 > (len(same)-remove if h else remove):
                return f".pool {k}", facts
        return None

    @cached_property
    def stuck(self):
        """VMs that must leave because their current host is not an option."""
        return sum(must and x["src"] != 0 and x["src"] not in opts
                   for x, must, opts in zip(self.jobs, self.must, self.options))

    def leavers(self, g):
        """Those of stuck in one group."""
        return sum(self.counted(v) and x["src"] != 0 for v, x in enumerate(self.jobs) if x["group"] == g)

    def counted(self, u):
        """Whether stuck already includes u."""
        return self.must[u] and self.jobs[u]["src"] not in self.options[u]

    def gone(self, u, g):
        src = self.jobs[u]["src"]
        return src and g and g != src and not self.counted(u)

    def overall(self):
        """A reason that weighs many VMs at once, or None."""
        c = self.c
        closed = {}
        for k, l in enumerate(self.limits):
            if self.base[k] > self.most[k]:
                closed.setdefault(l["host"], k)
        if len(closed) > c["remove"]:
            return f".closed [{','.join(map(str, closed.values()))}]", set()
        for g, most in c["move_caps"]:
            if self.leavers(g) > most:
                return f".group {g} {most}", set()
        for s, zones in self.zones.items():
            for k, where, most, _ in zones:
                sets = {frozenset(where.values())}
                sets |= {frozenset(where[h] for h in self.options[v]) for v in self.members.get(s, ()) if self.must[v]}
                for js in sets:
                    sure, known = self.within(s, where, js) if s in self.members else ([], [])
                    if len(sure)+len(known) > sum(most[j] for j in js):
                        return f".spread {k} [{','.join(map(str, sorted(js)))}]", {(u, self.at[u]) for u in known}
        keep = len(self.online)-c["remove"]
        if c["max_moves"] is not None:
            count, rest = self.stuck, dict.fromkeys((h for h in self.online if h not in self.on), 0)
            for v, x in enumerate(self.jobs):
                if v in self.at and self.gone(v, self.at[v]):
                    count += 1
                elif self.must[v] and x["src"] in self.options[v] and x["src"] in rest:
                    rest[x["src"]] += 1
            t = sorted(rest.values())[c["remove"]-1] if 0 < c["remove"] <= len(rest) else 0
            if count+c["remove"]*t-sum(max(0, t-w) for w in rest.values()) > c["max_moves"]:
                return f".moves {t}", set(self.at.items())
        pools = {frozenset(self.online): None}
        for v, opts in enumerate(self.options):
            if self.must[v] and v not in self.at and opts:
                pools.setdefault(frozenset(opts))
        dims = {}
        for k, l in enumerate(self.limits):
            if self.unit[k]:
                caps = dims.setdefault(l["dim"], {})        # The lower of a host's two limits.
                caps[l["host"]] = min(caps.get(l["host"], (self.most[k], self.unit[k], l["last"])),
                                      (self.most[k], self.unit[k], l["last"]))
        for hs in pools:
            inside = [(v, x) for v, x in enumerate(self.jobs) if not x["pool"] and
                      (self.at[v] in hs if v in self.at else self.must[v] and hs.issuperset(self.options[v]))]
            for d, caps in dims.items():
                if not hs or not hs <= caps.keys():
                    continue        # Some host has no such limit.
                unit = caps[next(iter(hs))][1]
                sizes = sorted((caps[h][0] for h in hs), reverse=True)
                t = sizes[keep-1] if 0 < keep < len(sizes) else 0
                room = keep*t+sum(max(0, s-t) for s in sizes) if keep else 0
                if sum(x["after"][d] for _, x in inside)*unit > room:
                    ends = [h for h in sorted(hs) if caps[h][2]]
                    return (f".room {d} {t} [{','.join(map(str, sorted(hs)))}] [{','.join(map(str, ends))}]",
                            {(v, self.at[v]) for v, x in inside if v in self.at and not (
                                self.must[v] and hs.issuperset(self.options[v]))})
        return None

    def leaf(self):
        """A reason against the plan that the current facts spell out in full, or None."""
        return None

    def put(self, v, h):
        self.at[v] = h
        if h:
            self.on.setdefault(h, []).append(v)

    def take(self, v):
        h = self.at.pop(v)
        if h:
            self.on[h].remove(v)
            if not self.on[h]:
                del self.on[h]

    def prove(self, search):
        """Return (items, facts used) refuting the current facts, or None without search."""
        forced = []        # (VM, options, clashes, live option)
        try:
            why = None
            while why is None:
                best, moved = None, False
                for v, opts in enumerate(self.options):
                    if v in self.at:
                        continue
                    self.budget -= 1
                    if self.budget < 0 or monotonic() > self.until:
                        raise _Stop
                    dead = {h: self.clash(v, h) for h in opts}
                    live = [h for h in opts if dead[h] is None]
                    if not live:
                        why = self.join(v, opts, {h: ([self.stop(r)], fs) for h, (r, fs) in dead.items()})
                        break
                    if len(live) == 1:
                        forced.append((v, opts, dead, live[0]))
                        self.put(v, live[0])
                        moved = True
                    elif best is None or len(live) < best[0]:
                        best = len(live), v, opts, dead
                if why or moved:
                    continue
                found = self.overall() or (best is None and self.leaf())
                if found:
                    why = [self.stop(found[0])], found[1]
                elif best is None or not search:
                    return None
                else:
                    _, v, opts, dead = best
                    kids = {}
                    for h in opts:
                        if dead[h]:
                            kids[h] = [self.stop(dead[h][0])], dead[h][1]
                            continue
                        self.put(v, h)
                        try:
                            kid = self.prove(search)
                        finally:
                            self.take(v)
                        if kid is None:
                            return None
                        if (v, h) not in kid[1]:
                            why = kid         # This branch never needed the split.
                            break
                        kids[h] = kid[0], kid[1]-{(v, h)}
                    why = why or self.join(v, opts, kids)
            while forced:
                v, opts, dead, h = forced.pop()
                self.take(v)
                if (v, h) in why[1]:
                    kids = {g: ([self.stop(r[0])], r[1]) for g, r in dead.items() if r}
                    kids[h] = why[0], why[1]-{(v, h)}
                    why = self.join(v, opts, kids)
            return why
        finally:
            while forced:
                self.take(forced.pop()[0])

    @staticmethod
    def join(v, opts, kids):
        items, facts = [f".branch {v}"], set()
        for h in opts:
            items += kids[h][0]
            facts |= kids[h][1]
        return items, facts


def script(case, *, budget=200_000, seconds=5):
    """Lean items refuting every plan, or None if a plan exists or the search gave up."""
    r = Refuter(case, budget, monotonic()+seconds)
    try:
        found = r.prove(False) or r.prove(True)
    except (_Stop, RecursionError):
        return None
    return found and found[0]
