"""Good plans for a balance fast: the best single move again and again, for several plans at once.

Every move is scored at every time step, and can be carried out at that point. The one-move-at-a-time plan
is always among those kept. Nothing here is trusted: the caller checks each plan.
"""
from collections import Counter
from fractions import Fraction
from math import lcm
from random import Random
from time import monotonic

from . import State
from .balance import fitting, roof

EXACT = 2**53       # Whole numbers below this are exact as floats.


class Quick:
    def __init__(self, m, tape=None):
        import numpy as np
        self.np, self.m, self.tape = np, m, tape
        self.ok = not (m.soft or m.pools or m.retire) and all(m.current[v] is not None for v in m.vms if v not in m.optional)
        # Load that no VM accounts for is a VM of its own in m, and part of the start in tape.
        self.vms = [v for v in m.vms if m.current[v] in m.start and (tape is None or all((v, r) in tape.use for r in tape.names))]
        self.hosts = list(m.hosts)
        if not self.ok or not self.vms or not self.hosts:
            self.ok = False
            return
        self.at = {h: i for i, h in enumerate(self.hosts)}
        steps = {name: r for r, name in tape.names.items()} if tape else {}
        self.rows, self.unit, self.brims, self.ends, self.full = [], {}, [], [], []
        for name in m.resources:
            if name in steps:
                r = steps[name]
                unit, limits = tape.unit[r], (tape.cap, tape.end, tape.brim)
                use = np.array([tape.use[v, r] for v in self.vms], dtype=float)
                free = np.array([tape.freed(v, r) for v in self.vms], dtype=float) if m.keep[name] else use
                load = np.array([tape.start[h, r] for h in self.hosts], dtype=float)
                cap, end, brim = (np.array([t.get((h, r), EXACT) for h in self.hosts], dtype=float) for t in limits)
            else:
                tables = [m.demand[v][name] for v in self.vms]
                gone = [x*(1-m.keep[name]) for x in tables]
                tops = [m.capacity[h][name] for h in self.hosts], [m.asked_ends.get(h, {}).get(name) for h in self.hosts], [
                    m.brim.get(h, {}).get(name) for h in self.hosts]
                loads = [m.start[h][name] for h in self.hosts]
                unit = lcm(*(x.denominator for xs in (tables, gone, loads, *tops) for x in xs if x is not None))
                use, free, load = (np.array([[float(x*unit)] for x in xs]) for xs in (tables, gone, loads))
                cap, end, brim = (np.array([float(EXACT if x is None else x*unit) for x in xs]) for xs in tops)
            if max(load.max(), use.max())*len(self.vms) >= EXACT:
                self.ok = False
                return
            over = load.max(1) > cap
            self.full.append(over)
            # A host that may stay over its end limit takes nothing in, so that it gets no worse.
            over = over | (load.max(1) > end) & np.array([m.excused(h) for h in self.hosts])
            for x in tape.rules if tape else ():
                if name in steps and x.resource == steps[name] and x.broken(x.start) and m.excused(x.host):
                    over[self.at[x.host]] = True
            self.ends.append(end)
            self.brims.append(np.minimum(cap, brim))        # On the way. An end limit counts only once the plan is done.
            self.rows.append((name, use, free, load, np.minimum(np.minimum(cap, end), brim), cap, use.max(1) > 0, over))
            self.unit[name] = unit
        # (row, host, time steps, limit, how many may be over, whether VMs may come as long as it holds).
        self.rules = [(next(k for k, row in enumerate(self.rows) if steps.get(row[0]) == x.resource), self.at[x.host], np.array(x.steps), float(x.limit), (x.most, float(x.part)),
                       not (m.excused(x.host) and x.broken(x.start))) for x in tape.rules] if tape else []
        self.allowed = np.zeros((len(self.vms), len(self.hosts)), dtype=bool)
        for i, v in enumerate(self.vms):
            for h in m.reach[v]:
                self.allowed[i, self.at[h]] = True
        self.home = np.array([self.at[m.current[v]] for v in self.vms])
        self.allowed[np.arange(len(self.vms)), self.home] = False
        self.price = np.array([float(m.min_gain*m.cost[v]) for v in self.vms])
        self.aims = []
        for aim in m.balance.values():
            of = [(i, row) for i, row in enumerate(self.rows) if row[0] in aim.of]
            if aim.guest:
                need = [(i, np.array([float(roof(m, h, row[0])*self.unit[row[0]]) for h in self.hosts]), float(aim.guest[row[0]]*self.unit[row[0]]))
                        for i, row in of]
                most = np.array([float(fitting(m, aim, h, dict.fromkeys(aim.guest, 0))) for h in self.hosts])
                self.aims.append((aim, need, most))
            else:
                self.aims.append((aim, [(i, row[5]) for i, row in of], None))

    def tops(self, aim, need, most, high, pick):
        """The share of hosts for an aim, given the highest load per resource. pick chooses the hosts from an array over all."""
        np, out = self.np, 0.
        if aim.guest:
            fit = np.inf
            for i, top, x in need:
                fit = np.minimum(fit, np.floor((pick(top)-high[i])/x+1e-9))
            return pick(most)-np.maximum(0, fit)
        for i, cap in need:
            c = pick(cap)
            out = np.maximum(out, np.where(c > 0, high[i]/np.where(c > 0, c, 1), 0.))
        return out

    def scores(self, node):
        """(Score after each move of a VM to a host, the same with a small part that favors even hosts)."""
        np, src = self.np, self.home
        total, extra = self.price[:, None]+node["paid"], 0.
        H = len(self.hosts)
        for aim, need, most in self.aims:
            now = self.tops(aim, need, most, [x for x in node["high"]], lambda x: x)
            left = self.tops(aim, need, most, node["leave"], lambda x: x[src])
            come = self.tops(aim, need, most, node["come"], lambda x: x[None, :])
            w = float(aim.weight)
            if aim.guest:
                lost = now.sum()-now[src][:, None]-now[None, :]+left[:, None]+come
                total = total+w*lost
                if aim.keep:
                    total = total+float(aim.keep_weight)*np.maximum(0, aim.keep-(most.sum()-lost))
                continue
            # The highest of the hosts that a move does not touch.
            order = np.argsort(-now)[:3]
            rest = np.zeros((H, H))
            for h in order[::-1]:
                keep = np.ones((H, H), dtype=bool)
                keep[h, :] = keep[:, h] = False
                rest[keep] = now[h]
            total = total+w*np.maximum(np.maximum(rest[src], left[:, None]), come)
            if aim.target is not None:
                t = float(aim.target)
                hot = np.maximum(0, now-t)
                total = total+w*(hot.sum()-hot[src][:, None]-hot[None, :]+np.maximum(0, left-t)[:, None]+np.maximum(0, come-t))
            extra = extra+w*(-(now[src]**4)[:, None]-(now**4)[None, :]+(left**4)[:, None]+come**4+(now**4).sum())
        return total, total+1e-4*extra

    def percentile(self, xs, rule):
        """The percentile of each row of loads, where rule is how many are left out and how far it is to the next above."""
        (most, part), n = rule, xs.shape[1]
        if not part:
            return self.np.partition(xs, n-1-most, axis=1)[:, n-1-most]
        xs = self.np.partition(xs, (n-1-most, n-most), axis=1)
        return xs[:, n-1-most]*(1-part)+xs[:, n-most]*part

    def held(self, k, g, loads):
        """Which of these loads of a host keep its rules."""
        out = self.np.ones(len(loads), dtype=bool)
        for j, h, steps, limit, most, strict in self.rules:
            if (j, h) == (k, g) and strict:
                out &= self.percentile(loads[:, steps], most) <= limit*(1+1e-12)
        return out

    def grow(self, node, i, g):
        """The node after VM number i moves to host number g."""
        np, h = self.np, self.home[i]
        new = dict(moved=node["moved"] | {i: g}, load=[], high=[], leave=[], come=[], fits=node["fits"].copy(), paid=node["paid"]+self.price[i])
        new["fits"][i] = False
        new["fits"][:, g] = self.allowed[:, g]
        new["fits"][:, h] = self.allowed[:, h]
        for k, (_, use, free, _, top, _, any_, over) in enumerate(self.rows):
            load = dict(node["load"][k])
            load[h], load[g] = load[h]-free[i], load[g]+use[i]
            high, leave, come = node["high"][k].copy(), node["leave"][k].copy(), node["come"][k].copy()
            for x in (h, g):
                high[x] = load[x].max()
                after = load[x]+use
                come[:, x] = after.max(1)
                here = self.home == x
                leave[here] = (load[x]-free[here]).max(1)
                new["fits"][:, x] &= ~any_ | (come[:, x] <= top[x]) & ~over[x] & self.held(k, x, after)
            new["load"].append(load)
            new["high"].append(high)
            new["leave"].append(leave)
            new["come"].append(come)
        for i in new["moved"]:
            new["fits"][i] = False
        return new

    def root(self):
        np = self.np
        node = dict(moved={}, load=[], high=[], leave=[], come=[], fits=self.allowed.copy(), paid=0.)
        for _, use, free, load, top, _, any_, over in self.rows:
            come = np.stack([(load[h]+use).max(1) for h in range(len(self.hosts))], axis=1)
            node["fits"] &= ~any_[:, None] | (come <= top) & ~over
            for g in {g for j, g, *_ in self.rules if j == len(node["load"])}:
                node["fits"][:, g] &= ~any_ | self.held(len(node["load"]), g, load[g]+use)
            node["load"].append(dict(enumerate(load)))
            node["high"].append(load.max(1))
            node["leave"].append(np.concatenate([(load[self.home[i]]-free[i]).max(keepdims=True) for i in range(len(self.vms))]))
            node["come"].append(come)
        return node

    def first(self):
        """[(VM, host)] for every move that breaks no limit at once, end limits aside. Without one, no VM can ever move, except in a swap in one step.

        The numbers are exact, as they are whole and below 2**53.
        """
        np, fits = self.np, self.allowed.copy()
        for (_, use, _, load, _, _, any_, _), brim, over in zip(self.rows, self.brims, self.full):
            for h in range(len(self.hosts)):
                fits[:, h] &= ~any_ | ((load[h]+use).max(1) <= brim[h]) & ~over[h]
        state = State(self.m)
        return [(self.vms[i], self.hosts[h]) for i, h in np.argwhere(fits) if state.problem(self.vms[i], self.hosts[h]) is None]

    def excess(self, highs, loads, own):
        """How far each row is over the end limits of its host, relative to them. highs and loads are per resource, own is the host of each row."""
        np, out = self.np, 0.
        for high, end in zip(highs, self.ends):
            out = out+np.maximum(0, high-end[own])/np.maximum(end[own], 1)
        for k, g, steps, limit, most, _ in self.rules:
            at = np.flatnonzero(own == g)
            if len(at):
                late = self.percentile(loads(k, g, at)[:, steps], most)-limit*(1+1e-12)
                out[at] += np.maximum(0, late)/max(limit, 1)
        return out

    def relieve(self, last=()):
        """A plan of single moves after which every host is within its end limits, or None. It is quick, and may use more of the hosts in `last` than needed.

        Of targets it meets as many as it can, those first that need the fewest moves.
        """
        np, m = self.np, self.m
        late = np.array([h in last for h in self.hosts])
        size = sum(use.max(1)/np.maximum(top.max(), 1) for _, use, _, _, top, *_ in self.rows)
        every = np.arange(len(self.hosts))

        def over(node):
            return self.excess(node["high"], lambda k, g, at: node["load"][k][g][None, :], every)

        def meet(node, steps, some):
            """Go on until these hosts are within their limits. (node, steps), or None."""
            state, steps = State(m), list(steps)
            for x in steps:
                state.put(x["vm"], x["to"])
            while True:
                now = np.where(some, over(node), 0)
                if not now.any():
                    return node, steps
                left = self.excess(node["leave"], lambda k, g, at: node["load"][k][g][None, :]-self.rows[k][2][at], self.home)
                gain = np.where(node["fits"].any(1), now[self.home]-left, 0)
                if gain.max() <= 1e-12:
                    return None
                enough = np.flatnonzero((gain > 1e-12) & (left == 0))      # The smallest that is enough, or else the one that helps most.
                i = int(enough[size[enough].argmin()] if len(enough) else gain.argmax())
                share = np.max([come[i]/np.maximum(top, 1) for come, (_, _, _, _, top, *_) in zip(node["come"], self.rows)], axis=0)
                to = [h for h in np.lexsort((-share, late)).tolist() if node["fits"][i, h] and state.problem(self.vms[i], self.hosts[h]) is None]
                if not to:
                    node["fits"][i] = False
                    continue
                state.put(self.vms[i], self.hosts[to[0]])
                steps.append(dict(vm=self.vms[i], to=self.hosts[to[0]]))
                node = self.grow(node, i, to[0])
        must = np.array([not m.excused(h) for h in self.hosts])
        found = meet(self.root(), [], must)
        if not found:
            return None

        def allowed(steps):
            count = Counter(m.service[x["vm"]] for x in steps)
            return (m.max_moves is None or len(steps) <= m.max_moves) and all(count[s] <= n for s, n in m.move_caps.items())
        costs, targets = [], [self.at[h] for h in m.targets if over(found[0])[self.at[h]] > 0]
        for h in targets:
            alone = meet(found[0] | dict(fits=found[0]["fits"].copy()), found[1], every == h)
            if alone:
                costs.append((len(alone[1]), h))
        for _, h in sorted(costs):
            more = meet(found[0] | dict(fits=found[0]["fits"].copy()), found[1], every == h)
            if more and allowed(more[1]):
                found = more
        steps = found[1]
        return dict(assign=dict(m.current) | {x["vm"]: x["to"] for x in steps}, retired=[], steps=steps)

    def relieved(self, until, most=60, known=()):
        """Yield plans from relieve(), and then from chase() if a target is left. Most of them get better."""
        first, self.met = self.relieve(), None      # How many targets the last plan meets, if known.
        if first and first["steps"]:
            yield first
        if self.m.targets:
            fits = first and (self.m.max_moves is None or len(first["steps"]) <= self.m.max_moves)
            yield from self.chase(until, first["steps"] if fits else (), most, known=known)

    def chase(self, until, start=(), most=60, width=12, tries=100, known=()):
        """Yield plans that meet more and more targets, each with its steps, where relieve() finds no single move that helps.

        If a host is full, a VM can only go there after another has left, which may need a third to leave first. Such a chain
        ends at a host with room, and its last move goes first. So this looks for the cheapest chains from a target to any room,
        makes the first move of each, and looks again, for several plans at once. Every move is tested at every time step.
        known has the steps of plans that others found, to go on from as well.
        """
        np, m, H = self.np, self.m, len(self.hosts)
        V, every = len(self.vms), np.arange(H)
        cost = np.array([float(m.cost[v]) for v in self.vms])+1e-3      # Among plans that cost the same, the one with fewer moves.
        # The busiest time steps of every host are enough to look ahead.
        look = [np.unique(np.argsort(-row[3], axis=1, kind="stable")[:, :4]) for row in self.rows]
        short = sorted(range(len(self.rows)), key=lambda k: self.rows[k][1].shape[1])
        views = [[(at, row[1][:, at], row[2][:, at]) for at in [*np.argsort(-row[3], axis=1, kind="stable")[:, :4], some]] for row, some in zip(self.rows, look)]
        lets = [np.array([m.excused(h) for h in self.hosts])[:, None], []]
        for row, end in zip(self.rows, self.ends):      # A host that may stay over its end limit gets no worse at any time step.
            lets[1].append(np.where(lets[0], np.maximum(end[:, None], row[3]), end[:, None]))
        rules = [(k, g, steps, x.limit, x.raised if m.excused(x.host) else x.limit, (x.most, float(x.part))) for (k, g, steps, *_), x in zip(self.rules, self.tape.rules if self.tape else ())]

        def fitting(node, g, met):
            """Which VMs may go to g now."""
            some = self.allowed[:, g].copy()
            some[list(node["moved"])] = False
            some = np.flatnonzero(some)
            for k in short:         # Each resource leaves fewer to look at.
                _, use, _, _, _, _, any_, _ = self.rows[k]
                if not len(some):
                    break
                load, top = node["load"][k][g], self.brims[k][g]
                roof = np.minimum(top, self.ends[k][g] if g in met else lets[1][k][g])
                if use.shape[1] > 1:        # The busiest time steps rule out most of them.
                    some = some[~any_[some] | (load[look[k]]+use[np.ix_(some, look[k])] <= (roof if np.ndim(roof) == 0 or len(roof) == 1 else roof[look[k]])).all(1)]
                after = load+use[some]
                good = (after <= roof).all(1) & ~self.full[k][g]
                for j, h, steps, limit, raised, over in rules:
                    if (j, h) == (k, g):
                        good &= self.percentile(after[:, steps], over) <= float(limit if g in met else raised)*(1+1e-12)
                some = some[~any_[some] | good]
            fits = np.zeros(V, dtype=bool)
            fits[some] = True
            return fits

        def replace(node, g, gone, a, b):
            """Of these pairs, those in which VM b has room on g once the VMs in row a of gone have left."""
            for k in short:
                any_, end = self.rows[k][6], lets[1][k][g]
                for at, use, free in views[k][g], views[k][-1]:     # Those that are busiest on this host rule out most.
                    if not len(a):
                        return a, b
                    roof = np.minimum(self.brims[k][g], end[at] if len(end) > 1 else end)
                    left = node["load"][k][g][at]-free[gone].sum(1)
                    good = ~any_[b] | (left[a]+use[b] <= roof).all(1) & ~self.full[k][g]
                    a, b = a[good], b[good]
                    if len(at) == 1:
                        break
            return a, b

        def links(node, g, link):
            """For each VM of g: which others could take its place, and what else has to be paid for that. It is 0, or the cost of one more that has to leave."""
            us = np.array([i for i in np.flatnonzero(self.home == g) if i not in node["moved"]], dtype=int)
            link[us] = np.inf
            can = np.flatnonzero(self.allowed[:, g])
            if not len(us) or not len(can):
                return
            a, b = replace(node, g, us[:, None], np.repeat(np.arange(len(us)), len(can)), np.tile(can, len(us)))
            link[us[a], b] = 0
            if node["pairs"] and len(us) > 1:
                i, j = np.triu_indices(len(us), 1)
                gone = np.stack([us[i], us[j]], axis=1)
                need = (link[gone[:, 0]][:, can] > 0) & (link[gone[:, 1]][:, can] > 0)
                a, b = np.nonzero(need)
                a, b = replace(node, g, gone, a, can[b])
                for one, other in (0, 1), (1, 0):
                    np.minimum.at(link, (gone[a, one], b), cost[gone[a, other]])

        def excess(node, loads, own):
            return self.excess([x.max(1) for x in loads], lambda k, g, at: loads[k][at], own)

        def move(node, i, g, met):
            h = self.home[i]
            new = dict(moved=node["moved"] | {i: g}, load=[dict(x) for x in node["load"]], fits=node["fits"].copy(), link=node["link"].copy(), paid=node["paid"]+cost[i], pairs=node["pairs"])
            for k, (_, use, free, *_) in enumerate(self.rows):
                new["load"][k][h], new["load"][k][g] = new["load"][k][h]-free[i], new["load"][k][g]+use[i]
            new["fits"][i] = False
            for x in (h, g):
                new["fits"][:, x] = fitting(new, x, met)
                links(new, x, new["link"])
            gone = list(new["moved"])
            new["link"][gone] = new["link"][:, gone] = np.inf
            return new

        def state(node):
            out = State(m)
            for i, g in node["moved"].items():
                out.put(self.vms[i], self.hosts[g])
            return out

        def solve(root, h, met, until, width=width):
            """The node of a cheap plan after which h is within its limits, or None."""
            beam, seen, found = [root], set(), None
            limit = most if m.max_moves is None else min(most, m.max_moves)
            while True:
                nexts = []
                for node in beam:
                    if monotonic() >= until:
                        return found
                    own = np.array([i for i in np.flatnonzero(self.home == h) if i not in node["moved"]], dtype=int)
                    if not len(own):
                        continue
                    now = excess(node, [x[h][None, :] for x in node["load"]], np.array([h]))[0]
                    left = excess(node, [x[h]-row[2][own] for x, row in zip(node["load"], self.rows)], np.full(len(own), h))
                    gain = now-left
                    if gain.max() <= 1e-12:
                        continue
                    # What it takes from here if this VM goes next: its move, and as many more as are needed at this rate.
                    value = np.full(V, np.inf)
                    good = gain > 1e-12
                    value[own[good]] = cost[own[good]]+left[good]/gain.max()*cost[own[good]].min()
                    for _ in range(6):
                        then = (node["link"]+value[None, :]).min(1)+cost
                        if not (then < value-1e-9).any():
                            break
                        value = np.minimum(value, then)
                    guide = np.where(node["fits"], value[:, None], np.inf)
                    # Of the hosts that a VM can go to, the fullest, which leaves the larger gaps for others.
                    room = sum((np.maximum(0, self.brims[k]-np.array([node["load"][k][g].max() for g in every]))/np.maximum(self.brims[k], 1)) for k in range(len(self.rows)))
                    guide = (guide+1e-3*room[None, :]+(noise*dice.random(V)[:, None] if noise else 0)).ravel()
                    size = min(len(guide), 8*width)
                    some = np.argpartition(guide, size-1)[:size]
                    now_at, count, taken = state(node), Counter(m.service[self.vms[i]] for i in node["moved"]), 0
                    for j in some[np.argsort(guide[some], kind="stable")]:
                        if guide[j] == np.inf or taken == width:
                            break
                        i, g = divmod(int(j), H)
                        v = self.vms[i]
                        if count[m.service[v]] >= m.move_caps.get(m.service[v], EXACT) or now_at.problem(v, self.hosts[g]):
                            continue
                        key = frozenset([*node["moved"].items(), (i, g)])
                        if key in seen:
                            continue
                        seen.add(key)
                        taken += 1
                        nexts.append((node["paid"]+guide[j], len(nexts), node, i, g))
                beam = []
                for total, _, node, i, g in sorted(nexts, key=lambda x: x[:2])[:width]:
                    if monotonic() >= until:
                        return found
                    if found and node["paid"]+cost[i] >= found["paid"]-1e-9 or len(node["moved"]) >= limit:
                        continue
                    new = move(node, i, g, met)
                    if excess(new, [x[h][None, :] for x in new["load"]], np.array([h]))[0] == 0:
                        found = new
                    else:
                        beam.append(new)
                if not beam:
                    break
            return found

        def plan(node):
            steps = [dict(vm=self.vms[i], to=self.hosts[g]) for i, g in node["moved"].items()]
            return dict(assign=dict(m.current) | {x["vm"]: x["to"] for x in steps}, retired=[], steps=steps)

        def met_by(node):
            return {h for h in targets if excess(node, [x[h][None, :] for x in node["load"]], np.array([h]))[0] == 0}

        def settled(node):
            """Those that are met have to stay so."""
            met = met_by(node)
            for x in met:
                node["fits"][:, x] = fitting(node, x, met)
            return node, met
        targets, index = [self.at[h] for h in m.targets], {v: i for i, v in enumerate(self.vms)}
        root = dict(moved={}, load=[dict(enumerate(row[3])) for row in self.rows], fits=np.zeros((V, H), dtype=bool), link=np.full((V, V), np.inf, dtype=np.float32), paid=0., pairs=True)
        for g in every:
            if monotonic() >= until:
                return
            root["fits"][:, g] = fitting(root, g, ())
            links(root, g, root["link"])
        root, met = settled(root)
        begins = [root]
        if start:
            node = root
            for x in start:
                node = move(node, index[x["vm"]], self.at[x["to"]], met)
            begins.insert(0, settled(node)[0])
        given = []
        for steps in known:
            node = root
            for x in steps:
                node = move(node, index[x["vm"]], self.at[x["to"]], met)
            given.append(settled(node)[0])
        rng, best, first, noise, order = Random(0), None, {}, 0, []
        dice = np.random.default_rng(0)
        n = since = -1
        while since < tries:        # Since the last better plan.
            n, since = n+1, since+1
            noise = 0 if n < len(begins) else .5
            size = width if n < len(begins) or len(targets) > 2 else width*(1, 3, 1, 6)[n % 4]
            i = n-len(begins)       # Each given plan once, and then now and then.
            node, met = settled(begins[n] if i < 0 else given[i] if i < len(given) else rng.choice(given) if given and rng.random() < .5 else root)
            todo = [h for h in targets if h not in met]
            if n < len(begins):         # The cheapest first, by what each takes on its own.
                first = {}
                for i, h in enumerate(todo):
                    first[h] = solve(node, h, met, monotonic()+(until-monotonic())/min(8, 4*(len(todo)-i)))
                todo.sort(key=lambda h: (first[h]["paid"] if first[h] else np.inf, h))
            elif n % 3:                 # The best order so far, but for one target, which is often one that was missed.
                noise, some = .2, [h for h in order if h in todo]
                late = [h for h in some if h not in best[1]]
                if some:
                    h = rng.choice(late if late and rng.random() < .7 else some)
                    some.remove(h)
                    some.insert(rng.randint(0, len(some)), h)
                todo = some+[h for h in todo if h not in some]
            else:
                rng.shuffle(todo)
            for i, h in enumerate(todo):
                if monotonic() >= until:
                    return
                if h in met:
                    continue
                new = first.get(h) if n < len(begins) and node is begins[n] else None
                new = new or solve(node, h, met, monotonic()+(until-monotonic())/min(4, 2*(len(todo)-i)), size)
                if new:
                    node, met = settled(new)
                    self.met = len(met)
                    yield plan(node)
            if best is None or (-len(met), node["paid"]) < best[0]:
                best, since, order = ((-len(met), node["paid"]), met), 0, todo
            if len(best[1]) == len(targets) and n+1 >= len(begins) and best[0][1] <= 1.5*len(targets):
                return      # Other orders of the targets would not save much.

    def exchanges(self, node, h, g, steps):
        """Score of trading a VM of host h, which goes first, for one of g. (VMs of h, VMs of g, scores with prices, the same with a part that favors even hosts).

        It looks at some time steps only, so a score can be too good, and a limit can be broken elsewhere.
        """
        np = self.np
        I, J = (np.array([i for i in np.flatnonzero(self.home == x) if i not in node["moved"]], dtype=int) for x in (h, g))
        I, J = I[self.allowed[I, g]], J[self.allowed[J, h]]
        fits, high = np.ones((len(I), len(J)), dtype=bool), []
        if not fits.size:
            return I, J, fits.astype(float), fits.astype(float)
        for k, (_, use, free, _, top, _, any_, over) in enumerate(self.rows):
            at = steps[k]
            ui, fi, uj, fj = use[I][:, at], free[I][:, at], use[J][:, at], free[J][:, at]
            a = (node["load"][k][h][at]-fi[:, None]+uj[None, :]).max(2)
            b = (node["load"][k][g][at]+ui[:, None]-fj[None, :]).max(2)
            fits &= (~any_[J] | (a <= top[h]) & ~over[h])[:] & (~any_[I][:, None] | (b <= top[g]) & (node["come"][k][I, g] <= self.brims[k][g])[:, None] & ~over[g])
            high.append((a, b))
        total, extra = node["paid"]+self.price[I][:, None]+self.price[J][None, :], 0.
        for aim, need, most in self.aims:
            now = self.tops(aim, need, most, node["high"], lambda x: x)
            a, b = (self.tops(aim, need, most, [x[n] for x in high], lambda x: x[y]) for n, y in enumerate((h, g)))
            w = float(aim.weight)
            if aim.guest:
                lost = now.sum()-now[h]-now[g]+a+b
                total = total+w*lost
                if aim.keep:
                    total = total+float(aim.keep_weight)*np.maximum(0, aim.keep-(most.sum()-lost))
                continue
            rest = np.delete(now, [h, g])
            total = total+w*np.maximum(np.maximum(a, b), rest.max(initial=0.))
            if aim.target is not None:
                t = float(aim.target)
                total = total+w*(np.maximum(0, rest-t).sum()+np.maximum(0, a-t)+np.maximum(0, b-t))
            extra = extra+w*((rest**4).sum()+a**4+b**4)
        return I, J, np.where(fits, total, np.inf), np.where(fits, total+1e-4*extra, np.inf)

    def busy(self, node):
        """For each resource, time steps that are likely to decide: the busiest of every host."""
        np, out = self.np, []
        for load in node["load"]:
            rows = np.stack([load[h] for h in range(len(self.hosts))])
            n = rows.shape[1]
            out.append(np.arange(n) if n <= 200 else np.unique(np.concatenate([np.argpartition(rows, n-8, axis=1)[:, n-8:].ravel(), np.arange(0, n, n//64)])))
        return out

    def descend(self, most, until, start=(), patience=4):
        """Like run() with one plan, but each step is the best of a single move and an exchange of two VMs. start is a plan's steps."""
        np, m = self.np, self.m
        most = min(most, len(self.vms), m.max_moves if m.max_moves is not None else most)
        node, state, order = self.root(), State(m), []

        def go(i, g):
            state.put(self.vms[i], self.hosts[g])
            order.append((i, g))
            return self.grow(node, i, g)
        at = {v: i for i, v in enumerate(self.vms)}
        for step in start:
            if monotonic() >= until:
                return
            node = go(at[step["vm"]], self.at[step["to"]])
        count = Counter(m.service[self.vms[i]] for i in node["moved"])
        steps, table, stale, idle, best = self.busy(node), {}, set(range(len(self.hosts))), 0, float("inf")
        while len(order) < most and idle < patience:
            options = []
            for h in range(len(self.hosts)):
                for g in range(len(self.hosts)):
                    if h != g and (h in stale or g in stale):
                        if monotonic() >= until:
                            return
                        I, J, _, guide = self.exchanges(node, h, g, steps)
                        # The rest of the fleet changes too, so keep only what this pair is good for, and score it again below.
                        some = np.argsort(guide, axis=None, kind="stable")[:12]
                        table[h, g] = [(I[a], J[b]) for a, b in zip(*np.unravel_index(some, guide.shape)) if guide[a, b] < np.inf] if guide.size else []
            for (h, g), pairs in table.items():
                if pairs and len(order)+2 <= most:
                    options += [(self.worth(node, [(i, g), (j, h)]), (i, g), (j, h)) for i, j in pairs[:3]]
            _, guide = self.scores(node)
            guide = np.where(node["fits"], guide, np.inf)
            for x in np.argsort(guide, axis=None, kind="stable")[:20]:
                i, g = np.unravel_index(x, guide.shape)
                if guide[i, g] < np.inf:
                    options.append((self.worth(node, [(i, g)]), (int(i), int(g))))
            for (guide_, value), *legs in sorted(options, key=lambda x: (x[0][0], len(x), x[1:])):
                if guide_ == float("inf"):
                    return
                done, more = [], Counter(m.service[self.vms[i]] for i, _ in legs)
                if any(count[s]+n > m.move_caps.get(s, EXACT) for s, n in more.items()):
                    continue
                for i, g in legs:
                    if state.problem(self.vms[i], self.hosts[g]):
                        break
                    done.append((i, state.at[self.vms[i]]))
                    state.put(self.vms[i], self.hosts[g])
                for i, h in reversed(done):
                    state.undo(self.vms[i], h)
                if len(done) == len(legs):
                    break
            else:
                return
            stale = {x for i, g in legs for x in (int(self.home[i]), int(g))}
            for i, g in legs:
                node = go(int(i), int(g))
            count += more
            yield value, dict(assign={v: h for v, h in m.current.items() if h is not None} | {self.vms[i]: self.hosts[g] for i, g in order},
                              retired=[], steps=[dict(vm=self.vms[i], to=self.hosts[g]) for i, g in order])
            best, idle = (value, 0) if value < best-1e-12 else (best, idle+1)

    def worth(self, node, legs):
        """(Score with prices and a part that favors even hosts, score with prices) after these moves, at every time step. Infinite if a limit breaks."""
        np, high = self.np, []
        homes = [int(self.home[i]) for i, _ in legs]
        for k, (_, use, free, _, top, _, any_, over) in enumerate(self.rows):
            now, load = node["high"][k].copy(), {}
            for (i, g), h in zip(legs, homes):
                for x in (g, h):
                    if x not in load:
                        load[x] = node["load"][k][x].copy()
                load[h] -= free[i]
                load[g] += use[i]
                if any_[i] and (over[g] or load[g].max() > self.brims[k][g]):
                    return float("inf"), float("inf")
            for x, row in load.items():
                now[x] = row.max()
                if (now[x] > top[x] or not self.held(k, x, row[None, :])[0]) and any(any_[i] for i, g in legs if g == x):
                    return float("inf"), float("inf")
            high.append(now)
        total, extra = node["paid"]+float(sum(self.price[i] for i, _ in legs)), 0.
        for aim, need, most in self.aims:
            x, w = self.tops(aim, need, most, high, lambda y: y), float(aim.weight)
            if aim.guest:
                total += w*float(x.sum())+(float(aim.keep_weight)*max(0, aim.keep-float(most.sum()-x.sum())) if aim.keep else 0)
                continue
            total += w*float(x.max()+(np.maximum(0, x-float(aim.target)).sum() if aim.target is not None else 0))
            extra += w*float((x**4).sum())
        return total+1e-4*extra, total

    def run(self, most, until, width=8):
        """Yield the best plan found with 1, 2, ... moves, up to `most`, as (score with prices, plan with steps)."""
        np, m = self.np, self.m
        most = min(most, len(self.vms), m.max_moves if m.max_moves is not None else most)
        beam = [self.root()] if most > 0 else []
        for _ in range(most):
            found, first = {}, None
            for n, node in enumerate(beam):
                if monotonic() >= until:
                    return
                real, guide = self.scores(node)
                guide = np.where(node["fits"], guide, np.inf).ravel()
                state = State(m)
                for i, g in node["moved"].items():
                    state.put(self.vms[i], self.hosts[g])
                count = Counter(m.service[self.vms[i]] for i in node["moved"])
                taken, size = 0, min(len(guide), 20*width)
                some = np.argpartition(guide, size-1)[:size]
                for j in some[np.argsort(guide[some], kind="stable")]:
                    if guide[j] == np.inf or taken == width:
                        break
                    i, g = divmod(int(j), len(self.hosts))
                    v = self.vms[i]
                    if count[m.service[v]] >= m.move_caps.get(m.service[v], EXACT) or state.problem(v, self.hosts[g]):
                        continue
                    taken += 1
                    key = frozenset([*node["moved"].items(), (i, g)])
                    if n == 0 and first is None:
                        first = key         # One best move at a time.
                    if key not in found or guide[j] < found[key][0]:
                        found[key] = guide[j], real.ravel()[j], node, i, g
            if not found:
                return
            keys = sorted(found, key=lambda k: found[k][0])[:width]
            if first in found:
                keys = [first]+[k for k in keys if k != first][:width-1]
            top = min(keys, key=lambda k: found[k][1])
            _, value, node, i, g = found[top]
            moved = node["moved"] | {i: g}
            yield value, dict(assign={v: h for v, h in m.current.items() if h is not None} | {self.vms[i]: self.hosts[g] for i, g in moved.items()},
                              retired=[], steps=[dict(vm=self.vms[i], to=self.hosts[g]) for i, g in moved.items()])
            beam = []
            for k in keys:
                if monotonic() >= until:
                    return
                beam.append(self.grow(*found[k][2:]))


def standstill(snapshot, m, tape=None):
    """(Quick, how many hosts can take any VM now, and a result if none can). That result is for plans in steps: then the first move is impossible, so no plan has any.

    A swap in one step could still work, but no search here uses one.
    """
    if not m.balance or m.failure or tape is not None and not tape.supported:
        return None, {}, None
    q = Quick(m, tape)
    if not q.ok or None in m.current.values():
        return q, {}, None
    moves = q.first()
    takers = dict(takers=dict(hosts=len({h for _, h in moves}), of=len(q.hosts), vms=len({v for v, _ in moves})))
    if moves:
        return q, takers, None
    from . import check, digest
    from .series import _receipt, bare
    plan = bare(snapshot, dict(assign=dict(m.current), retired=[], steps=[]))
    out = dict(snapshot_sha256=digest(snapshot), reason="no VM can move to any other host without breaking a limit there at once, so no plan of single moves exists") | takers
    try:
        receipt = _receipt(snapshot, plan, tape) if tape is not None else check(snapshot, plan)
    except ValueError as e:
        return q, takers, out | dict(status="infeasible", reason=out["reason"]+f". And the current placement breaks a rule: {e}")
    return q, takers, out | dict(status="feasible", proven_optimal=True, plan=plan, receipt=receipt)


def quick(m, until, tape=None, most=60, patience=8, width=60, q=None):
    """Plans with ever more moves, as (score with prices, plan), best first. First one move at a time, then with exchanges, then with more plans kept.

    It stops when `patience` more moves in a row buy nothing that pays for them.
    """
    if not m.balance or tape is not None and not tape.supported:
        return []
    left = until-monotonic()
    import numpy  # noqa: F401
    # The first import can take longer than all the rest, so it does not count.
    until = monotonic()+left
    q = q or Quick(m, tape)
    if not q.ok:
        return []
    out = []

    def add(plans):
        best, idle = float("inf"), 0
        for value, plan in plans:
            out.append((value, plan))
            best, idle = (value, 0) if value < best-1e-12 else (best, idle+1)
            if idle >= patience:
                break
    add(q.run(most, until, 1))
    add(q.descend(most, monotonic()+(until-monotonic())*.4))
    add(q.run(most, until, width))
    if out:
        add(q.descend(most, until, min(out, key=lambda x: (x[0], len(x[1]["steps"])))[1]["steps"]))
    return sorted(out, key=lambda x: (x[0], len(x[1]["steps"])))
