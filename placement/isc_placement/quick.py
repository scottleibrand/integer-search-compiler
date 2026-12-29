"""Good plans for a balance fast: the best single move again and again, for several plans at once.

Every move is scored at every time step, and can be carried out at that point. The one-move-at-a-time plan
is always among those kept. Nothing here is trusted: the caller checks each plan.
"""
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic

from . import State
from .balance import fitting, roof

EXACT = 2**53       # Whole numbers below this are exact as floats.


class Quick:
    def __init__(self, m, tape=None):
        import numpy as np
        self.np, self.m = np, m
        self.ok = not (m.soft or m.pools or m.retire) and all(m.current[v] is not None for v in m.vms if v not in m.optional)
        # Load that no VM accounts for is a VM of its own in m, and part of the start in tape.
        self.vms = [v for v in m.vms if m.current[v] in m.start and (tape is None or all((v, r) in tape.use for r in tape.names))]
        self.hosts = list(m.hosts)
        if not self.ok or not self.vms or not self.hosts:
            self.ok = False
            return
        self.at = {h: i for i, h in enumerate(self.hosts)}
        steps = {name: r for r, name in tape.names.items()} if tape else {}
        self.rows, self.unit = [], {}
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
                tops = [m.capacity[h][name] for h in self.hosts], [m.ends.get(h, {}).get(name) for h in self.hosts], [
                    m.brim.get(h, {}).get(name) for h in self.hosts]
                loads = [m.start[h][name] for h in self.hosts]
                unit = lcm(*(x.denominator for xs in (tables, gone, loads, *tops) for x in xs if x is not None))
                use, free, load = (np.array([[float(x*unit)] for x in xs]) for xs in (tables, gone, loads))
                cap, end, brim = (np.array([float(EXACT if x is None else x*unit) for x in xs]) for xs in tops)
            if max(load.max(), use.max())*len(self.vms) >= EXACT:
                self.ok = False
                return
            over = load.max(1) > cap
            self.rows.append((name, use, free, load, np.minimum(np.minimum(cap, end), brim), cap, use.max(1) > 0, over))
            self.unit[name] = unit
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
                come[:, x] = (load[x]+use).max(1)
                here = self.home == x
                leave[here] = (load[x]-free[here]).max(1)
                new["fits"][:, x] &= ~any_ | (come[:, x] <= top[x]) & ~over[x]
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
            node["load"].append(dict(enumerate(load)))
            node["high"].append(load.max(1))
            node["leave"].append(np.concatenate([(load[self.home[i]]-free[i]).max(keepdims=True) for i in range(len(self.vms))]))
            node["come"].append(come)
        return node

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


def quick(m, until, tape=None, most=60, patience=8, width=60):
    """Plans with ever more moves, as (score with prices, plan), best first. First one move at a time, then with more plans kept.

    It stops when `patience` more moves in a row buy nothing that pays for them.
    """
    if not m.balance or tape is not None and not tape.supported:
        return []
    left = until-monotonic()
    import numpy  # noqa: F401
    # The first import can take longer than all the rest, so it does not count.
    until = monotonic()+left
    q = Quick(m, tape)
    if not q.ok:
        return []
    out = []
    for size in 1, width:
        best, idle = float("inf"), 0
        for value, plan in q.run(most, until, size):
            out.append((value, plan))
            best, idle = (value, 0) if value < best-1e-12 else (best, idle+1)
            if idle >= patience:
                break
    return sorted(out, key=lambda x: (x[0], len(x[1]["steps"])))
