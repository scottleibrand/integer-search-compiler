"""A score that no plan gets below, from a relaxation in which VMs can be split.

Unlike least() in balance.py it counts what a VM adds where it goes, so it is much tighter for many moves. The solver only suggests prices for
the load of hosts at some time steps. Whatever they are, Prices.bound() is right, and it is worked out in whole numbers.
"""
import json
from fractions import Fraction
from math import ceil, floor, lcm
from time import monotonic

FINE = 2**40        # Prices are multiples of 1/FINE.


class Prices:
    """A price for each unit of load on some hosts at some time steps, and what follows from them.

    `share` has (aim, row of q, host, step) -> price, for the score: a host's share is at least any of its loads by its capacity.
    `limit` has (row of q, host, step) -> price, for the limits at the end: what a plan keeps free there is at least 0.
    `cut` has (aim, row of q, host, step) -> price, for the whole guests that a host has no room for: how many fit by one resource at one step.
    """

    def __init__(self, q, most):
        self.q, self.most = q, most
        self.share, self.limit, self.cut, self.extra, self.known = {}, {}, {}, {}, {}
        self.aims = list(q.m.balance.values())

    def guests(self, k, i, h):
        """What a guest needs of a resource, what the host may hold, what one unit of load is in both, and how many fit on the host if it is empty."""
        key = k, i, h
        if key not in self.known:
            from .balance import fitting, roof
            m, aim, host = self.q.m, self.aims[k], self.q.hosts[h]
            r = self.q.rows[i][0]
            size, top = aim.guest[r]*self.q.unit[r], roof(m, host, r)*self.q.unit[r]
            d = lcm(size.denominator, Fraction(top).denominator)
            self.known[key] = int(size*d), int(top*d), d, int(fitting(m, aim, host, dict.fromkeys(aim.guest, 0)))
        return self.known[key]

    def steps(self, k, i, h, ts, vs=None):
        """(size-left, guests that fit now, and by how much each VM lowers that when it comes and raises it when it goes, times size-left). See Cut in Relaxed.lean."""
        import numpy as np
        size, top, d, _ = self.guests(k, i, h)
        _, use, free, load, *_ = self.q.rows[i]
        start = load[h, ts].astype(np.int64)*d
        spare = np.maximum(top-start, 0)
        left = spare % size

        def step(t):
            return (size-left)*(t//size)+np.maximum(0, t % size-left)
        vs = slice(None) if vs is None else vs
        come, go = (x[vs][:, ts].astype(np.int64)*d for x in (use, free))
        return size-left, spare//size, step(come)*(start <= top), -step(-go)

    def trimmed(self):
        """Lower the prices as far as a bound needs: those of an aim are worth no more than its weight for the fullest host, plus as much for each host above the target."""
        m, q = self.q.m, self.q
        for k, aim in enumerate(m.balance.values()):
            mine = {key: p for key, p in self.share.items() if key[0] == k}
            by = {}
            for (_, i, h, t), p in mine.items():
                by[h] = by.get(h, 0)+p*int(q.rows[i][5][h])
            weight = aim.weight*FINE
            # Y_h <= weight*(n_h+m_h) with the n_h at most 1 in all, and each m_h at most 1, or 0 without a target.
            need = sum(max(Fraction(0), y/weight-(aim.target is not None)) for y in by.values())
            if need > 1:
                for key, p in mine.items():
                    self.share[key] = floor(p/need)
            if aim.guest:       # Each guest is worth its weight, and that of those that are short of `keep` on top.
                worth = {}
                for key, p in self.cut.items():
                    if key[0] == k:
                        worth[key[2]] = worth.get(key[2], 0)+p*self.one(key)[0]
                most = (aim.weight+aim.keep_weight*bool(aim.keep))*FINE
                for key in [key for key in self.cut if key[0] == k and worth[key[2]] > most]:
                    self.cut[key] = floor(self.cut[key]*most/worth[key[2]])
                self.extra[k] = max(0, ceil(max(min(x, most) for x in worth.values())-aim.weight*FINE)) if worth else 0
        return self

    def one(self, key):
        k, i, h, t = key
        size, fit, come, go = self.steps(k, i, h, [t])
        return int(size[0]), int(fit[0]), come[:, 0], go[:, 0]

    def bound(self):
        """The score that no plan with up to `most` moves gets below."""
        return self.bounds([self.most])[self.most]

    def bounds(self, counts):
        """The same for each of these numbers of moves. The prices hold for all of them."""
        q, base = self.q, Fraction(0)
        for k, aim in enumerate(q.m.balance.values()):
            total = Fraction(sum(p*int(q.rows[i][5][h]) for (j, i, h, _), p in self.share.items() if j == k), FINE)
            base -= max(Fraction(0), total-aim.weight)*(aim.target or 0)
        for key, p in [*self.share.items(), *self.limit.items()]:
            i, h, t = key[-3:]
            base += Fraction(p*(int(q.rows[i][3][h, t])-(int(self.top(i, h)) if len(key) == 3 else 0)), FINE)
        for key, p in self.cut.items():
            size, fit, _, _ = self.one(key)
            base += Fraction(p*size*(self.guests(*key[:3])[3]-fit), FINE)
        for k, x in self.extra.items():
            if x:
                base -= Fraction(x, FINE)*(sum(self.full(k))-self.aims[k].keep)
        gains = sorted(x for x in self.wins() if x < 0)
        return {n: base+sum(gains[:n]) for n in counts}

    def full(self, k):
        """How many guests fit on each host if it is empty."""
        from .balance import fitting
        aim = self.aims[k]
        return [int(fitting(self.q.m, aim, h, dict.fromkeys(aim.guest, 0))) for h in self.q.hosts]

    def wins(self):
        """What a move of each VM changes at best, for those that may move. Below 0 it is a gain."""
        import numpy as np
        q = self.q
        here, there = np.zeros(len(q.vms), dtype=object), np.zeros((len(q.vms), len(q.hosts)), dtype=object)
        for key, p in [*self.share.items(), *self.limit.items()]:
            i, h, t = key[-3:]
            _, use, free, *_ = q.rows[i]
            there[:, h] += p*use[:, t].astype(np.int64).astype(object)
            at = np.flatnonzero(q.home == h)
            here[at] += p*free[at, t].astype(np.int64).astype(object)
        for key, p in self.cut.items():
            _, _, come, go = self.one(key)
            there[:, key[2]] += p*come.astype(object)
            at = np.flatnonzero(q.home == key[2])
            here[at] += p*go[at].astype(object)
        return [Fraction(int(min(there[i][q.allowed[i]])-here[i]), FINE)+q.m.min_gain*q.m.cost[q.vms[i]] for i in np.flatnonzero(q.allowed.any(1))]

    def source(self):
        """A Lean file that proves this bound. It takes the loads and limits at the priced time steps as given. Other steps can only raise the score."""
        from .proof import library
        q = self.q
        m, H, aims = q.m, len(q.hosts), list(q.m.balance.values())
        vms = [i for i in range(len(q.vms)) if q.allowed[i].any()]
        used = {k for k, *_ in self.share}
        caps = [int(q.rows[i][5][h]) for _, i, h, _ in self.share]
        K = lcm(1, *caps, *(aims[k].target.denominator for k in used if aims[k].target is not None))
        roomy = sorted({k for k, *_ in self.cut})
        G = lcm(1, *(x.denominator for k in {*used, *roomy} for x in (aims[k].weight, aims[k].keep_weight)), *((K*m.min_gain*m.cost[q.vms[i]]).denominator for i in vms))
        unit, defs, packs = FINE*K*G, [], {}

        def packed(xs):
            """Many numbers in one, which Lean looks up quickly."""
            xs = [int(x) for x in xs]
            if tuple(xs) not in packs:
                w = max(1, *(x.bit_length() for x in xs)) if xs else 1
                packs[tuple(xs)] = f"get {w} u{len(packs)}"
                defs.append(f"def u{len(packs)-1} : Nat := {hex(sum(x << w*j for j, x in enumerate(xs)))}")
            return packs[tuple(xs)]
        lists, spent = [[] for _ in range(H)], {k: [0]*H for k in used}
        for key, p in sorted([*((key, p) for key, p in self.share.items()), *(((-1, *key), p) for key, p in self.limit.items())]):
            k, i, h, t = key
            _, use, free, load, _, cap, *_ = q.rows[i]
            c = int(cap[h])
            if k >= 0:
                spent[k][h] += p*c*G
            lists[h].append(f"⟨{'none' if k < 0 else f'some {k}'}, {1 if k < 0 else K//c}, {int(load[h, t])}, {packed(use[vms, t])}, {packed(free[vms, t])}, "
                            f"{int(self.top(i, h)) if k < 0 else 0}, {p*K*G if k < 0 else p*c*G}⟩")
        goals = []
        for k in sorted(used):
            aim, first = aims[k], list(spent[k])
            if aim.target is not None:      # As much as can be on the part without a target.
                weight = int(aim.weight*G)*FINE
                first = [max(0, y-weight) for y in first]
                left = weight-sum(first)
                for h in range(H):
                    more = min(left, spent[k][h]-first[h])
                    first[h], left = first[h]+more, left-more
            goals.append(f"({k}, ⟨{int(aim.weight*G)}, {'none' if aim.target is None else f'some {int(aim.target*K)}'}, {packed(first)}, {packed(y-x for x, y in zip(first, spent[k]))}⟩)")
        cuts, guests = [[] for _ in range(H)], []
        for key, p in sorted(self.cut.items()):
            k, i, h, t = key
            size, top, d, _ = self.guests(k, i, h)
            _, use, free, load, *_ = q.rows[i]
            cuts[h].append(f"⟨{k}, {size}, {int(load[h, t])*d}, {packed(x*d for x in use[vms, t].astype(int).tolist())}, {packed(x*d for x in free[vms, t].astype(int).tolist())}, {top}, {p*K*G}⟩")
        for k in roomy:
            aim = aims[k]
            guests.append(f"({k}, ⟨{int(aim.weight*K*G)}, {aim.keep}, {int(aim.keep_weight*K*G)}, {packed(self.full(k))}, {self.extra[k]*K*G}⟩)")
        wins = sorted(x*unit for x in self.wins())
        least = int(max(0, -wins[self.most])) if len(wins) > self.most else 0
        may = packed(sum(1 << h for h in range(H) if q.allowed[i, h]) for i in vms)
        homes, costs = packed(q.home[vms]), packed(m.min_gain*m.cost[q.vms[i]]*K*G for i in vms)
        value = self.bound()*unit
        most = min(self.most, len(vms))
        rows, cuts = (",\n  ".join("["+", ".join(xs)+"]" for xs in table) for table in (lists, cuts))
        return library("Relaxed")+f"""
namespace Site
open Relaxed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Hosts: {', '.join(map(json.dumps, q.hosts))}
-- VMs that may move: {', '.join(json.dumps(q.vms[i]) for i in vms)}
/-- The number at place v, where each takes w bits. -/
def get (w x v : Nat) : Nat := (x >>> (w * v)) % 2 ^ w
{chr(10).join(defs)}
def rows : List (List Row) := [{rows}]
def cuts : List (List Cut) := [{cuts}]
def problem : Problem where
  hosts := {H}
  vms := List.range {len(vms)}
  home := {homes}
  may v := (List.range {H}).filter ({may} v).testBit
  cost := {costs}
  most := {most}
  rows h := rows.getD h []
  goals := [{', '.join(goals)}]
  cuts h := cuts.getD h []
  guests := [{', '.join(guests)}]
  scale := {FINE}
  least := {least}

/-- A score of 1 is {K*G} here, so no plan with up to {most} moves scores below {float(self.bound()):.6f}. -/
theorem no_better (a : Nat → Nat) (plan : Plan problem a) : {int(value)} ≤ problem.scale * score problem a :=
  Int.le_trans (by decide +kernel : ({int(value)} : Int) ≤ bound problem) (Relaxed.no_better problem a (by decide +kernel) plan)

end Site
"""

    def top(self, i, h):
        return min(self.q.rows[i][5][h], self.q.ends[i][h])


def relaxed(m, until, tape=None, goal=None, sizes=None):
    """(The best bound found by then, its Prices), or None. It stops early once `goal`, the score of a plan, is reached.

    With sizes, it is {number of moves: bound} for each of them instead. The model stays, so each after the first is quick.
    """
    from .quick import EXACT, Quick
    if not m.balance or m.optional or m.retire or m.pools or m.soft or tape is not None and not tape.supported:
        return None
    try:
        from ortools.linear_solver import pywraplp
    except ImportError:
        return None
    import numpy as np
    q = Quick(m, tape)
    if not q.ok:
        return None
    most = sum(q.allowed.any(1)) if m.max_moves is None else m.max_moves
    prices = Prices(q, int(most))
    names = [row[0] for row in q.rows]
    lp = pywraplp.Solver.CreateSolver("GLOP")
    big = lp.infinity()
    where = np.argwhere(q.allowed)
    going = [lp.NumVar(0, big, "") for _ in where]
    leave, come = {}, {}
    for j, (v, h) in enumerate(where.tolist()):
        leave.setdefault(int(q.home[v]), []).append(j)
        come.setdefault(h, []).append(j)
    each = {}
    for j, (v, _) in enumerate(where.tolist()):
        each.setdefault(v, []).append(j)
    for js in each.values():
        row = lp.Constraint(-big, 1)
        for j in js:
            row.SetCoefficient(going[j], 1)
    if m.max_moves is not None:
        limit = lp.Constraint(-big, m.max_moves)
        for x in going:
            limit.SetCoefficient(x, 1)
    goals = lp.Objective()
    goals.SetMinimization()
    for x, (v, _) in zip(going, where.tolist()):
        goals.SetCoefficient(x, float(m.min_gain*m.cost[q.vms[v]]))
    share, lost, aims = {}, {}, prices.aims
    for k, aim in enumerate(aims):
        if aim.guest:       # How many whole guests each host has no room for.
            for h in range(len(q.hosts)):
                lost[k, h] = lp.NumVar(0, big, "")
                goals.SetCoefficient(lost[k, h], float(aim.weight))
            if aim.keep:
                short = lp.NumVar(0, big, "")
                goals.SetCoefficient(short, float(aim.keep_weight))
                row = lp.Constraint(aim.keep-sum(prices.full(k)), big)
                row.SetCoefficient(short, 1)
                for h in range(len(q.hosts)):
                    row.SetCoefficient(lost[k, h], -1)
            continue
        w, high = float(aim.weight), lp.NumVar(0, big, "")
        goals.SetCoefficient(high, w)
        for h in range(len(q.hosts)):
            s = share[k, h] = lp.NumVar(0, big, "")
            row = lp.Constraint(0, big)
            row.SetCoefficient(high, 1)
            row.SetCoefficient(s, -1)
            if aim.target is not None:
                over = lp.NumVar(0, big, "")
                goals.SetCoefficient(over, w)
                row = lp.Constraint(-float(aim.target), big)
                row.SetCoefficient(over, 1)
                row.SetCoefficient(s, -1)
    rows, tight = {}, {}

    def cut(key):
        k, i, h, _ = key
        size, fit, come_, go = prices.one(key)
        row = tight[key] = lp.Constraint(-big, fit-prices.guests(k, i, h)[3])
        row.SetCoefficient(lost[k, h], -1)
        for j in come.get(h, ()):
            row.SetCoefficient(going[j], come_[where[j][0]]/size)
        for j in leave.get(h, ()):
            row.SetCoefficient(going[j], -go[where[j][0]]/size)

    def add(key):
        """That load on the host, as a part of its capacity, is at most its share, or its limit."""
        i, h, t = key[-3:]
        _, use, free, load, *_ = q.rows[i]
        size = float(q.rows[i][5][h]) if len(key) == 4 else max(float(prices.top(i, h)), 1.)
        row = rows[key] = lp.Constraint(-big, (0 if len(key) == 4 else prices.top(i, h)/size)-load[h, t]/size)
        if len(key) == 4:
            row.SetCoefficient(share[key[0], h], -1)
        for j in come.get(h, ()):
            row.SetCoefficient(going[j], use[where[j][0], t]/size)
        for j in leave.get(h, ()):
            row.SetCoefficient(going[j], -free[where[j][0], t]/size)
        return row
    # Hosts that start over a limit may stay so. An unlimited host needs no row.
    capped = {(i, h) for i, row in enumerate(q.rows) for h in range(len(q.hosts)) if prices.top(i, h) < EXACT and row[3][h].max() <= prices.top(i, h)}
    counts = {(k, i) for k, aim in enumerate(aims) if not aim.guest for i, r in enumerate(names) if r in aim.of}
    needs = [(k, i) for k, aim in enumerate(aims) for i, r in enumerate(names) if r in aim.guest]
    x, got = np.zeros(len(where)), {}       # The last solution. The solver forgets it when the model changes.

    def converge(most, goal=None):
        nonlocal x, prices, got
        best, fresh = None, bool(rows or tight)
        while True:
            more = []
            for k, i in needs:
                for h in range(len(q.hosts)):
                    most_ = prices.guests(k, i, h)[3]
                    if not most_:
                        continue
                    ins, outs = ([j for j in table.get(h, ()) if x[j] > 1e-9] for table in (come, leave))
                    size, fit, inn, out = prices.steps(k, i, h, slice(None), [where[j][0] for j in ins+outs])
                    now = most_-fit+(x[ins]@inn[:len(ins)]-x[outs]@out[len(ins):])/size
                    t = int(now.argmax())
                    if (k, i, h, t) not in tight and now[t] > got.get(("lost", k, h), 0)+1e-7:
                        more.append((k, i, h, t))
            moved = np.zeros((len(q.vms), len(q.hosts)))
            moved[where[:, 0], where[:, 1]] = x
            gone, new = moved.sum(1), []
            for i, (_, use, free, load, *_) in enumerate(q.rows):
                now = load+moved.T@use
                np.subtract.at(now, q.home, gone[:, None]*free)
                for h in range(len(q.hosts)):
                    t = int(now[h].argmax())
                    if (i, h) in capped and (i, h, t) not in rows and now[h, t] > prices.top(i, h)*(1+1e-7):
                        new.append((i, h, t))
                    for k in (k for k, j in counts if j == i):
                        c = q.rows[i][5][h]
                        if c > 0 and (k, i, h, t) not in rows and now[h, t]/c > got.get(("share", k, h), -1)+1e-7:
                            new.append((k, i, h, t))
            if not fresh and not new and not more or monotonic() >= until:
                return best
            for key in new:
                add(key)
            for key in more:
                cut(key)
            lp.SetTimeLimit(max(1, int(1000*min(until-monotonic(), 10**6))))
            if lp.Solve() != pywraplp.Solver.OPTIMAL:
                return best
            x, fresh = np.array([y.solution_value() for y in going]), False
            got = {(name, *key): y.solution_value() for name, table in (("lost", lost), ("share", share)) for key, y in table.items()}
            prices = Prices(q, int(most))
            for key, row in rows.items():
                size = float(q.rows[key[-3]][5][key[-2]]) if len(key) == 4 else max(float(prices.top(*key[:2])), 1.)
                p = floor(max(0., -row.dual_value())/size*FINE)
                if p:
                    (prices.share if len(key) == 4 else prices.limit)[key] = p
            for key, row in tight.items():
                p = floor(max(0., -row.dual_value())/prices.one(key)[0]*FINE)
                if p:
                    prices.cut[key] = p
            now = prices.trimmed().bound()
            if best is None or now > best[0]:
                best = now, prices
            if goal is not None and best[0] >= goal:
                return best
    if sizes is None:
        return converge(most, goal)
    out = {}
    for n in sorted(sizes, reverse=True):
        limit.SetUb(float(n))
        best = converge(n)
        for k, low in best[1].bounds(sizes).items() if best else ():
            out[k] = max(low, out.get(k, low))
        if monotonic() >= until:
            break
    return out or None


def lower(snapshot, seconds=30):
    """A score of the balance that no plan with up to max_moves moves gets below, and the Prices that prove it, or None."""
    from . import Model, digest, require
    from .balance import least
    from .series import timed
    from .tape import Tape
    until = monotonic()+seconds
    tape = Tape(snapshot) if timed(snapshot) else None
    m = tape.m if tape else Model(snapshot)
    require(m.balance, "a bound needs a balance objective")
    gain = m.min_gain
    def best(m, until):
        found = relaxed(m, until, tape)
        known = [x for x in (found and found[0], least(m, tape)) if x is not None]
        return found, str(max(known)) if known else None
    found, low = best(m, monotonic()+seconds/2 if m.min_gain else until)
    out = dict(snapshot_sha256=digest(snapshot), at_least=low, without_move_cost=low)
    if m.min_gain:      # As in a curve.
        m.min_gain = Fraction(0)
        other, free = best(m, until)
        m.min_gain = gain
        out["without_move_cost"] = free
        if other and (not found or other[1].bound() > found[0]):       # Those prices hold with the cost of moves too.
            found = other[1].bound(), other[1]
        known = [Fraction(x) for x in (low, free, found and found[0]) if x is not None]
        out["at_least"] = str(max(known)) if known else None
    return out | (dict(max_moves=m.max_moves) if m.max_moves is not None else {}) | dict(seconds=round(seconds-(until-monotonic()), 3)), found and found[1]
