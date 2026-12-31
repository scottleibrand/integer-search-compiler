"""Bounds on targets from what has to leave each host, with a Lean proof that does not rely on how they were found."""
from fractions import Fraction
import json
from math import lcm
from time import monotonic

from . import Model, digest, require


class Rows:
    """The end limits of a host in whole numbers: rows of (what, most, part, limit, time steps, start, what each VM frees)."""
    def __init__(self, m, tape, h):
        import numpy as np
        names = tape.names if tape else {}
        self.vms = [v for v in m.vms if m.current[v] == h and any(x != h for x in m.reach[v])]
        self.costs, rows = [m.cost[v] for v in self.vms], []
        for r in names:
            use = [tape.freed(v, r) for v in self.vms]
            if (h, r) in tape.end:
                rows.append((f"{r} at any time", 0, Fraction(0), tape.end[h, r], range(tape.n), tape.start[h, r], use))
            for x in tape.rules:
                if (x.host, x.resource) == (h, r):
                    rows.append((f"{r} percentile", x.most, Fraction(x.part), x.limit, x.steps, x.start, [[xs[t] for t in x.steps] for xs in use]))
        for r, top in m.asked_ends.get(h, {}).items():
            if r not in names.values():
                xs = [m.start[h][r], top, *(m.demand[v][r]*(1-m.keep[r]) for v in self.vms)]
                unit = lcm(*(Fraction(x).denominator for x in xs))
                start, top, *use = [int(x*unit) for x in xs]
                rows.append((r, 0, Fraction(0), top, [0], [start], [[x] for x in use]))
        self.rows = []
        for what, most, part, limit, steps, start, use in rows:
            limit = Fraction(limit)
            whole = part.denominator*limit.denominator
            big = (max(start, default=0)+sum(max(x, default=0) for x in use)+abs(limit)+1)*whole*(sum(self.costs)+1)
            kind = np.int64 if big < 2**60 else object
            self.rows.append((what, most, int(part*whole), whole, int(limit*whole), list(steps), np.array(start, dtype=kind),
                              np.array(use, dtype=kind).reshape(len(self.vms), len(start))))


class Tree:
    """A proof that no VMs that cost at most `budget` together are enough, or ok is False."""
    def __init__(self, rows, costs, budget, until, size=4000):
        import numpy as np
        self.np, self.rows, self.costs, self.budget, self.until, self.size = np, rows.rows, costs, budget, until, size
        self.used, self.n = [set() for _ in self.rows], 0
        self.ok = True
        self.root = self.grow(0, budget, [x[6] for x in self.rows])

    def leaf(self, i, budget, now):
        """A rule that is broken even if the VMs from i on that the budget allows leave."""
        np = self.np
        may = [j for j in range(i, len(self.costs)) if self.costs[j] <= budget]
        costs = np.array([self.costs[j] for j in may], dtype=np.int64)
        for k, (_, most, part, whole, limit, _, _, use) in enumerate(self.rows):
            use, prices = use[may], {0}
            if len(may) and costs.sum() > budget:
                # The price at which the budget runs out, at the steps that decide.
                for t in np.argsort(-(now[k]-use.sum(0)), kind="stable")[[0, most//2, most]]:
                    left = budget
                    for x, c in sorted(((int(u)//int(c) if c else 0, int(c)) for u, c in zip(use[:, t], costs)), reverse=True):
                        left -= c
                        if left < 0:
                            prices.add(x)
                            break
            for price in sorted(prices):
                xs = now[k]-(np.maximum(0, use-price*costs[:, None]).sum(0) if len(may) else 0)-price*budget
                order = np.argsort(-xs, kind="stable")[:most+1]
                low, high = int(xs[order[most]]), int(xs[order[most-1]]) if part else 0
                if (whole-part)*low+part*high > limit:
                    self.used[k].update(order.tolist())
                    return k, price, low, high
        return None

    def grow(self, i, budget, now):
        self.n += 1
        if not self.ok or self.n > self.size or monotonic() > self.until:
            self.ok = False
            return None
        found = self.leaf(i, budget, now)
        if found:
            return found
        if i == len(self.costs):
            self.ok = False
            return None
        stay = self.grow(i+1, budget, now)
        leave = self.grow(i+1, budget-self.costs[i], [x-y[7][i] for x, y in zip(now, self.rows)]) if self.ok and self.costs[i] <= budget else None
        return stay, leave

    def text(self, use, x):
        """This part of the tree in Lean, for a host that lists only the rules in use. None is a branch that the budget rules out."""
        if x is None:
            return "(.fail 0 0 0 0)"
        if len(x) == 2:
            return f"(.split {self.text(use, x[0])} {self.text(use, x[1])})"
        return f"(.fail {use.index(x[0])} {x[1]} ({x[2]}) ({x[3]}))"


def prove(rows, costs, aim, until):
    """(what it costs at least to meet the host, its Tree), up to aim, or None as the cost if nothing is enough."""
    every = sum(costs)
    tree = Tree(rows, costs, every, until)
    if tree.ok:
        return None, tree
    low, high, best, here = 0, aim, None, aim        # Meeting it costs at least low. Mostly the first try does. If not, less can be proved.
    while low < high:
        tree = Tree(rows, costs, here-1, until)
        if tree.ok:
            low, best = here, tree
        else:
            high = here-1
        here = (low+high+1)//2
    return low, best


class Bounds:
    """What every plan for the targets of a snapshot costs at least, by the number that it meets, and how many it can meet."""
    def __init__(self, snapshot, seconds=30):
        from .percentiles import leaving
        from .series import timed
        from .tape import Tape
        until = monotonic()+seconds
        tape = Tape(snapshot) if timed(snapshot) else None
        self.m = m = tape.m if tape else Model(snapshot)
        self.sha = digest(snapshot)
        require(m.targets, "the snapshot has no targets")
        self.hosts, self.rows, self.costs, self.moves = m.targets, [], [], []
        for i, h in enumerate(m.targets):
            rows = Rows(m, tape, h)
            # The VMs that free most for their cost come first, which keeps the tree small.
            def worth(j):
                return sum(float(x[7][j].sum())/(1+abs(x[4])/x[3])/max(1, len(x[5])) for x in rows.rows)/(rows.costs[j] or .5)
            order = sorted(range(len(rows.vms)), key=lambda j: (-worth(j), rows.vms[j]))
            rows.vms, rows.costs = [rows.vms[j] for j in order], [rows.costs[j] for j in order]
            rows.rows = [(*x[:7], x[7][order]) for x in rows.rows]
            self.rows.append(rows)
            goal = leaving(tape, h) if tape else (len(rows.vms), sum(rows.costs))
            few, cheap = (int(x) for x in goal) if goal else (0, 0)
            for out, costs, aim in (self.costs, rows.costs, cheap), (self.moves, [1]*len(rows.vms), few):
                part = monotonic()+(until-monotonic())/(2*(len(m.targets)-i))
                out.append(prove(rows, costs, aim, part))
        can = sorted(c for c, _ in self.costs if c is not None)
        self.cheapest = {n: sum(can[:n]) for n in range(1, len(can)+1)}
        self.most = len(can)
        few = sorted(c for c, _ in self.moves if c is not None)
        if m.max_moves is not None:
            self.most = min(self.most, max(n for n in range(len(few)+1) if sum(few[:n]) <= m.max_moves))

    def report(self):
        m = self.m
        return dict(snapshot_sha256=self.sha, targets=dict(
            missed_at_least=len(m.targets)-self.most, cost_at_least={str(n): c for n, c in self.cheapest.items() if n <= self.most},
            leaving={h: None if c is None else dict(cost_at_least=c, moves_at_least=n) for h, (c, _), (n, _) in zip(self.hosts, self.costs, self.moves)})) | (
                dict(max_moves=m.max_moves) if m.max_moves is not None else {})

    def source(self):
        """The Lean file for the report."""
        from .proof import library
        m, out = self.m, []

        def many(xs):
            return "["+", ".join(map(str, xs))+"]"
        limited = m.max_moves is not None
        for i, (h, rows) in enumerate(zip(self.hosts, self.rows)):
            trees = [t for t in (self.costs[i][1], self.moves[i][1] if limited else None) if t]
            use = [k for k in range(len(rows.rows)) if any(t.used[k] for t in trees)]
            lines, places = [], {}
            for k in use:
                what, most, part, whole, limit, steps, start, free = rows.rows[k]
                keep = range(len(steps)) if most else sorted(set().union(*(t.used[k] for t in trees)))   # For a limit at every step those that are used do.
                places[k] = {t: j for j, t in enumerate(keep)}
                cols = ", ".join(f"⟨{start[t]}, {many(free[:, t])}⟩" for t in keep)
                lines.append(f"  -- {json.dumps(what)}\n  ⟨{most}, {part}, {whole}, {limit}, [{cols}]⟩")
            out.append(f"-- Host {json.dumps(h)}. VMs that may leave: {', '.join(map(json.dumps, rows.vms))}\ndef host{i} : Host := ⟨{many(rows.costs)}, [\n"+",\n".join(lines)+"]⟩")
            for name, (_, t) in [("cost", self.costs[i])]+([("moves", self.moves[i])] if limited else []):
                if t:
                    bits = many(sum(1 << places[k][s] for s in t.used[k]) for k in use)
                    out.append(f"def {name}{i} : Proof := ⟨{t.budget}, {bits}, {t.text(use, t.root)}⟩")
                else:
                    out.append(f"def {name}{i} : Proof := ⟨0, [], .fail 0 0 0 0⟩")
        n = len(self.hosts)
        hosts = "[" + ", ".join(f"host{i}" for i in range(n))+"]"
        # A target that nothing meets can claim any number. This one is more than all VMs cost.
        every = 1+sum(sum(x.costs) for x in self.rows)
        costs = [every if c is None else c for c, _ in self.costs]
        out += [f"/-- The targets: {', '.join(map(json.dumps, self.hosts))} -/\ndef hosts : List Host := {hosts}",
                f"/-- What it costs at least to meet each. {every} stands for one that nothing meets. -/\ndef costs : List Nat := {many(costs)}",
                "theorem costs_ok : allOk hosts costs ["+", ".join(f"cost{i}" for i in range(n))+"] = true := by decide +kernel"]
        for i, (c, _) in enumerate(self.costs):
            if c is None:
                out.append(f"/-- {json.dumps(self.hosts[i])} does not meet its limits whatever leaves it. -/\ntheorem never{i} (gone : List Bool) (come : Nat → Nat → Nat) : ¬ host{i}.Met gone come := fun met => by\n"
                           f"  have low := Proof.bound (p := cost{i}) (least := host{i}.costs.sum + 1) (by decide +kernel) met\n  have high := paid_le host{i}.costs gone\n  omega")
            elif c:
                out.append(f"/-- {json.dumps(self.hosts[i])} meets its limits only if VMs that cost {c} or more leave it. -/\ntheorem host{i}_cost (gone : List Bool) (come : Nat → Nat → Nat) (met : host{i}.Met gone come) : {c} ≤ paid host{i}.costs gone :=\n"
                           f"  Proof.bound (p := cost{i}) (by decide +kernel) met")
        for k, low in self.cheapest.items():
            if not low:
                continue
            price = sorted(costs)[k-1]
            out.append(f"/-- A plan that meets {k} or more of the targets costs at least {low}. -/\ntheorem cost_of_{k} (os : List Outcome) (holds : Holds hosts os) (met : {k} ≤ os.countP (·.met)) : {low} ≤ total hosts os :=\n"
                       f"  cost_bound {price} {k} {low} hosts costs _ costs_ok (by decide +kernel) os holds met")
        can = len(self.cheapest)
        if can < n:
            out.append(f"/-- No plan meets more than {can} of the {n} targets. -/\ntheorem most_met (os : List Outcome) (holds : Holds hosts os) : os.countP (·.met) ≤ {can} :=\n"
                       f"  met_ever {every} {can} hosts costs _ costs_ok (by decide +kernel) os holds")
        if limited and self.most < can:
            top = m.max_moves
            moves = [every+top if c is None else c for c, _ in self.moves]
            price = sorted(moves)[self.most]
            out.append("theorem moves_ok : allOk (hosts.map Host.count) "+many(moves)+" ["+", ".join(f"moves{i}" for i in range(n))+"] = true := by decide +kernel\n\n"
                       f"/-- No plan in which at most {top} VMs leave the targets meets more than {self.most} of the {n}. -/\n"
                       f"theorem most_met_by_moves (os : List Outcome) (holds : Holds hosts os) (few : total (hosts.map Host.count) os ≤ {top}) : os.countP (·.met) ≤ {self.most} :=\n"
                       f"  met_bound {price} {self.most} {top} _ _ _ moves_ok (by decide +kernel) os (holds.count) few")
        return library("Leaving")+f"\nnamespace Site\nopen Leaving\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n-- snapshot {self.sha}\n"+"\n\n".join(out)+"\n\nend Site\n"
