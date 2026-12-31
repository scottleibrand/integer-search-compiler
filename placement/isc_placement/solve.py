"""CP-SAT is an untrusted proposer. Each returned witness passes check()."""
from collections import Counter
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isfinite, lcm
from random import Random
from time import monotonic
from . import Model, State, blocked, changed, check, digest, _order, require, run_steps
from .failures import Aftermath, NoRoom, after
from .detours import _detour
from .advice import explained, shortfall, where_stuck, why_none
from .balance import Descent, fitting, roof
from .quick import Quick, quick, standstill
from .limited import limited

BIG = 2**61
ROUNDED = 1_000_000
RESTARTS = 20_000       # Variables for VMs that start again, if all host failures are in the model from the start.
REMOVALS = 500        # Most choices of removed VMs for a proportional split.


@dataclass
class _Veto:
    """A callback rejected this assignment with this particular set of retirements."""
    row: dict
    retired: tuple


def _excluded(plan, cuts):
    for cut in cuts:
        if isinstance(cut, _Veto):
            if set(plan["retired"]) != set(cut.retired):
                continue
            cut = cut.row
        if all(plan["assign"].get(v) == h for v, h in cut.items()):
            return True
    return False


def _alternate_orders(m, plan, until, budget=20_000):
    """A black-box check can depend on the entire history, even across disjoint hosts.

    Try other direct orders after a veto. Neither commuting independent moves
    nor caching a set of pending moves is sound for an arbitrary callback.
    """
    a = plan["assign"]
    first = [step["vm"] for step in plan["steps"]]
    if len(first) < 2:
        return
    state = State(m, plan["retired"])
    path, pending = [], set(first)
    stack = [iter(first)]
    while stack:
        v = next(stack[-1], None)
        if v is None:
            stack.pop()
            if path:
                v = path.pop()
                state.undo(v, m.current[v])
                pending.add(v)
            continue
        if budget <= 0 or monotonic() >= until:
            raise TimeoutError
        budget -= 1
        if state.problem(v, a[v]) is not None:
            continue
        pending.remove(v)
        path.append(v)
        state.put(v, a[v])
        if not pending and path != first:
            yield [dict(vm=u, to=a[u]) for u in path]
        stack.append(iter(sorted(pending)))


def _reachable(m, plan, weight, until):
    """As much of a plan as can be carried out: {assign, retired, steps}, or None. Heuristic.

    For each new VM, make room at its destination by moves of the plan, each of
    which may first need room at its own destination. VMs that may not stay
    where they are move too. Moves that help neither are left out. The caller has to check the result.
    """
    a = plan["assign"]
    new = sorted((v for v in a if m.current[v] is None), key=lambda v: (-weight.get(v, 0), v))
    due = {v for v, h in m.current.items() if h is not None and h not in m.allowed[v]}
    rng, best = Random(0), None

    def attempt(rank):
        state, steps, left = State(m, plan["retired"]), [], 2_000
        around = {h: [v for v in on if a.get(v) not in (None, h)] for h, on in state.on.items()}

        def near(v, h):
            """VMs that the plan moves out of h, or out of a domain that v enters."""
            more = {u for k, z, s, _, where in m.crossings(v, m.current[v], h)[1] for u in m.members[s]
                    if u != v and where.get(m.current[u]) == z != where.get(a.get(u, m.current[u]))}
            return around[h]+sorted(more-set(around[h]))

        def go(v, path):
            """Move v to its destination, after whatever that needs. False leaves the state as it was."""
            nonlocal left
            h, n = a[v], len(steps)
            while state.problem(v, h) is not None:
                for u in sorted(near(v, h), key=rank):
                    if left <= 0 or monotonic() >= until:
                        break
                    left -= 1
                    if state.at[u] == m.current[u] and u not in path and go(u, path | {u}):
                        break
                else:
                    u = None
                if u is None or left <= 0 or monotonic() >= until:
                    while len(steps) > n:
                        u = steps.pop()
                        state.undo(u, m.current[u])
                    return False
            state.put(v, h)
            steps.append(v)
            return True
        placed = set()
        while True:
            more = {v for v in [*sorted(due-set(steps)), *new] if v not in placed and v not in steps and go(v, {v})}
            if not more:
                return steps if due <= set(steps) else None
            placed |= more

    def score(steps):
        return -sum(weight.get(v, 1) for v in steps if m.current[v] is None), sum(m.cost[v] for v in steps if m.current[v])

    def works(steps):
        try:
            run_steps(m, [dict(vm=v, to=a[v]) for v in steps], plan["retired"])
        except ValueError:
            return False
        return True
    big = {v: (-max(x/max(1, m.capacity[a[v]][r]) for r, x in m.demand[v].items()), v) for v in a}
    for k in range(30):
        luck = {v: rng.random() for v in a}
        steps = attempt(big.get if not k else luck.get)
        if steps and (best is None or score(steps) < score(best)):
            best = steps
        if monotonic() >= until or best and len({*best} & {*new}) == len(new):
            break
    if best is None:
        return None
    for v in [v for v in reversed(best) if m.current[v] is not None and v not in due]:
        if monotonic() >= until:
            break
        less = [u for u in best if u != v]
        if works(less):
            best = less
    assign = {v: h for v, h in m.current.items() if h is not None} | {v: a[v] for v in best}
    return dict(assign=assign, retired=list(plan["retired"]), steps=[dict(vm=v, to=a[v]) for v in best])


def shortage(snapshot):
    """Necessary aggregate inequalities, also for groups forced into a host pool."""
    m = Model(snapshot)
    for pool in sorted({tuple(m.hosts)} | {tuple(a) for a in m.allowed.values()}):
        forced = [v for v in m.vms if v not in m.optional and set(m.allowed[v]).issubset(pool)]
        def survivors(resource=None):
            # For a lower bound, grant every pool its most helpful removals
            # inside this set. Proportional-only survivors can only grow.
            # Different resources may need different optimistic choices.
            gone = set()
            for k, placed in m.pools.values():
                candidates = set(placed).intersection(forced)
                if resource is not None:
                    candidates = sorted(candidates, key=lambda v: (-m.demand[v][resource], v))
                else:
                    candidates = sorted(candidates)
                gone.update(candidates[:k])
            return [v for v in forced if v not in gone]

        counted = survivors()
        slots = min(len(pool), len(m.hosts) - m.retire)
        for service in sorted(m.caps):
            vs = [v for v in counted if m.service[v] == service]
            available = sum(sorted((m.slots(h, service) for h in pool), reverse=True)[:slots])
            if len(vs) > available:
                return dict(kind="service", service=service, hosts=list(pool), vms=vs,
                            need=len(vs), available=available)
        for r in m.resources:
            available = sum(sorted((m.limit[h][r] for h in pool), reverse=True)[:slots])
            vs = survivors(r) if m.proportional else counted
            need = sum(m.demand[v][r] for v in vs)
            if need > available:
                return dict(kind="capacity", resource=r, hosts=list(pool), vms=vs,
                            need=str(need), available=str(available))
        if counted and not slots:
            return dict(kind="no_destination", hosts=list(pool), vms=counted,
                        need=len(counted), available=0)
    return None


def _same(plan):
    return frozenset(plan["assign"].items()), frozenset(plan["retired"])


def ceil_div(a, b):
    return -(-a // b)


class Search:
    """Exact integer limits, plus utilization in units of 1/scale."""
    def __init__(self, m, peak_scale=None):
        self.m, self.overruns, self.rng = m, 0, Random(0)
        # Pool redistribution can change denominators. Preserve both pre- and
        # post-redistribution units, including grandfathered load limits.
        kept = {v: {r: x*m.keep[r] for r, x in m.demand[v].items()} for v in m.vms}
        soft = [{r: m.soft.get(h, {}).get(r, Fraction(0)) for r in m.resources} for h in m.soft]
        ends = [{r: m.ends[h].get(r, Fraction(0)) for r in m.resources} for h in m.ends]
        asked = [{r: m.asked_ends[h].get(r, Fraction(0)) for r in m.resources} for h in m.asked_ends]
        brim = [{r: m.brim[h].get(r, Fraction(0)) for r in m.resources} for h in m.brim]
        failing = [*m.failure.limits.values()] if m.failure else []
        rows = [*failing, *m.capacity.values(), *m.before.values(), *m.demand.values(), *m.policy.values(), *ends, *asked, *brim, *kept.values(), *soft]
        rows += [{r: aim.guest.get(r, Fraction(0)) for r in m.resources} for aim in m.balance.values()]
        unit = {r: lcm(*(x[r].denominator for x in rows)) for r in m.resources}
        self.unit = unit
        self.demand = {v: [int(m.demand[v][r]*unit[r]) for r in m.resources] for v in m.vms}
        # The part of a VM's load that its current host keeps even if it leaves.
        self.kept = {v: [int(kept[v][r]*unit[r]) for r in m.resources] for v in m.vms}
        self.removals = self.combos()
        self.capacity = {h: [int(m.capacity[h][r]*unit[r]) for r in m.resources] for h in m.hosts}
        self.limit = {h: [int(m.limit[h][r]*unit[r]) for r in m.resources] for h in m.hosts}
        self.policy = {h: [int(m.policy[h][r]*unit[r]) for r in m.resources] for h in m.hosts}     # Without end limits.
        # Hosts where each VM fits on its own.
        self.fits = {v: [h for h in m.allowed[v]
                         if all(d <= c for d, c in zip(self.demand[v], self.limit[h]))
                         and (m.service[v] not in m.caps or m.slots(h, m.service[v]))] for v in m.vms}
        # None stands for unplaced or removed.
        self.options = {v: self.fits[v]+[None]*(v in m.optional or v in m.removable) for v in m.vms}
        self.goals = [i for i, r in enumerate(m.resources) if r in (
            {r for aim in m.balance.values() if not aim.guest for r in aim.of} if m.balance else m.peak_resources)]
        # One VM outweighs every VM of lower priority together.
        self.weight, step = {}, 1
        for level in sorted(set(m.optional.values())):
            vs = [v for v in m.optional if m.optional[v] == level]
            self.weight.update(dict.fromkeys(vs, step))
            step *= len(vs)+1
            require(step < BIG, "too many optional VMs at different priorities")
        self.scale = peak_scale or self.exact_scale()
        self.exact = self.scale is not None and peak_scale is None
        # Hosts whose failure the model covers. The others are checked once there is a plan.
        self.failing = set()
        self.homes = {}         # Where VMs start again, by plan.
        self.sore = set()       # Hosts that would be over a limit if another one failed now.
        if m.failure:
            now = Aftermath(m, {v: h for v, h in m.current.items() if h in m.start}, [])
            self.sore = {h for f in m.failure.hosts for h in now.strained(f)}
            size = {f: sum(len(m.reach[v]) if m.failure.starts(m.service[v]) else 0 for v in m.vms if f in self.options[v])
                    for f in m.failure.hosts}
            if sum(size.values()) <= RESTARTS:
                self.failing = set(size)
        self.scale = self.scale or ROUNDED
        self.aims, self.gain, self.factor, self.memo = [], 0, 1, {}
        self.guests, self.sized = [], []
        if m.balance:
            self.weigh()

    def weigh(self):
        """The balance goal in whole numbers: 1/factor is one unit of its value."""
        m, aims = self.m, [a for a in self.m.balance.values() if not a.guest]
        rooms = [a for a in self.m.balance.values() if a.guest]
        most = [{h: int(fitting(m, a, h, dict.fromkeys(a.guest, 0))) for h in m.hosts} for a in rooms]
        full = sum(a.weight*sum(row.values())+a.keep_weight*a.keep for a, row in zip(rooms, most))
        spread = lcm(*(a.target.denominator for a in aims if a.target is not None))
        for scale, exact in ((self.scale, self.exact), (ROUNDED, False), (10_000, False), (1_000, False)):
            if exact:
                scale = lcm(scale, spread)
            times = lcm((m.min_gain*scale).denominator, *(x.denominator for a in m.balance.values() for x in (a.weight, a.keep_weight)))
            high = max((ceil_div(self.limit[h][i]*scale, self.capacity[h][i]) for h in m.hosts for i in self.goals
                        if self.capacity[h][i]), default=0)+2*len(m.vms)
            top = scale*times*full+times*high*(len(m.hosts)+1)*sum(a.weight for a in aims)+m.min_gain*scale*times*sum(m.cost.values())
            if top < BIG:
                break
        else:
            raise ValueError("the weights of balance or min_gain are too fine for CP-SAT")
        self.scale, self.exact, self.factor, self.gain = scale, exact, scale*times, int(m.min_gain*scale*times)
        self.aims = [(int(a.weight*times), None if a.target is None else int(a.target*scale), [m.resources.index(r) for r in a.of])
                     for a in aims]
        at = m.resources.index
        self.guests = [(int(a.weight*self.factor), [(at(r), int(x*self.unit[r])) for r, x in a.guest.items()],
                        {h: {at(r): int(roof(m, h, r)*self.unit[r]) for r in a.guest} for h in m.hosts}, row,
                        a.keep, int(a.keep_weight*self.factor))
                       for a, row in zip(rooms, most)]
        self.sized = sorted({i for _, sizes, *_ in self.guests for i, _ in sizes})

    def ticks(self, d, h, i):
        """The share of a load on h in units of 1/scale, rounded up."""
        return -(-d*self.scale//self.capacity[h][i]) if self.capacity[h][i] else 0

    def parts(self, v, h):
        """part() for every resource."""
        if (v, h) not in self.memo:
            self.memo[v, h] = [self.part(v, i, h) for i in range(len(self.m.resources))]
        return self.memo[v, h]

    def balance(self, loads, cost, real):
        """The balance goal of these shares by (host, resource). real has the loads themselves where guests need them."""
        value = self.gain*cost
        for w, sizes, roofs, most, keep, extra in self.guests:
            fit = sum(max(0, min((roofs[h][i]-real.get((h, i), 0))//x for i, x in sizes)) for h in most)
            value += w*(sum(most.values())-fit)+extra*max(0, keep-fit)
        for w, target, of in self.aims:
            top = {}
            for (h, i), x in loads.items():
                if i in of:
                    top[h] = max(top.get(h, 0), x)
            value += w*(max(top.values(), default=0)+(0 if target is None else sum(max(0, x-target) for x in top.values())))
        return value

    def combos(self):
        """Every joint choice of removed VMs in pools that split proportionally, with the demands it causes."""
        pools = self.m.proportional
        if not pools:
            return []
        # product() exhausts its input iterators before yielding even one tuple.
        count = 1
        choices = []
        for s in pools:
            k, placed = self.m.pools[s]
            count *= comb(len(placed), k)
            require(count <= REMOVALS, f"over {REMOVALS} ways to remove members of proportional pools")
            choices.append(combinations(placed, k))
        rows = []
        for groups in product(*choices):
            gone = {v for vs in groups for v in vs}
            tables = self.m.overrides(gone, skip_invalid=True)
            if tables:
                rows.append((gone, tables))
        return rows

    def part(self, v, i, h):
        """What v adds to h on top of the load h keeps from its starting VMs."""
        return self.demand[v][i]-(self.kept[v][i] if self.m.current[v] == h else 0)

    def exact_scale(self):
        """Common denominator of every possible utilization, or None if too large for CP-SAT."""
        m, scale, sizes = self.m, 1, {}
        for i in self.goals:
            sizes[i] = {x for v in m.vms for x in (self.demand[v][i], self.kept[v][i],
                                                   self.demand[v][i]-self.kept[v][i]) if x}
        for i, cap in {(i, c) for row in self.capacity.values() for i, c in enumerate(row) if c and i in sizes}:
            for d in sizes[i]:
                scale = lcm(scale, cap // gcd(d, cap))
            if scale * (len(m.vms)+2) >= BIG:
                return None
        if m.proportional:
            # The raw shares alone do not determine a safe denominator.
            # Exact when every possible survivor utilization fits the scale.
            for i in self.goals:
                r = m.resources[i]
                caps = {m.capacity[h][r] for h in m.hosts if m.capacity[h][r]}
                amounts = {row[r] for _, tables in self.removals for _, share in tables
                           for row in share.values() if row[r]}
                for cap in caps:
                    for d in amounts:
                        scale = lcm(scale, (d / cap).denominator)
                        if scale * (len(m.vms)+2) >= BIG:
                            return None
        return scale

    def voluntary(self, v):
        """A placed VM that may stay where it is and has a cost to move."""
        return self.m.cost[v] and self.m.current[v] in self.fits[v]

    def build(self, options, cuts, relax=False, until=float("inf"), cool=False, rounds=0):
        """A model over the given destinations. VMs with one option become constants.
        Raises TimeoutError once until has passed, since building can outlast the search.
        cool keeps every host that receives a VM within its soft limits at the end.
        rounds > 0 allows only plans whose moves split into that many rounds, each
        of which fits in any order. Such a plan nearly always has a direct order.

        relax adds a slack variable to each capacity, service cap and the move limit.
        """
        from ortools.sat.python import cp_model
        m, model = self.m, cp_model.CpModel()
        total = cp_model.LinearExpr.weighted_sum
        impossible = lambda: model.add_bool_or([])
        where = {h: [] for h in m.hosts}
        x, fixed = {}, {}
        for v in m.vms:
            if monotonic() >= until:
                raise TimeoutError
            if not options[v]:
                impossible()
            elif len(options[v]) == 1:
                fixed[v] = options[v][0]
            else:
                for h in options[v]:
                    x[v, h] = model.new_bool_var("")
                    if h is not None:
                        where[h].append(v)
                model.add_exactly_one(x[v, h] for h in options[v])
        held = {h: [] for h in m.hosts}
        for v, h in fixed.items():
            if h is not None:
                held[h].append(v)
        for k, placed in m.pools.values():
            model.add(sum(int(fixed[v] is None) if v in fixed else x.get((v, None), 0) for v in placed) == k)
        slack, excess = {}, {}
        off = {}
        if m.retire:
            off = {h: model.new_bool_var("") for h in m.hosts}
            model.add(sum(off.values()) == m.retire)
            for h in m.hosts:
                if held[h]:
                    model.add(off[h] == 0)
                for v in where[h]:
                    model.add_implication(x[v, h], off[h].negated())

        def slot(key, most):
            if key not in slack:
                most = len(m.vms) if key[0] == "service_cap" else most      # Shared by all hosts.
                slack[key] = model.new_int_var(0, most, ""), most
                excess[key] = [0]

        def exceeded(pairs, base, cap, start, limit, arrivals, forced, key):
            """A limit that starts exceeded. Without a raise it takes no arrivals and may not get worse.
            A raise must cover the starting load too, or the limit would stay exceeded."""
            pairs = [(c, var) for c, var in pairs if c]
            high = base+sum(c for c, _ in pairs if c > 0)
            if high <= limit and not arrivals and not forced:
                return
            most = max(high, start)-cap
            require(most < BIG, "one host's total demand is too large for CP-SAT")
            slot(key, most)
            lift, need, term = model.new_bool_var(""), model.new_int_var(start-cap, most, ""), model.new_int_var(0, most, "")
            load = total([var for _, var in pairs], [c for c, _ in pairs])+base
            model.add(load <= limit).only_enforce_if(lift.negated())
            for var in arrivals:
                model.add_implication(var, lift)
            if forced:
                model.add(lift == 1)
            model.add_max_equality(need, [load-cap, start-cap])
            model.add(term == need).only_enforce_if(lift)
            model.add(term == 0).only_enforce_if(lift.negated())
            excess[key].append(term)

        def at_most(pairs, bound, key=None):
            pairs = [(c, var) for c, var in pairs if c]
            if relax and key:
                most = max(0, sum(c for c, _ in pairs if c > 0)-bound)
                if most:     # A negative coefficient belongs to a host that may retire.
                    require(most < BIG, "one host's total demand is too large for CP-SAT")
                    slot(key, most)
                    excess[key].append(total([v for _, v in pairs], [c for c, _ in pairs])-bound)
                return
            if bound < sum(c for c, _ in pairs if c < 0):
                return impossible()
            size = sum(c for c, _ in pairs if c > 0)
            if size > bound:
                g = gcd(*(c for c, _ in pairs))
                require(sum(abs(c) for c, _ in pairs) // g < BIG,
                        "one host's total demand is too large for CP-SAT")
                model.add(total([var for _, var in pairs], [c // g for c, _ in pairs]) <= bound // g)

        met = {h: model.new_bool_var("") for h in m.targets} if not relax else {}
        for h, n in {x.host: x.needs for x in m.rules if x.needs and x.host in met}.items():
            stay = [x.get((v, h), 0) if v not in fixed else int(fixed[v] == h) for v in m.vms if m.current[v] == h]
            model.add(sum(stay) <= len(stay)-n).only_enforce_if(met[h])
        for rule in m.rules:
            self.percentile(model, rule, x, fixed, met.get(rule.host))
        rows, floor, top, shares, real = [], 0, 0, {}, {}
        lost = dict.fromkeys(m.hosts, False)     # Certain to lose a VM.
        residents = {h: [] for h in m.hosts}
        for v, h in m.current.items():
            if h in residents:
                residents[h].append(v)
            if h in lost and h not in options[v]:
                lost[h] = True
        for h in m.hosts:
            if monotonic() >= until:
                raise TimeoutError
            for i in range(len(m.resources)):
                r = m.resources[i]
                # Residents leave their kept part behind whether they stay or go.
                counted = [self.kept[v][i] for v in residents[h]] + [self.part(v, i, h) for v in held[h]]
                base = sum(counted)
                pairs = [(self.part(v, i, h), x[v, h]) for v in where[h] if self.part(v, i, h)]
                empty = off.get(h) if r in m.sticky and base else None     # Retiring clears a kept load.
                room = pairs+([(-base, empty)] if empty is not None else [])
                if relax and (h, r) in m.over:
                    exceeded(room, base, self.capacity[h][i], int(m.start[h][r]*self.unit[r]), self.policy[h][i],
                             [x[v, h] for v in where[h] if m.current[v] != h and self.demand[v][i]],
                             any(m.current[v] != h and self.demand[v][i] for v in held[h]), ("capacity", h, r))
                elif relax:
                    at_most(room, self.policy[h][i]-base, ("capacity", h, r))
                else:
                    at_most(room, self.limit[h][i]-base)
                if relax and r in m.ends.get(h, {}):
                    at_most(room, int(m.ends[h][r]*self.unit[r])-base, ("end_limit", h, r))
                if not relax and r in m.brim.get(h, {}):
                    # The last VM that moves here finds the others that did or that stay.
                    old = [(c, var) for v in where[h] if m.current[v] is not None and (c := self.part(v, i, h)) for var in [x[v, h]]]
                    room = int(m.brim[h][r]*self.unit[r])-sum(self.kept[v][i] for v in residents[h])-sum(
                        self.part(v, i, h) for v in held[h] if m.current[v] is not None)
                    if any(m.current[v] not in (None, h) and self.demand[v][i] for v in held[h]):
                        at_most(old, room)
                    elif sum(c for c, _ in old) > room:
                        come = [x[v, h] for v in where[h] if m.current[v] not in (None, h) and self.demand[v][i]]
                        if come:
                            some = model.new_bool_var("")
                            for var in come:
                                model.add_implication(var, some)
                            model.add(total([var for _, var in old], [c for c, _ in old]) <= room).only_enforce_if(some)
                if cool and r in m.soft.get(h, {}):
                    room = int(m.soft[h][r]*self.unit[r])-base
                    if any(m.current[v] != h for v in held[h]):
                        at_most(pairs, room)
                    elif sum(c for c, _ in pairs) > room:
                        warm = model.new_bool_var("")
                        for v in where[h]:
                            if m.current[v] != h:
                                model.add_implication(x[v, h], warm)
                        model.add(total([var for _, var in pairs], [c for c, _ in pairs]) <= room).only_enforce_if(warm)
                if i in self.sized:
                    real[h, i] = base, pairs
                if not relax and h in met and r in m.asked_ends.get(h, {}):
                    most = int(m.asked_ends[h][r]*self.unit[r])
                    if base+sum(c for c, _ in pairs if c > 0) > most:
                        model.add(total([var for _, var in pairs], [c for c, _ in pairs])+base <= most).only_enforce_if(met[h])
                cap = self.capacity[h][i]
                if cap and i in self.goals and not relax and not m.proportional:
                    # Count each held VM exactly as it would in the wider model.
                    start = sum(ceil_div(d*self.scale, cap) for d in counted)
                    pairs = [(ceil_div(d*self.scale, cap), var) for d, var in pairs]
                    high = start+sum(c for c, _ in pairs)
                    require(high < BIG, "peak_scale is too large")
                    sure = not m.changed_only or any(self.changes(v, h) for v in held[h]) or lost[h]
                    top = max(top, high)
                    if sure and empty is None:
                        floor = max(floor, start)
                    if m.balance:       # The host cannot hold more than its limit, and each VM rounds up twice at most. weigh() counts on that.
                        shares[h, i] = min(high, ceil_div(self.limit[h][i]*self.scale, cap)+2*len(m.vms)), start, pairs, empty
                    elif pairs or not sure or empty is not None:
                        rows.append((high, start, pairs, None if sure else h, empty))
            groups = {}
            for v in where[h]:
                if m.service[v] in m.caps:
                    groups.setdefault(m.service[v], []).append((1, x[v, h]))
            used = {}
            for v in held[h]:
                if m.service[v] in m.caps:
                    used[m.service[v]] = used.get(m.service[v], 0)+1
            for s in groups.keys() | used.keys():
                if relax and (h, s) in m.over_service:
                    exceeded(groups.get(s, []), used.get(s, 0), m.caps[s], m.count[h, s], m.count[h, s],
                             [x[v, h] for v in where[h] if m.service[v] == s and m.current[v] != h],
                             any(m.service[v] == s and m.current[v] != h for v in held[h]), ("service_cap", s))
                else:
                    at_most(groups.get(s, []), m.slots(h, s)-used.get(s, 0), ("service_cap", s))

        for s, zones in m.zones.items():
            for k, zone, n in zones:
                for z in sorted(set(zone.values())):
                    if (k, z, s) in m.over_zone:
                        continue        # No option leads into it, so it cannot grow.
                    vs = m.members.get(s, ())
                    at_most([(1, x[v, h]) for v in vs for h in options[v] if zone.get(h) == z and (v, h) in x],
                            n-sum(zone.get(fixed.get(v)) == z for v in vs))

        def exclude(row):
            """Not every VM of row on its given host under the specified retirements."""
            lits = []
            if isinstance(row, _Veto):
                # The model fixes the number retired, so one difference suffices.
                lits = [off[h].negated() for h in row.retired]
                row = row.row
            for v, h in row.items():
                if v in fixed:
                    if fixed[v] != h:
                        return
                elif (v, h) not in x:
                    return
                else:
                    lits.append(x[v, h].negated())
            model.add_bool_or(lits)
        for a, b in m.apart:
            for h in (set(options[a]) & set(options[b])) - {None}:
                if m.conflict(a, b, h):
                    exclude({a: h, b: h})
        for row in [*m.forbidden, *cuts]:
            exclude(row)

        # Count each migration once. Paying a large cost on every destination
        # can overflow CP-SAT's domain check. Stays and pool removals are free.
        require(sum(m.cost.values()) < BIG, "move costs are too large")
        moved = [v for v, h in fixed.items() if h is not None and m.current[v] not in (None, h)]
        going = {}
        for v, h in m.current.items():
            if h is not None and v not in fixed:
                going[v] = model.new_bool_var("")
                model.add(going[v] + x.get((v, h), 0) + x.get((v, None), 0) == 1)
        if rounds:
            self.schedule(model, x, fixed, going, moved, rounds)
        cost = model.new_int_var(0, sum(m.cost.values()), "cost")
        model.add(cost == sum(m.cost[v] for v in moved) +
                  total(list(going.values()), [m.cost[v] for v in going]))
        if m.max_moves is not None:
            at_most([(1, var) for var in going.values()], m.max_moves-len(moved), ("max_moves",))
        for s, n in m.move_caps.items():
            at_most([(1, var) for v, var in going.items() if m.service[v] == s],
                    n-sum(m.service[v] == s for v in moved), ("max_moves_by_service", s))
        if m.retire:     # Each newly retired host loses every current resident.
            leave, gone = dict.fromkeys(m.hosts, 0), 0
            for v, h in m.current.items():
                if h in leave:
                    leave[h] += m.cost[v]
                elif h is not None:
                    gone += m.cost[v]
            model.add(cost >= gone+sum(sorted(leave.values())[:m.retire])-self.spared())
        if m.proportional:
            # Each actual scenario constrains its own exact total below.
            # The raw pre-redistribution demands need not be a scenario.
            top = max((ceil_div(self.limit[h][i]*self.scale, self.capacity[h][i])
                       for h in m.hosts for i in self.goals if self.capacity[h][i]), default=0)
        require(top < BIG, "peak_scale is too large")
        self.highest = max(floor, top)
        peak = model.new_int_var(floor, self.highest, "peak")
        touched = {}
        for high, start, pairs, h, empty in rows:
            if high > floor:
                row = model.add(total([var for _, var in pairs], [c for c, _ in pairs]) + start <= peak)
                when = [] if empty is None else [empty.negated()]
                if h is not None:
                    if h not in touched:
                        touched[h] = model.new_bool_var("")
                        for v in where[h]:
                            if self.changes(v, h):
                                model.add_implication(x[v, h], touched[h])
                            if m.current[v] == h:
                                model.add_bool_or([x[v, h], touched[h]])
                    when.append(touched[h])
                if when:
                    row.only_enforce_if(when)
        if self.m.proportional:
            require(not relax, "proportional pools cannot be relaxed")
            self.proportional(model, x, fixed, peak, until)
        if m.balance and not relax:
            peak = self.even(model, shares, real, cost)
        missed = model.new_int_var(0, sum(self.weight.values()), "unplaced")
        model.add(missed == sum(w for v, w in self.weight.items() if v in fixed and fixed[v] is None) + total(
            [x[v, None] for v in self.weight if (v, None) in x],
            [w for v, w in self.weight.items() if (v, None) in x]))
        if met:         # Then there are no optional VMs.
            missed = model.new_int_var(0, len(met), "targets")
            model.add(missed == len(met)-sum(met.values()))
        # Tight even if only the first optimization pass completes. A shared
        # service cap needs the largest excess across hosts, never their sum.
        for key, terms in excess.items():
            model.add_max_equality(slack[key][0], terms)
        self.slack = slack
        self.again = {}
        if self.failing and not relax:
            self.survive(model, x, fixed, off, until)
        return model, x, fixed, off, missed, cost, peak

    def percentile(self, model, rule, x, fixed, met):
        """At most so many time steps end above the limit, for a target only if it is met. A host that is excused may keep what it has."""
        from ortools.sat.python import cp_model
        m, h, rows = self.m, rule.host, []
        for i, base in enumerate(rule.start):
            pairs = []
            for v, options in self.options.items():
                d = rule.use(v)
                if not d or not d[i]:
                    continue
                home, on = m.current[v] == h, int(fixed[v] == h) if v in fixed else x.get((v, h), 0)
                if type(on) is int:
                    base += d[i]*(on-home)
                else:
                    base -= d[i]*home
                    pairs.append((d[i], on))
            rows.append((base, pairs))
        limits = [(rule.limit, met)]
        if m.excused(h):
            limits = [(rule.raised, None)]+limits*(met is not None and rule.raised > rule.limit)
            if met is not None and rule.raised == rule.limit:
                limits = [(rule.limit, None)]
        if rule.part:       # Fewer than `most` steps exceed `high`, at most as many exceed `low`, and the percentile is between the two.
            if len(rows) < rule.most:
                return
            tops = [base+sum(c for c, _ in pairs) for base, pairs in rows]
            require(max(tops) < BIG, "one host's total demand is too large for CP-SAT")
            # The least and the most that each of the two can be, by what may come. All loads of a step but `most` are above neither.
            least, last = sorted((base for base, _ in rows), reverse=True)+[0], sorted(tops, reverse=True)+[0]
            roof, levels = int(max(limit for limit, _ in limits)), []
            for most in rule.most, rule.most-1:
                floor = max(0, least[most])
                ceil = max(floor, last[most] if most < rule.most else min(roof, last[most]))
                if most == rule.most and floor > roof:
                    ceil = floor        # The percentile is over the limit whatever comes. The row below says so.
                level = model.new_int_var(floor, ceil, "")
                levels.append(level)
                ups, sure = [], 0
                for (base, pairs), top in zip(rows, tops):
                    if top <= floor:
                        continue
                    if base > ceil:
                        sure += 1
                        continue
                    up = model.new_bool_var("")
                    model.add(cp_model.LinearExpr.weighted_sum([var for _, var in pairs], [c for c, _ in pairs])+base <= level+(top-floor)*up)
                    ups.append(up)
                model.add(sum(ups) <= most-sure)
            low, high = levels
            model.add(low <= high)
            for limit, when in limits:
                part, limit = Fraction(rule.part), Fraction(limit)
                whole = part.denominator*limit.denominator
                row = model.add(int((1-part)*whole)*low+int(part*whole)*high <= int(limit*whole))
                if when is not None:
                    row.only_enforce_if(when)
            limits = [(int(limit), when) for limit, when in limits]      # Whatever `high` is, `low` is within the limit.
        for limit, when in limits:
            above, sure = [], 0
            for base, pairs in rows:
                high = base+sum(c for c, _ in pairs)
                if base > limit:
                    sure += 1
                elif high > limit:
                    require(high < BIG, "one host's total demand is too large for CP-SAT")
                    up = model.new_bool_var("")
                    model.add(cp_model.LinearExpr.weighted_sum([var for _, var in pairs], [c for c, _ in pairs]) <= limit-base+(high-limit)*up)
                    above.append(up)
            if len(above)+sure > rule.most:
                row = model.add(sum(above) <= rule.most-sure)
                if when is not None:
                    row.only_enforce_if(when)

    def even(self, model, shares, real, cost):
        """A variable for the balance goal, given (most, constant, pairs, retired) of the shares by host and resource,
        and (constant, pairs) of the loads that guests need.
        """
        from ortools.sat.python import cp_model
        total, terms, base, most = cp_model.LinearExpr.weighted_sum, [(self.gain, cost)], 0, self.gain*sum(self.m.cost.values())
        for w, target, of in self.aims:
            rows = {}
            for (h, i), row in shares.items():
                if i in of:
                    rows.setdefault(h, []).append(row)
            sure = {h: max((start for _, start, _, empty in rs if empty is None), default=0) for h, rs in rows.items()}
            high = {h: max(r[0] for r in rs) for h, rs in rows.items()}
            low, top = max(sure.values(), default=0), max(high.values(), default=0)
            peak = model.new_int_var(low, max(low, top), "")
            terms.append((w, peak))
            most += w*max(low, top)
            for h, rs in rows.items():
                extra, at_least = None, 0
                if target is not None and high[h] > target:
                    at_least = max(0, sure[h]-target)
                    if high[h] > sure[h] or any(e is not None for *_, e in rs):
                        extra = model.new_int_var(at_least, high[h]-target, "")
                        terms.append((w, extra))
                    else:
                        base += w*at_least
                    most += w*(high[h]-target)
                for up, start, pairs, empty in rs:
                    load = total([var for _, var in pairs], [c for c, _ in pairs])+start
                    rules = [load <= peak] if up > low else []
                    if extra is not None and up > target+at_least:
                        rules.append(load-target <= extra)
                    for rule in rules:
                        if rule is not True:
                            rule = model.add(rule)
                            if empty is not None:
                                rule.only_enforce_if(empty.negated())
        for w, sizes, roofs, full, keep, extra in self.guests:
            lost = []
            for h, n in full.items():
                if not n:
                    continue
                gone = model.new_int_var(0, n, "")
                terms.append((w, gone))
                lost.append(gone)
                most += w*n
                for i, x in sizes:      # The other n-gone guests have to fit.
                    start, pairs = real[h, i]
                    if start+x*n+sum(max(c, 0) for c, _ in pairs) <= roofs[h][i]:
                        continue
                    rule = model.add(total([var for _, var in pairs]+[gone], [c for c, _ in pairs]+[-x])+start+x*n <= roofs[h][i])
                    if self.limit[h][i] > roofs[h][i]:      # The load alone may be too much, and then none fits.
                        full_up = model.new_bool_var("")
                        rule.only_enforce_if(full_up.negated())
                        model.add(gone == n).only_enforce_if(full_up)
            if keep:
                short = model.new_int_var(0, keep, "")
                model.add(short >= sum(lost)+keep-sum(full.values()))
                terms.append((extra, short))
                most += extra*keep
        value = model.new_int_var(0, max(most, 1), "balance")
        require(most < BIG, "the weights of balance or min_gain are too fine for CP-SAT")
        model.add(value == total([var for _, var in terms], [c for c, _ in terms])+base)
        return value

    def survive(self, model, x, fixed, off, until):
        """For each host that may fail, room for the VMs that start again and for the load that others take over."""
        from ortools.sat.python import cp_model
        m, total, react = self.m, cp_model.LinearExpr.weighted_sum, self.m.failure
        where = {h: {} for h in m.hosts}        # VMs that may be here, with 1 or a variable.
        for (v, h), var in x.items():
            if h is not None:
                where[h][v] = var
        for v, h in fixed.items():
            if h is not None:
                where[h][v] = 1
        most = {h: [int(react.limits[h][r]*self.unit[r]) for r in m.resources] for h in m.hosts}
        old = {h: [0]*len(m.resources) for h in m.hosts}
        for v, h in m.current.items():
            if h in old:
                old[h] = [a+b for a, b in zip(old[h], self.kept[v])]
        sums = {}

        def carried(h, i):
            """The load here at the end as a constant plus a variable or 0, and the most it can be."""
            if (h, i) not in sums:
                known = old[h][i]+sum(self.part(v, i, h) for v, e in where[h].items() if type(e) is int)
                terms = [(c, e) for v, e in where[h].items() if type(e) is not int for c in [self.part(v, i, h)] if c]
                high = known+sum(c for c, _ in terms)
                if old[h][i] and h in off:
                    terms.append((-old[h][i], off[h]))
                var = 0
                if terms:
                    var = model.new_int_var(-old[h][i], high-known, "")
                    model.add(var == total([e for _, e in terms], [c for c, _ in terms]))
                sums[h, i] = known, var, min(high, max(known, self.limit[h][i]))
            return sums[h, i]

        def both(p, q):
            """At least the product of two amounts that are 1 or a variable."""
            if type(p) is int or type(q) is int:
                return q if type(p) is int else p
            r = model.new_bool_var("")
            model.add(r >= p+q-1)
            return r
        lasting = {}

        def need(rule, f):
            """A rule for after the failure of f. A retired host does not fail, so then it does not count."""
            if rule is True:        # Without variables, Python has decided it.
                return
            rule = model.add(rule)
            if f in off:
                rule.only_enforce_if(off[f].negated())

        def need_here(rule, h):
            """A rule for h that counts if any other host may fail."""
            if rule is True:
                return
            others, rule = self.failing-{h}, model.add(rule)
            if others <= off.keys():
                if h not in lasting:
                    lasting[h] = model.new_bool_var("")
                    for f in others:
                        model.add_implication(off[f].negated(), lasting[h])
                rule.only_enforce_if(lasting[h])
        plain = [h for h in m.hosts if any(room < limit for room, limit in zip(most[h], self.limit[h]))] if len(m.hosts) > 1 else []
        for h in plain:         # Lower limits hold whichever other host fails.
            if self.failing != {h}:
                for i, room in enumerate(most[h]):
                    known, var, high = carried(h, i)
                    if high > room:
                        need_here(known+var <= room, h)
        services = {s: [v for v in m.vms if m.service[v] == s] for s in react.takeover}
        for f in sorted(self.failing):
            hosts = [h for h in m.hosts if h != f]
            again = {h: {} for h in hosts}      # VMs that may start here, with a variable.
            for v, e in where[f].items():
                if monotonic() >= until:
                    raise TimeoutError
                if react.starts(m.service[v]):
                    goes = []
                    for h in m.reach[v]:
                        if h != f and all(d <= room for d, room in zip(self.demand[v], most[h])):
                            goes.append(model.new_bool_var(""))
                            again[h][v] = self.again[f, v, h] = goes[-1]
                            if h in off:
                                model.add_implication(goes[-1], off[h].negated())
                    if goes:
                        model.add(sum(goes) == e)
                    elif type(e) is int:
                        model.add_bool_or([])
                    else:
                        model.add(e == 0)
            # Each survivor of a service takes on 1/n of what was lost, for the n that are left.
            shares, times = {}, 1       # Host -> [(resources, [(VM lost, whether it counts)], {n: variable})]
            for s, resources in react.takeover.items():
                gone = {v: where[f][v] for v in services[s] if v in where[f]}
                if not gone:
                    continue
                vs = services[s]
                sure, may = sum(type(e) is int for e in gone.values()), sum(v in m.optional for v in vs)
                many = max(min(len(gone), m.slots(f, s)), sure) if s in m.caps else len(gone)
                counts = range(max(0, len(vs)-may-many), len(vs)-sure+1)
                if len(counts) == 1 and counts[0]:
                    left = {counts[0]: None}
                else:
                    left = {n: model.new_bool_var("") for n in counts}
                    if not left:
                        model.add_bool_or([])
                        return
                    model.add_exactly_one(left.values())
                    model.add(sum(n*var for n, var in left.items()) == sum(where[h].get(v, 0) for v in vs for h in hosts))
                    for e in gone.values() if 0 in left else ():
                        if type(e) is int:
                            model.add(left[0] == 0)
                        else:
                            model.add_implication(left[0], e.negated())
                times = lcm(times, *(n for n in left if n))
                among = [m.resources.index(r) for r in resources]
                for h in hosts:
                    if monotonic() >= until:
                        raise TimeoutError
                    pairs = [(v, both(where[h][u], e)) for u in vs if u in where[h] for v, e in gone.items() if u != v]
                    if pairs:
                        shares.setdefault(h, []).append((among, pairs, left))
            require(times*(max(map(max, most.values()), default=0)+max(sum(self.demand[v][i] for v in m.vms) for i in range(len(m.resources)))+1) *
                    (len(m.vms)+1) < BIG, "host_failure splits load in too many ways for CP-SAT")
            for h in hosts:
                if not again[h] and h not in shares:
                    continue
                for i, room in enumerate(most[h]):
                    if monotonic() >= until:
                        raise TimeoutError
                    start = [(self.demand[v][i], var) for v, var in again[h].items() if self.demand[v][i]]
                    taken, extra = [], 0        # Times the common multiple.
                    for among, pairs, left in shares.get(h, ()):
                        if i not in among:
                            continue
                        each = [(self.demand[v][i], e) for v, e in pairs if self.demand[v][i]]
                        top = sum(c for c, _ in each)
                        if not top:
                            continue
                        extra += times//min(n for n in left if n)*top
                        if len(left) == 1:
                            taken += [(times//n*c, e) for n in left for c, e in each]
                            continue
                        more = model.new_int_var(0, times*top, "")
                        for n, var in left.items():
                            if n:
                                model.add(more >= times//n*total([e for _, e in each], [c for c, _ in each])).only_enforce_if(var)
                        taken.append((1, more))
                    if not start and not taken:
                        continue
                    known, var, high = carried(h, i)
                    if times*(high+sum(c for c, _ in start))+extra <= times*room:
                        continue        # Never too much.
                    terms = [(times*c, e) for c, e in start]+taken
                    need(times*known+times*var+total([e for _, e in terms], [c for c, _ in terms]) <= times*room, f)
                here = again[h]
                for s, n in m.caps.items():
                    if any(m.service[v] == s for v in here):
                        need(sum(e for row in (where[h], here) for v, e in row.items() if m.service[v] == s) <= n, f)
                for a, b in m.apart:
                    if a in here or b in here:
                        need(sum(row[v] for row in (where[h], here) for v in (a, b) if v in row) <= 1, f)
            for s, rows in m.zones.items():
                for _, where_, n in rows:
                    for z in sorted(set(where_.values())):
                        inside = [h for h in hosts if where_.get(h) == z]
                        if any(m.service[v] == s for h in inside for v in again[h]):
                            need(sum(e for h in inside for row in (where[h], again[h]) for v, e in row.items() if m.service[v] == s) <= n, f)
        if m.no_worse:          # What was wrong before is no excuse after a failure.
            for h in m.hosts:
                if self.failing != {h}:
                    for s, n in m.caps.items():
                        need_here(sum(e for v, e in where[h].items() if m.service[v] == s) <= n, h)
                    for a, b in m.apart:
                        need_here(sum(where[h][v] for v in (a, b) if v in where[h]) <= 1, h)
            for f in self.failing if m.zones else ():
                for s, rows in m.zones.items():
                    for _, where_, n in rows:
                        for z in set(where_.values()):
                            need(sum(e for h in m.hosts if h != f and where_.get(h) == z for v, e in where[h].items() if m.service[v] == s) <= n, f)

    def schedule(self, model, x, fixed, going, moved, rounds):
        """Hold every host's load down in each round, counting its arrivals so far and all who have yet to leave."""
        m = self.m
        gone = {}       # (v, k) -> v has moved by the end of round k
        for v in [*going, *moved]:
            if m.current[v] not in self.capacity:
                continue        # These free no room, so they can wait until every other move is done.
            gone[v, 0] = 0
            for k in range(1, rounds+1):
                gone[v, k] = model.new_bool_var("")
                model.add(gone[v, k] >= gone[v, k-1])
            model.add(gone[v, rounds] == (going[v] if v in going else 1))
        movers = {v for v, _ in gone}
        homes, visits = {h: [] for h in m.hosts}, {h: [] for h in m.hosts}
        for v, h in m.current.items():
            if h in homes:
                homes[h].append(v)
        for (v, h), var in x.items():
            if h is not None and v in movers and m.current[v] != h:
                visits[h].append((v, var))
        for v in moved:
            if v in movers:
                visits[fixed[v]].append((v, 1))
        for h, here in visits.items():
            rows = [([self.demand[u][i]-self.kept[u][i] for u in homes[h]], [self.demand[v][i] for v, _ in here],
                     self.capacity[h][i]-sum(self.kept[u][i] for u in homes[h]))
                    for i, r in enumerate(m.resources) if (h, r) not in m.over]
            rows += [([int(m.service[u] == s) for u in homes[h]], [int(m.service[v] == s) for v, _ in here], n)
                     for s, n in m.caps.items() if (h, s) not in m.over_service]
            rows = [row for row in rows if any(row[1]) and sum(row[0])+sum(row[1]) > row[2]]
            if not rows:
                continue
            there = {}
            for k in range(1, rounds):      # After the last round only final loads matter.
                for v, var in here:
                    there[v, k] = model.new_bool_var("")
                    model.add(there[v, k] >= var+gone[v, k]-1)
                for old, new, room in rows:
                    model.add(sum(d*(1-gone.get((u, k-1), 0)) for d, u in zip(old, homes[h]) if d) +
                              sum(d*there[v, k] for d, (v, _) in zip(new, here) if d) <= room)
                for r, most in m.brim.get(h, {}).items():
                    i = m.resources.index(r)
                    come = [v for v, _ in here if m.current[v] is not None and self.demand[v][i]]
                    left = sum((self.demand[u][i]-self.kept[u][i])*(1-gone.get((u, k-1), 0)) for u in homes[h])
                    room = int(most*self.unit[r])-sum(self.kept[u][i] for u in homes[h])
                    for v in come:      # A host may start above this limit if no VM moves there.
                        model.add(left+sum(self.demand[u][i]*there[u, k] for u in come) <= room).only_enforce_if(there[v, k])
            for old, new, room in rows:
                model.add(sum(d*(1-gone.get((u, rounds-1), 0)) for d, u in zip(old, homes[h]) if d) +
                          sum(d*var for d, (_, var) in zip(new, here) if d) <= room)
        for s, zones in m.zones.items():
            for k, where, n in zones:
                home = m.crowd(s, where, m.current)
                for z in sorted(set(where.values())):
                    inside = {v: sum(x.get((v, h), 0) for h in where if where[h] == z) + (where.get(fixed.get(v)) == z)
                              for v in m.members.get(s, ())}
                    old = home.get(z, ())
                    new = [v for v in inside if v not in old and v in movers]
                    if not new or (k, z, s) in m.over_zone or len(old)+len(new) <= n:
                        continue
                    for r in range(1, rounds+1):
                        terms = []
                        for v in old:       # Still there, or never leaves the domain.
                            terms.append(model.new_bool_var(""))
                            model.add(terms[-1] >= inside[v])
                            model.add(terms[-1] >= 1-gone.get((v, r-1), 0))
                        for v in new:
                            terms.append(model.new_bool_var(""))
                            model.add(terms[-1] >= inside[v]+gone[v, r]-1)
                        model.add(sum(terms) <= n)

    def proportional(self, model, x, fixed, peak, until):
        """Limits and peak once survivors take load in proportion to their own, for each choice of removed VMs."""
        m, picks = self.m, []
        touched = {}
        homes = {h: [] for h in m.hosts}     # Pools rule out kept load, so residents need no base.
        for (v, h) in x:
            if h is not None:
                homes[h].append((v, x[v, h]))
        for v, h in fixed.items():
            if h is not None:
                homes[h].append((v, 1))
        for gone, tables in self.removals:
            pick = model.new_bool_var("")
            picks.append(pick)
            for v in gone:
                if v in fixed:
                    if fixed[v] is not None:
                        model.add(pick == 0)
                elif (v, None) in x:
                    model.add_implication(pick, x[v, None])
                else:
                    model.add(pick == 0)
            for way, share in tables:
                for h, here in homes.items():
                    if monotonic() >= until:
                        raise TimeoutError
                    when = [pick]
                    if m.changed_only:
                        # The same resident can change size in only one scenario.
                        # A shared flag would charge the other scenario's peak too.
                        if (way, h) not in touched:
                            flag = touched[way, h] = model.new_bool_var("")
                            for v in m.vms:
                                stays = 1 if fixed.get(v) == h else x.get((v, h), 0)
                                model.add(flag >= (1-stays if m.current[v] == h else stays))
                        flag = touched[way, h]
                        for v, var in here:
                            if share.get(v, m.demand[v]) != m.before[v]:
                                model.add(flag >= var+pick-1)
                        when.append(flag)
                    for i, r in enumerate(m.resources):
                        row = [(share.get(v, m.demand[v])[r], var) for v, var in here]
                        row = [(c, var) for c, var in row if c]
                        cap = m.capacity[h][r]
                        for most, lits, ticks in ((m.limit[h][r], [pick], False), (cap, when, True)):
                            if not row or (ticks and (not cap or i not in self.goals)):
                                continue
                            den = lcm(most.denominator, *(c.denominator for c, _ in row))
                            nums = [int(c*den)*(self.scale if ticks else 1) for c, _ in row]
                            size = int(most*den)
                            g = gcd(*nums, size) or 1
                            top = self.highest if ticks else 1
                            require((sum(nums)+size*top)//g < BIG, "a proportional split is too large for CP-SAT")
                            load = sum(n//g*var for n, (_, var) in zip(nums, row))
                            model.add(load <= size//g*(peak if ticks else 1)).only_enforce_if(lits)
        model.add_exactly_one(picks) if picks else model.add_bool_or([])

    def changes(self, v, h):
        """Whether v on h makes h a changed host."""
        return self.m.current[v] != h or self.m.demand[v] != self.m.before[v]

    def spared(self):
        """Most move cost that pool removals can avoid."""
        return sum(sum(sorted((self.m.cost[v] for v in placed), reverse=True)[:k])
                   for k, placed in self.m.pools.values())

    def rank(self, plan):
        """Use the same three objectives as CP-SAT, even on the rounded path."""
        a, m = plan["assign"], self.m
        missed = sum(w for v, w in self.weight.items() if v not in a)+len(m.unmet(a))
        cost = sum(m.cost[v] for v, h in a.items() if m.current[v] not in (None, h))
        if m.proportional:
            peak = Fraction(check(m.snapshot, plan)["peak"])*self.scale
            return missed, cost, ceil_div(peak.numerator, peak.denominator)
        selected = set(changed(m, a)) if m.changed_only else None
        loads, real = {}, {}
        for v in m.vms:
            for i in self.sized:
                for host, d in (a.get(v), self.part(v, i, a.get(v))), (m.current[v], self.kept[v][i]):
                    if host in self.capacity:
                        real[host, i] = real.get((host, i), 0)+d
            for i in self.goals:
                src = m.current[v]
                parts = [(a[v], self.part(v, i, a[v]))] if v in a else []
                if src in self.capacity and src not in plan["retired"]:
                    parts.append((src, self.kept[v][i]))
                for host, d in parts:
                    cap = self.capacity[host][i]
                    if d and cap and (selected is None or host in selected):
                        loads[host, i] = loads.get((host, i), 0) + ceil_div(d*self.scale, cap)
        if m.balance:
            return missed, self.balance(loads, cost, real), cost
        return missed, cost, max(loads.values(), default=0)

    def gaps(self, plan, receipt, status, bounds):
        """Each objective in order: the plan's value, the best any plan could reach, and whether they are proved equal.

        A bound holds for plans that do as well on every earlier objective. It
        is None if the search did not get that far.
        """
        missed, cost, last = self.rank(plan)
        rows, sure = [], True
        first = [("targets" if self.m.targets else "unplaced", missed)]*bool(self.weight or self.m.targets)
        if self.m.balance:
            # Every VM can round up once where it goes and once where it was, for the peak and for the excess.
            slack = 0 if self.exact else sum(w for w, *_ in self.aims)*(4*len(self.m.vms)+len(self.m.hosts))
            for name, value in [(k, Fraction(x)) for k, x in first]+[
                    ("balance", Fraction(receipt["balance"]["value"])), ("cost", Fraction(last))]:
                low = bounds.get(name, 0 if name in ("unplaced", "targets") else None)      # Those are never below 0.
                if status == "OPTIMAL" and (self.exact or name in ("unplaced", "targets")):
                    low = value
                elif low is not None and name == "balance":
                    low = min(value, Fraction(max(0, low-slack), self.factor))
                if not sure:
                    low = None
                sure = low is not None and low >= value
                rows.append(dict(name=name, value=str(value), at_least=None if low is None else str(low), proven=sure))
            return rows
        for name, value in first + [("cost", cost), ("peak", None)]:
            low = bounds.get(name, 0 if name in ("unplaced", "targets") else None)      # Those are never below 0.
            if name == "peak":
                value = Fraction(receipt["peak"])
                if status == "OPTIMAL" and self.exact:
                    low = value
                elif low is not None:
                    # Each VM can round up once for its load, and once for a kept share.
                    slack = 0 if self.exact else len(self.m.vms)*(1+bool(self.m.sticky))
                    if self.m.proportional and not self.exact:
                        slack = 1    # Only the host total rounds up.
                    low = min(value, Fraction(max(0, low-slack), self.scale))
            elif status == "OPTIMAL":
                low = value
            if not sure:
                low = None      # The bound assumed a better result for an earlier objective.
            sure = low is not None and low >= value
            rows.append(dict(name=name, value=str(value), at_least=None if low is None else str(low), proven=sure))
        return rows

    def better(self, incumbent, candidate):
        """A hint can be ignored, or a later solve can run out of time."""
        if incumbent and (not candidate or self.rank(incumbent) < self.rank(candidate)):
            return incumbent
        return candidate

    def passes(self, options, cuts, until, workers, hint, known=0, **shape):
        """Most placed, then least cost, then least peak. known is a proved lower bound on cost.

        Return (CP-SAT status name, plan or None, bounds).
        """
        m = self.m

        def solve(model):
            if until <= monotonic():
                return None, "UNKNOWN"
            err = model.validate()
            require(not err, err)
            solver = limited(model, until-monotonic(), workers)
            self.overruns += solver.late
            return solver, solver.status

        def plan(solver, x, fixed, off):
            assign = dict(fixed)
            assign.update({v: h for (v, h), var in x.items() if solver.value(var)})
            result = dict(assign={v: h for v, h in assign.items() if h is not None},
                          retired=[h for h in off if solver.value(off[h])])
            if self.again:
                self.homes[_same(result)] = {f: {v: h for (g, v, h), var in self.again.items() if g == f and solver.value(var)}
                                             for f in self.failing}
            if m.pools:
                result["removed"] = sorted(v for v in m.removable if assign[v] is None)
            return result

        def lower(solver, status, objective):
            # All objectives minimize one integer variable with no offset or
            # scaling. best_objective_bound is a float and may round *up*.
            if status == "OPTIMAL":
                return solver.value(objective)
            return max(0, solver.lower)

        try:
            model, x, fixed, off, missed, cost, peak = self.build(options, cuts, until=until, **shape)
        except TimeoutError:
            return "UNKNOWN", None, {}
        goals = [("targets" if m.targets else "unplaced", missed)]*bool(self.weight or m.targets) + (
            [("balance", peak), ("cost", cost)] if self.m.balance else [("cost", cost), ("peak", peak)])
        model.add(cost >= known)
        best, bounds, proved = None, {}, True
        for goal, value in goals:
            model.clear_hints()
            for (v, h), var in x.items():
                if hint["assign"].get(v) in options[v]:
                    model.add_hint(var, h == hint["assign"].get(v))
            for h, var in off.items() if "retired" in hint else ():
                model.add_hint(var, h in hint["retired"])
            model.minimize(value)
            solver, status = solve(model)
            if status not in ("OPTIMAL", "FEASIBLE"):
                if best is None:
                    return status, None, {}
                return "FEASIBLE", best, bounds
            best = hint = self.better(best, plan(solver, x, fixed, off))
            if proved:
                bounds[goal] = lower(solver, status, value)
                if goal == "cost":
                    bounds[goal] = max(bounds[goal], known)
            proved = proved and status == "OPTIMAL"
            if solver.late:     # The solver still reads the model.
                break
            model.add(value <= solver.value(value))
        return ("OPTIMAL" if proved else "FEASIBLE"), best, bounds

    def any_plan(self, until, workers, cuts=(), everyone=False):
        """Any plan at all, or proof that there is none, as (CP-SAT status name, plan or None).

        With everyone, the plan has to place every optional VM.
        """
        m = self.m
        hurt = self.repairs()[0] | self.sore | set(self.roomy()[:8+2*m.retire])
        frees = [lambda v: not self.voluntary(v), lambda v: not self.voluntary(v) or m.current[v] in hurt, None]
        if self.partners():
            frees[1:1] = [lambda v: not self.voluntary(v) or m.current[v] in hurt and v not in self.partners()]
        for free in frees:
            options = self.narrow(free) if free else self.options
            left = until-monotonic()
            if left <= 0:
                break
            if options is None:
                continue        # This is the full problem.
            limit = left/3 if free else left
            if everyone:
                options = {v: [h for h in hs if h is not None or v not in m.optional] for v, hs in options.items()}
            try:
                model, x, fixed, off, *_ = self.build(options, cuts, until=monotonic()+limit)
            except TimeoutError:
                continue
            for (v, h), var in x.items():
                if m.current[v] in options[v]:
                    model.add_hint(var, h == m.current[v])
            solver = limited(model, min(limit, until-monotonic()), workers, first=True)
            self.overruns += solver.late
            status = solver.status
            if status in ("OPTIMAL", "FEASIBLE"):
                assign = fixed | {v: h for (v, h), var in x.items() if solver.value(var)}
                plan = dict(assign={v: h for v, h in assign.items() if h is not None},
                            retired=[h for h in off if solver.value(off[h])])
                if m.pools:
                    plan["removed"] = sorted(v for v in m.removable if assign[v] is None)
                return status, plan
            if status == "INFEASIBLE" and not free:
                return status, None
        return "UNKNOWN", None

    def narrow(self, free):
        """Options that let only some VMs leave a host they could stay on, or None if that is every VM."""
        m = self.m
        options = {v: self.options[v] if free(v) else [m.current[v]]+[None]*(v in m.removable) for v in m.vms}
        return None if all(len(options[v]) == len(self.options[v]) for v in m.vms) else options

    def run(self, cuts, deadline, workers, hint=None, usable=None, improve=False):
        """Return (CP-SAT status name, plan or None, bounds). hint is a plan to start from.

        usable judges the plans of the narrower searches, which move fewer VMs.
        If it returns False it has added to cuts, and the plan is only a hint.
        With improve, hint is a usable plan that a narrow search has little chance to beat.
        """
        if self.m.balance:
            return self.run_balance(cuts, deadline, workers, hint, usable, improve)
        m = self.m
        # First keep every VM that can stay. If that also places every optional
        # VM, it has the least possible move cost, and only new or displaced VMs
        # and members of shrinking pools are variables.
        hurt, known = self.repairs()
        start = hint or dict(assign=m.current)
        local = near = None

        def attempt(free, until):
            nonlocal local, near
            options = self.narrow(free)
            if options is None:
                return None     # This is the full problem.
            status, best, bounds = self.passes(options, cuts, until, workers, near or start, known)
            near = self.better(near, best)
            if best and usable and not usable(best):
                return "UNKNOWN", None, {}
            local = self.better(local, best)
            return status, best, bounds

        def half():
            now = monotonic()
            return now+(deadline-now)/2
        if improve:
            # Give the VMs that move in this plan every choice, and let the others stay.
            attempt(lambda v: not self.voluntary(v) or hint["assign"].get(v) != m.current[v], half())
        else:
            answer = attempt(lambda v: not self.voluntary(v), half())
            if answer and answer[1] and not self.rank(answer[1])[0] and self.rank(answer[1])[1] == self.settled():
                return answer
            if answer and answer[0] == "INFEASIBLE":
                # Some VM that could stay has to move, on top of every unavoidable move.
                known = max(known, self.settled()+min(m.cost[v] for v in m.vms if self.voluntary(v)))
            # Next move only VMs on hosts that start over a limit, or on the hosts
            # with the most room, where one departure helps most.
            hurt = hurt | self.sore | set(self.roomy()[:8+2*m.retire])
            if self.weight and hint is None:
                # Placing everyone is often easy to decide, and then only the cost is left to improve.
                now = monotonic()
                _, full = self.any_plan(now+(deadline-now)/4, workers, cuts, True)
                if full:
                    near = self.better(near, full)
                    if not usable or usable(full):
                        local = self.better(local, full)
            goes = {v for v, h in near["assign"].items() if h != m.current[v]} if near else ()
            for keep in filter(None, (self.partners(), {None})):
                attempt(lambda v: not self.voluntary(v) or (m.current[v] in hurt or v in goes) and v not in keep, half())
        status, best, bounds = self.passes(self.options, cuts, deadline, workers, near or start, known)
        if self.better(local, best) is not best:
            # A restricted search proves nothing about other plans, except through known.
            return "FEASIBLE", local, bounds or dict(cost=known)
        return status, best, bounds

    def run_balance(self, cuts, deadline, workers, hint, usable, improve):
        """run() for the balance goal: free the VMs of the fullest and emptiest hosts first, and later of others too."""
        m, near, local = self.m, hint, None
        plan = hint or dict(assign={v: h for v, h in m.current.items() if h in self.capacity}, retired=[])
        for k in (4, 6, 10) if improve else (2, 4, 8):
            now = monotonic()
            a = (near or plan)["assign"]
            down = Descent(self, dict(assign={v: h for v, h in a.items() if h in self.capacity}, retired=(near or plan)["retired"]),
                           self.limit, set())
            free = set(m.unmet({}))
            for _, _, of in self.aims:
                order = sorted(down.hosts, key=lambda h: (-max(down.share[h][i] for i in of), h))
                free |= {*order[:k], *order[-k:]}
            for _, sizes, roofs, *_ in self.guests:      # Hosts that run out of one resource long before another.
                def lopsided(h):
                    left = [(roofs[h][i]-down.load[h][i])/x for i, x in sizes]
                    return min(left)-max(left), h
                order = sorted(down.hosts, key=lopsided)
                free |= {*order[:2*k]}
            if improve:
                free = set(self.rng.sample(sorted(free), min(k, len(free)))) | set(order[:2]) | set(
                    self.rng.sample(down.hosts, min(k//2, len(down.hosts))))
            options = self.narrow(lambda v: not self.voluntary(v) or a.get(v) in free or a.get(v) != m.current[v])
            if options is None:
                break       # This is the full problem.
            _, best, _ = self.passes(options, cuts, now+(deadline-now)/4, workers, near or plan)
            near = self.better(near, best)
            if best and usable and not usable(best):
                return "UNKNOWN", None, {}
            local = self.better(local, best)
        status, best, bounds = self.passes(self.options, cuts, deadline, workers, near or plan)
        if self.better(local, best) is not best:
            return "FEASIBLE", local, bounds
        return status, best, bounds

    def rooms(self, plan):
        """What each host can hold at the end of a plan with this layout, or None if some host may not fail."""
        m = self.m
        room = {h: list(self.limit[h]) for h in m.hosts if h not in plan["retired"]}
        if m.failure:       # Keep free what others may have to take over. Those VMs do not move here.
            end = Aftermath(m, plan["assign"], plan["retired"])
            for f in m.failure.hosts:
                if f in plan["retired"]:
                    continue
                try:
                    extra = end.loads(f)
                except ValueError:
                    return None
                for h, row in extra.items():
                    for i, r in enumerate(m.resources):
                        if row[r] != end.load[h][r]:
                            room[h][i] = min(room[h][i], int((m.failure.limits[h][r]-row[r]+end.load[h][r])*self.unit[r]))
            for h in room:     # The lower limits hold whichever other host fails.
                if set(m.failure.hosts)-{h, *plan["retired"]}:
                    room[h] = [min(x, int(m.failure.limits[h][r]*self.unit[r])) for x, r in zip(room[h], m.resources)]
        return room

    def partners(self):
        """VMs that others can take over from. The model is much smaller if they stay, and others can make room."""
        return {v for v in self.m.vms if self.m.failure and self.m.service[v] in self.m.failure.takeover}

    def squeeze(self, plan, v, until, most=3, luck=None, least=0):
        """Plans that also place v after up to `most` more moves by VMs that this plan does not move, fewest first.

        Directly tries VMs to send away from a host that v could use, and from the hosts that
        those go to. luck varies which come first, and least asks for more moves than may be needed. What this ignores, such as the order of moves, the caller has to check.
        """
        m, a = self.m, plan["assign"]
        size = range(len(m.resources))
        hosts = [h for h in m.hosts if h not in plan["retired"]]
        load = {h: [0]*len(size) for h in hosts}
        for u, h in m.current.items():
            if h in load:
                load[h] = [x+y for x, y in zip(load[h], self.kept[u])]
        on, stays = {h: set() for h in hosts}, self.partners()
        for u, h in a.items():
            on[h].add(u)
            load[h] = [x+self.part(u, i, h) for i, x in enumerate(load[h])]
        room = self.rooms(plan)
        if room is None:
            return
        brim = {h: [min(x, int(m.brim.get(h, {}).get(r, m.capacity[h][r])*self.unit[r])) for x, r in zip(room[h], m.resources)] for h in hosts}
        near = {}
        for x, y in m.apart:
            near.setdefault(x, set()).add(y)
            near.setdefault(y, set()).add(x)
        free = {u for u, h in a.items() if h == m.current[u] and self.voluntary(u) and u not in stays}
        mix = Random(repr(sorted(luck.items()))) if luck else None

        def fits(u, h):
            s = m.service[u]
            top = room[h] if m.current[u] is None else brim[h]
            return (all(x+y <= z or not y for x, y, z in zip(load[h], self.demand[u], top)) and
                    (s not in m.caps or sum(m.service[w] == s for w in on[h]) < m.caps[s]) and not near.get(u, set()) & on[h])

        def shift(u, src, dst, sign=1):
            if src:
                load[src] = [x-sign*self.part(u, i, src) for i, x in enumerate(load[src])]
                (on[src].remove if sign > 0 else on[src].add)(u)
            load[dst] = [x+sign*y for x, y in zip(load[dst], self.demand[u])]
            (on[dst].add if sign > 0 else on[dst].remove)(u)

        def place(u, h, left, busy):
            """Ways to bring u to h with up to `left` other moves, as lists of (VM, host). They are in effect while this waits."""
            if monotonic() >= until:
                return
            if fits(u, h):
                yield []
                return
            if not left:
                return
            short = [i for i in size if self.demand[u][i] and load[h][i]+self.demand[u][i] > room[h][i]]
            leave = [w for w in on[h] & free if w not in busy and (not short or any(self.demand[w][i] for i in short))]
            # First those whose departure alone is enough, the smallest of them first.
            enough = {w: all(load[h][i]+self.demand[u][i]-self.part(w, i, h) <= room[h][i] for i in short) for w in leave}
            leave.sort(key=lambda w: (not enough[w], m.cost[w], sum(self.demand[w][i] for i in short)*(1 if enough[w] else -1), w))
            if mix:
                leave.sort(key=lambda w: (not enough[w], m.cost[w], mix.random()))
            for w in leave:
                if monotonic() >= until:
                    return
                if left == 1 and not enough[w]:
                    continue
                goals = sorted((g for g in self.fits[w] if g != h and g in load),
                               key=lambda g: (not fits(w, g), max((load[g][i]/room[g][i] if room[g][i] > 0 else 1 for i in short), default=0), g))
                for g in goals:
                    for before in place(w, g, left-1, busy | {w}):
                        shift(w, h, g)
                        for rest in place(u, h, left-1-len(before), busy | {w} | {x for x, _ in before}):
                            yield [*before, (w, g), *rest]
                        shift(w, h, g, -1)
        for n in [*range(least, most+1), *range(least)]:
            for h in self.fits[v]:
                for moves in place(v, h, n, {v}) if h in load else ():
                    if len(moves) == n:
                        yield dict(assign=a | dict(moves) | {v: h}, retired=list(plan["retired"]))

    def settled(self):
        """Move cost that no plan can avoid, whatever else it does."""
        forced = [v for v in self.m.vms if self.m.current[v] is not None and self.m.current[v] not in self.fits[v]]
        return sum(self.m.cost[v] for v in forced) if not any(v in self.m.removable for v in forced) else 0

    def roomy(self):
        """Hosts by how full their fullest resource is at the start, emptiest first."""
        load = {h: [0]*len(self.m.resources) for h in self.m.hosts}
        for v, h in self.m.current.items():
            if h in load:
                load[h] = [a+b for a, b in zip(load[h], self.demand[v])]
        return sorted(load, key=lambda h: (max((Fraction(a, c) for a, c in zip(load[h], self.capacity[h])
                                                if c), default=0), h))

    def repairs(self):
        """Hosts whose residents cannot all stay, and a lower bound on the total move cost. Targets that are not met yet count as such hosts, but not for the bound."""
        m, bound = self.m, 0
        hurt = set(m.unmet({})) | {x.host for x in m.rules if not m.excused(x.host) and x.broken(x.start)}
        homes = {h: [] for h in m.hosts}
        for v, h in m.current.items():
            if h is None:
                continue
            if h in self.fits[v]:
                homes[h].append(v)
            else:
                bound += m.cost[v]
        for h, vs in homes.items():
            least = 0
            for s in {m.service[v] for v in vs} & m.caps.keys():     # Services do not overlap.
                costs = sorted(m.cost[v] for v in vs if m.service[v] == s)
                extra = max(0, len(costs)-m.slots(h, s))
                if extra:
                    hurt.add(h)
                    least += sum(costs[:extra])
            for i, limit in enumerate(self.limit[h]):
                excess = sum(self.demand[v][i] for v in vs)-limit
                if excess > 0:
                    hurt.add(h)
                    extra = 0
                    for d in sorted((self.demand[v][i] for v in vs), reverse=True):
                        if excess <= 0:
                            break
                        excess -= d
                        extra += 1
                    least = max(least, sum(sorted(m.cost[v] for v in vs)[:extra]))
            bound += least
        if m.retire:     # The cheapest hosts to empty, plus VMs already on offline hosts.
            leave = dict.fromkeys(m.hosts, 0)
            gone = 0
            for v, h in m.current.items():
                if h in leave:
                    leave[h] += m.cost[v]
                elif h is not None:
                    gone += m.cost[v]
            bound = max(bound, gone+sum(sorted(leave.values())[:m.retire]))
        bound = max(0, bound-self.spared())
        for a, b in m.apart:
            h = m.current[a]
            if h in homes and h == m.current[b] and m.conflict(a, b, h):
                hurt.add(h)
        for s, zones in m.zones.items():
            for k, where, n in zones:
                for z, vs in m.crowd(s, where, m.current).items():
                    if len(vs) > n and (k, z, s) not in m.over_zone:
                        hurt.update(m.current[v] for v in vs)
        return hurt, bound


@explained
def propose(snapshot, seconds=5, *, workers=1, peak_scale=None, executable=False, accept=None, extra_moves=0, _cuts=(), _start=None, _brief=False):
    """Least move cost first, then least peak. Every returned plan passes check().

    _start is a plan to begin with. _brief leaves host failures out of the receipt. accept(plan, receipt) can veto a plan by returning False, or by returning
    the part of its assignment that is wrong as {VM: host}, which rules out more.
    Soft limits and callbacks imply executable except for final-only pool checks.
    False tries alternate orders within a bounded search before changing plans.
    extra_moves allows temporary stops at other hosts that add up to that many
    moves, for layouts that fit but have no direct order. It implies executable.
    Such a layout is used only if it places more or costs less in total.
    """
    require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, "bad seconds")
    require(type(workers) is int and workers > 0, "bad workers")
    require(peak_scale is None or (type(peak_scale) is int and peak_scale > 0), "bad peak_scale")
    require(accept is None or callable(accept), "accept must be callable")
    require(type(extra_moves) is int and extra_moves >= 0, "bad extra_moves")
    entered = monotonic()
    finish = entered + seconds
    deadline = finish - seconds/4*bool(extra_moves)
    m, whole = Model(snapshot), snapshot
    # Until there is a plan, only the search and secure() look at failures.
    snapshot = {k: x for k, x in snapshot.items() if k != "host_failure"}
    executable = executable or extra_moves > 0 or bool(m.soft or m.brim) or (accept is not None and not m.pools)
    require(not (executable and m.pools), "neither executable nor soft_limits nor arrival_limits supports pools")
    result = dict(status="unknown", snapshot_sha256=digest(whole))
    cert = shortage(snapshot)
    if cert:
        return dict(result, status="infeasible", shortage=cert, reason=shortfall(cert))
    fast, takers, still = standstill(whole, m) if not _start else (None, {}, None)
    if still and executable:
        # A better layout may exist, for which a swap in one step or more room on the way would help.
        part = {k: x for k, x in whole.items() if k != "arrival_limits"}
        other = propose(part, min(3, seconds/20), workers=workers, _brief=True).get("plan") if not m.soft and "plan" in still else None
        if other and any(h != m.current[v] for v, h in other["assign"].items()):
            still["fits_without_order"] = dict(assign=other["assign"], retired=[], unplaced=[], **where_stuck(m, other))
        return still
    result.update(takers)
    can_stay = (seconds > 0 and bool(m.optional or m.balance or m.targets) and not m.retire and not m.pools and
                all(h is not None or v in m.optional for v, h in m.current.items()))
    if monotonic() >= deadline and not can_stay and _start is None:
        return result
    search = Search(m, peak_scale)
    result.update(peak_scale=search.scale, peak_exact=search.exact)
    cuts, count = list(_cuts), dict(order=0, accept=0, timeouts=0, failure=0)
    best = hint = None      # The best usable plan so far, and where the next search starts.
    safe = {}               # Where VMs start again after each failure, or None, by plan.
    begun, ordering, spent = monotonic(), 0, dict(failures=0)
    grace = min(0.25, seconds/20)       # A layout found at the last moment still gets a short order search.
    lost = None             # The best plan that fits but for which no order was found.
    stuck = []              # All of them.

    def evaluate(plan):
        verdict = accept(deepcopy(plan), check(snapshot, plan))
        if type(verdict) is dict:
            require(verdict and all(v in m.current and plan["assign"].get(v) == h for v, h in verdict.items()),
                    "accept must return part of the plan's assignment")
            return dict(verdict)
        require(type(verdict) is bool, "accept must return True, False or part of the plan's assignment")
        return verdict

    def secure(plan):
        """Whether any one host may fail once the plan is done. If not, rule the plan out."""
        if not m.failure:
            return True
        key = _same(plan)
        if key in safe:
            return safe[key] is not None
        homes, found, bad = search.homes.pop(key, {}), {}, set()
        began = monotonic()
        end = Aftermath(m, plan["assign"], plan["retired"])
        for f in m.failure.hosts:
            if f in plan["retired"]:
                continue
            for home in ([homes[f]] if f in homes else [])+[None]:
                try:
                    found[f] = end.fail(f, home)
                    break
                except NoRoom as e:
                    if e.sure:
                        continue
                    now = monotonic()
                    status, done = Search(Model(after(m, plan["assign"], plan["retired"], f)), 1).any_plan(
                        now+max((deadline-now)/8, grace), workers)
                    count["timeouts"] += status == "UNKNOWN"
                    if not done:
                        continue
                except ValueError:
                    continue
                found[f] = {v: done["assign"][v] for v, h in plan["assign"].items() if h == f and v in done["assign"]}
                break
            else:
                bad.add(f)
        safe[key] = None if bad else found
        spent["failures"] += monotonic()-began
        if bad:
            count["failure"] += 1
            search.failing |= bad
            cuts.append({v: plan["assign"].get(v) for v in m.vms} if not m.retire else
                        _Veto({v: plan["assign"].get(v) for v in m.vms}, tuple(plan["retired"])))
        return not bad

    def salvage(plan):
        """Keep the part of a plan that can be carried out, if that beats the best plan so far."""
        nonlocal best
        if m.retire or not m.optional:
            return
        now = monotonic()
        part = _reachable(m, plan, search.weight, now+max((deadline-now)/16, grace))
        try:
            if part is None or _excluded(part, cuts) or not check(snapshot, part) or not secure(part):
                return
        except ValueError:
            return
        if best and search.rank(best) <= search.rank(part):
            return
        if accept is None or evaluate(part) is True:
            best = part

    def trim(plan, share=8):
        """Look for a cheaper plan that makes only some of these moves. Few choices are left, so this is quick."""
        nonlocal best
        a, now = plan["assign"], monotonic()
        moved = {v for v, h in m.current.items() if h in search.fits[v] and a.get(v) not in (None, h)}
        if len(moved) < 3 or m.pools:
            return
        options = {v: [m.current[v], a[v]] if v in moved else [a.get(v)] for v in m.vms}
        _, less, _ = search.passes(options, cuts, now+(deadline-now)/share, workers, plan)
        if less and search.rank(less) < search.rank(plan) and usable(less):
            best = search.better(best, less)

    def usable(plan, known=None):
        """Add steps if needed, or these if they work. Otherwise rule out what is wrong with the plan."""
        nonlocal ordering, lost
        if best and all(plan.get(k) == best.get(k) for k in ("assign", "retired", "removed")):
            plan.update(best)
            return True     # Passed before.
        if not secure(plan):
            return False
        if executable and known is not None:
            try:
                check(snapshot, plan | dict(steps=known))
                plan["steps"] = known
            except ValueError:
                pass
        if executable and (known is None or "steps" not in plan):
            now = monotonic()
            try:
                # Another layout is usually a better use of time than a long search for one order.
                steps, cut = _order(snapshot, plan, until=now+max((deadline-now)/8, grace))
            except TimeoutError:
                # New VMs can always be placed last, so only placed VMs decide the
                # order. A soft limit can depend on the new ones too.
                steps, cut = None, {v: plan["assign"].get(v) for v in m.vms if m.soft or m.current[v] is not None}
                count["timeouts"] += 1
            if steps is None:
                count["order"] += 1
                cuts.append(cut)
                stuck.append({k: x for k, x in plan.items() if k != "steps"})
                if lost is None or search.rank(plan) < search.rank(lost):
                    lost = {k: x for k, x in plan.items() if k != "steps"}
                salvage(plan)
            ordering += monotonic()-now
            if steps is None:
                return False
            plan["steps"] = steps
        if accept is not None:
            verdict = evaluate(plan)
            if verdict is False and executable:
                now = monotonic()
                orders = _alternate_orders(m, plan, now+(deadline-now)/8)
                while verdict is False:
                    try:
                        steps = next(orders, None)
                    except TimeoutError:
                        count["timeouts"] += 1
                        break
                    if steps is None:
                        break
                    plan["steps"] = steps
                    verdict = evaluate(plan)
            if verdict is not True:
                count["accept"] += 1
                cuts.append(verdict if type(verdict) is dict else _Veto(
                    {v: plan["assign"].get(v) for v in m.vms}, tuple(plan["retired"])))
                return False
        return True

    def easier(free=lambda v: False, share=4, **shape):
        """Keep the best usable plan from a narrower search, in case time runs out."""
        nonlocal best
        until = monotonic()+(deadline-monotonic())/share
        options = search.narrow(lambda v: not search.voluntary(v) or free(v)) or search.options
        while monotonic() < until:
            _, plan, _ = search.passes(options, cuts, until, workers, best or dict(assign=m.current), **shape)
            if plan is None or best and search.rank(best) <= search.rank(plan):
                return
            if usable(plan):
                best = search.better(best, plan)
                return

    held, again, first_try, climbed = set(), 8, True, None
    # The fullest layouts often have no order. Then most of the time belongs to searches that
    # place as many VMs as an order allows, and not to more of those layouts.
    patient = executable and bool(search.weight) and not m.soft

    def fill(share=3):
        """Add optional VMs one at a time, each with a few moves at most, in many different orders. Needs no solver."""
        nonlocal best
        if m.pools or m.soft:
            return
        until, rng, first = monotonic()+(deadline-monotonic())/share, Random(0), best
        failed, idle = Counter(), 0
        while monotonic() < until and idle < 20:
            plan, luck = first, {v: rng.random() for v in search.weight}
            # At first the smallest, and later those that were hard to place.
            missing = sorted((v for v in search.weight if v not in plan["assign"]), key=lambda v: (
                -search.weight[v], -failed[v]*luck[v] if failed else 0, max(m.demand[v].values()) if not failed else luck[v], v))
            for v in missing:
                stop, tries = min(until, monotonic()+min(1, (until-monotonic())/4)), 0
                for other in search.squeeze(plan, v, stop, luck=luck if failed else None, least=rng.choice([0, 0, 1, 2, 3]) if failed else 0):
                    tries += 1
                    if not _excluded(other, cuts):
                        try:
                            check(snapshot, other)
                        except ValueError:
                            pass
                        else:
                            if usable(other):
                                plan = other
                                break
                    if tries >= 10 or monotonic() >= stop:
                        break
                if v not in plan["assign"]:
                    failed[v] += 1
            idle += 1
            if search.rank(plan) < search.rank(best):
                best, idle = plan, 0
            if not search.rank(best)[0] or not failed:
                break
        trim(best)

    def climb(share=2):
        """Add optional VMs to the best plan one at a time, and keep every one that works.

        At first only VMs on hosts that the new one could use may move, then those on the
        emptiest hosts too, then all. The first models are small whatever the size of the fleet.
        """
        nonlocal best
        until = monotonic()+(deadline-monotonic())/share
        roomy = search.roomy()
        for near in 3, 8, None:
            tried = set()
            while monotonic() < until:
                missing = sorted((v for v in search.weight if v not in best["assign"] and v not in tried),
                                 key=lambda v: (-search.weight[v], max(m.demand[v].values()), v))
                if not missing:
                    break
                v = missing[0]
                tried.add(v)
                aims = search.fits[v]
                if near:
                    aims = {h for h in roomy if h in aims}
                    aims = set([h for h in roomy if h in aims][:near]) | set(roomy[:near] if near > 3 else ())
                shapes = [{}, {}, dict(rounds=2)] if near else [dict(rounds=2), dict(rounds=4), {}, {}]
                stop = monotonic()+(until-monotonic())/min(len(missing)+1, 4)
                a = best["assign"]
                options = {}
                for u, hs in search.options.items():
                    if u in m.optional:
                        options[u] = search.fits[u] if u == v or u in a else [None]
                    else:
                        free = not near or a[u] in aims or a[u] not in (m.current[u], None)
                        options[u] = hs if free else [a[u]]
                for shape in shapes:
                    now = monotonic()
                    if not options[v] or now >= stop:
                        break
                    status, plan, _ = search.passes(options, cuts, now+(stop-now)/2, workers, best, **shape)
                    if plan and usable(plan):
                        best = search.better(best, plan)
                        trim(best)
                        tried.clear()
                        break
                    if status == "INFEASIBLE" and not shape:
                        break

    def ease(share):
        """Even out the best plan by direct moves and exchanges, towards one level after another. Needs no solver."""
        nonlocal best
        until = monotonic()+(deadline-monotonic())/share
        idle, lap = 0, 0
        cuts_ = (.02, .05, .1, .2, .35, .5)
        while monotonic() < until and idle < 2*len(cuts_):
            room = search.rooms(best)
            if room is None:
                return
            stays = search.partners() | {v for v in best["assign"] if not search.voluntary(v) and m.current[v] == best["assign"][v]}
            down = Descent(search, best, room, stays)
            down.run(cuts_[lap % len(cuts_)], until, search.rng)
            lap, idle = lap+1, idle+1
            plan = dict(assign=dict(down.at), retired=list(best["retired"]))
            if search.rank(plan) >= search.rank(best) or _excluded(plan, cuts):
                continue
            gone = [v for v in plan["assign"] if plan["assign"][v] != best["assign"][v]]
            for _ in range(4):      # If it has no order, half of the moves may.
                try:
                    check(snapshot, plan)
                    good = search.rank(plan) < search.rank(best) and usable(plan)
                except ValueError:
                    good = False
                if good:
                    best, idle = plan, 0
                    break
                gone = search.rng.sample(gone, len(gone)//2)
                if not gone:
                    break
                plan = dict(assign=best["assign"] | {v: down.at[v] for v in gone}, retired=list(best["retired"]))
        trim(best)

    def meet(share):
        """Meet more targets, or the same with fewer moves, by models of one of them and a few other hosts at a time."""
        nonlocal best
        until, room, tried = monotonic()+(deadline-monotonic())/share, search.roomy(), Counter()
        while monotonic() < until and max(tried.values(), default=0) < 12:
            a = best["assign"]
            missed = m.unmet(a)
            moved = {h for v, h in a.items() if h != m.current[v]} | {m.current[v] for v, h in a.items() if h != m.current[v]}
            # Those that are still missed get most of the time.
            some = missed if missed and search.rng.random() < .75 else sorted(moved & set(m.targets)) or missed
            if not some:
                return
            h = min(some, key=lambda h: (tried[h], search.rng.random()))
            tried[h] += 1
            size = min(3+tried[h], 9)
            near = [x for x in room if x != h and x not in missed]
            group = {h, *near[:size//2]} if tried[h] == 1 else {h}
            linked = sorted({x for v, x in a.items() if m.current[v] == h and x != h} | {m.current[v] for v, x in a.items() if x == h and m.current[v] != h})
            group |= set(search.rng.sample(linked, min(len(linked), 2)))
            group |= set(search.rng.sample([x for x in near if x not in group], max(0, min(size-len(group), len(near)-len(group)))))
            options = {v: [x for x in hs if x in group or x == m.current[v]] if a.get(v) in group else [a[v]] for v, hs in search.options.items()}
            began = monotonic()
            _, plan, _ = search.passes(options, cuts, min(until, began+max((until-began)/6, .5)), workers, best)
            if plan and search.rank(plan) < search.rank(best) and usable(plan):
                best = search.better(best, plan)
                tried.clear()
                trim(best)

    def rise():
        """Climb, unless nothing has changed since the last time."""
        nonlocal climbed
        if patient and best and search.rank(best)[0] not in (0, climbed):
            climb()
            climbed = search.rank(best)[0]

    if _start is not None or can_stay and (patient or m.balance or m.targets):
        begin = {k: _start[k] for k in ("assign", "retired", "steps") if k in _start} if _start else dict(
            assign={v: h for v, h in m.current.items() if h is not None}, retired=[])
        # A few of the best quick plans, as host failures or accept may rule some out.
        first = quick(m, monotonic()+(deadline-monotonic())/6, q=fast) if m.balance and not _start else []
        if m.targets and not _start:
            helper = fast or Quick(m)
            found = list(helper.relieved(monotonic()+(deadline-monotonic())/3)) if helper.ok else []
            first = sorted(((0, x) for x in found), key=lambda x: search.rank(x[1]))+first
        for begin in [*(plan for _, plan in first[:8]), begin]:
            steps = begin.pop("steps", None)
            try:
                check(snapshot, begin)
            except ValueError:
                continue
            if _excluded(begin, cuts) or not usable(begin, steps):
                continue
            if best is None or search.rank(begin) < search.rank(best):
                best = begin
            if not first or begin is not best or search.rank(begin)[0] == 0:
                break
        if best:
            if patient:
                fill(4)
                climb(3)
            if m.targets:
                trim(best)
                meet(2)
                hint = {k: v for k, v in best.items() if k != "steps"}
            if m.balance:
                ease(3)
                hint = {k: v for k, v in best.items() if k != "steps"}
    if m.soft:      # Final loads within every soft limit usually have an order.
        easier(lambda v: True, cool=True, share=2)
    bounds = {}

    def early(plan):
        """Judge a plan while the search goes on, so that one with an order is at hand if time runs out."""
        nonlocal best
        if best and search.rank(best) <= search.rank(plan):
            return True
        if not usable(plan):
            return False
        best = plan
        trim(plan)
        return True
    improve = False
    while True:
        # Hold some time back, in case the best layout has no order.
        now = monotonic()
        short = (executable or m.failure) and deadline-now > seconds/8
        until = now+(deadline-now)*(.25 if patient and first_try else .75) if short else max(now, deadline-seconds/16) if executable else deadline
        first_try = False
        status, plan, new = search.run(cuts, until, workers, hint, early if executable else None, improve)
        for k in bounds.keys() & new.keys() & {"unplaced", "targets"}:      # Ruling out plans can only raise it.
            new[k] = max(new[k], bounds[k])
        bounds = new or bounds
        if plan is None and not (short and status == "UNKNOWN"):
            break
        if plan is None:
            rise()
            continue
        if usable(plan):
            if status == "OPTIMAL":
                break
            best = search.better(best, plan)
            if executable:
                trim(best, 8 if short else 1)
            if not short:
                break
            hint, improve = {k: v for k, v in best.items() if k != "steps"}, True
            continue
        improve = False
        conflict = cuts[-1]
        hint = {k: v for k, v in plan.items() if k != "steps"}
        first = not held
        if isinstance(conflict, _Veto):
            conflict = conflict.row
        held |= {v for v, h in conflict.items() if m.current[v] not in (None, h)}
        if first:       # Existing VMs stay if they can. New VMs only add load, so an order is likely.
            easier()
            if not m.soft:
                easier(lambda v: True, share=2, rounds=2)
                easier(lambda v: True, share=2, rounds=4)
        # Then keep only the VMs that blocked each other where they are.
        easier(lambda v: v not in held)
        rise()
        if patient and count["order"] >= again:
            again *= 4
            easier(lambda v: True, share=2, rounds=6)
    if can_stay and not plan and not best and (status == "UNKNOWN" or count["timeouts"]):
        # Even constructing the initial CP model can consume the whole budget.
        # Returning no changes is legal only if all hard constraints still pass.
        stay = dict(assign={v: h for v, h in m.current.items() if h is not None}, retired=[])
        if not _excluded(stay, cuts):
            try:
                check(snapshot, stay)
            except ValueError:
                pass
            else:
                if usable(stay):
                    best = stay
    if count["timeouts"]:
        # A skipped plan may have had an order and beaten every later bound.
        result["order_timeouts"] = count["timeouts"]
        bounds = {}
        status = "FEASIBLE" if plan else "UNKNOWN"
    if best and (plan is None or search.rank(best) < search.rank(plan)):
        plan, status = best, "FEASIBLE"     # Time ran out before the full search caught up.
    stops = None
    if extra_moves and stuck:
        def total(plan):
            missed, value, cost = search.rank(plan)
            if m.balance:
                return missed, value+search.gain*(check(snapshot, plan).get("sequence_cost", cost)-cost)
            return missed, check(snapshot, plan).get("sequence_cost", value)
        barred, stuck = [*_cuts, *(cut for cut in cuts if isinstance(cut, _Veto))], sorted(stuck, key=search.rank)
        while monotonic() < finish:
            # First the layouts at hand, then all others by cost. One conflict stands for many of
            # them above, but a stop may help some of those.
            known = bool(stuck)
            other = stuck.pop(0) if known else search.run(barred, finish, workers, None)[1]
            late = other and plan and search.rank(other)[:2] >= total(plan)
            if other is None or late and not known:
                break       # Later ones place no more and cost no less.
            if not secure(other):
                barred.append(cuts[-1])
                continue
            if late or _excluded(other, barred):
                continue
            now = monotonic()
            found, conflict = _detour(snapshot, other, extra_moves, now+max(finish-now, grace)/2)
            barred.append(conflict or {v: other["assign"].get(v) for v in m.vms})
            if found:
                other = other | dict(steps=found["steps"])
                if (not plan or total(other) < total(plan)) and (accept is None or evaluate(other) is True):
                    plan, stops, bounds, status = other, found, {}, "FEASIBLE"
    result["solver_status"] = status
    searched = monotonic()
    result["seconds"] = dict(preparing=begun-entered, layouts=searched-begun-ordering-spent["failures"], ordering=ordering, **spent)
    if lost and (not plan or search.rank(lost)[:1+bool(m.balance)] < search.rank(plan)[:1+bool(m.balance)]):
        # Extra capacity would not help here. A swap or a stop on a third host might.
        result["fits_without_order"] = dict(assign=lost["assign"], retired=lost["retired"],
                                            unplaced=sorted(v for v in m.optional if v not in lost["assign"]), **where_stuck(m, lost))
    if search.overruns:
        result["solver_overruns"] = search.overruns
    if count["order"]:
        result["rejected_without_order"] = count["order"]
    if count["failure"]:
        result["rejected_by_host_failure"] = count["failure"]
    if count["accept"]:
        result["rejected_by_accept"] = count["accept"]
    rejected = count["order"] or count["accept"] or count["failure"]
    if plan:
        if m.failure:
            plan["recovery"] = safe[_same(plan)]
        receipt = check(snapshot, {k: x for k, x in plan.items() if k != "recovery"}) if _brief else check(whole, plan)
        result.update(status="feasible", plan=plan, receipt=receipt, solver_bounds=bounds,
                      proven_optimal=status == "OPTIMAL" and search.exact,
                      objectives=search.gaps(plan, receipt, status, bounds))
        if stops:
            result.update((k, stops[k]) for k in ("temporary", "extra_moves"))
            result["fewest_extra_moves"] = stops["fewest"]
        if receipt.get("unplaced"):
            result["blocked"] = blocked(snapshot, {k: x for k, x in plan.items() if k != "recovery"})
    elif rejected or _cuts:  # Plans exist, so no certificate can.
        if status == "INFEASIBLE":
            result["status"] = "infeasible_unverified"
            if rejected:
                result["reason"] = "no executable order" if not count["accept"] and not count["failure"] else "no plan passed every check"
            if executable and not count["accept"] and not count["failure"] and not _cuts:
                found = contradiction(snapshot) or _unordered(snapshot)
                if found:
                    result.update(status="infeasible", certificate=found)
    else:
        found = contradiction(snapshot)
        if found:
            result.update(status="infeasible", certificate=found)
        elif status == "INFEASIBLE":
            result["status"] = "infeasible_unverified"
        if result["status"].startswith("infeasible"):
            result.update(why_none(whole, finish, workers, search.failing))
    ran_out = result.get("proven_optimal") is False and monotonic() >= deadline-max(seconds/8, grace)
    if ran_out or result["status"] == "unknown":
        result["stopped"] = "time limit"
    result["seconds"].update(receipt=monotonic()-searched, total=monotonic()-entered)
    result["seconds"] = {k: round(x, 3) for k, x in result["seconds"].items()}
    if not _brief and m.balance and "receipt" in result:
        from .balance import bounded
        from .relaxed import relaxed
        low = None if result.get("proven_optimal") else relaxed(m, monotonic()+min(2, seconds/20))
        result = bounded(m, result, low and low[0])
    return result if _brief else plainly(whole, result)


def plainly(snapshot, result):
    """Do not present a plan that changes nothing as an answer if time ran out before the search was done."""
    receipt = result.get("receipt", {})
    if result["status"] != "feasible" or not result.get("stopped"):
        return result
    even = "balance" in receipt
    if receipt.get("targets", {}).get("unmet"):
        return result | dict(reason="time ran out, so a plan that meets more of the targets, or needs fewer moves for that, may exist")
    if not receipt.get("unplaced") and not even:
        return result | dict(reason="every VM has a place, but time ran out before this was shown to be the best plan")
    if receipt["moves"] or receipt.get("steps") or any(snapshot["vms"].get(v, dict(current=True)).get("current") is None for v in result["plan"]["assign"]):
        return result | dict(reason="time ran out, so a better plan may exist")
    if even and not receipt.get("unplaced"):
        return result | dict(reason="time ran out before the search found a better plan than to change nothing. That breaks no rule, and `objectives` has the best score that any plan could still reach")
    gone = ("plan", "receipt", "objectives", "proven_optimal", "solver_bounds", "blocked")
    return {k: x for k, x in result.items() if k not in gone} | dict(
        status="unknown", unchanged=dict(plan=result["plan"], receipt=receipt),
        reason="time ran out before the search found a plan that changes anything. Changing nothing breaks no rule")


def contradiction(snapshot):
    """A certificate that no plan exists, checked without CP-SAT, or None."""
    from .certify import certify
    from .packing import suggest, weighted
    found = certify(snapshot)
    if found["status"] == "infeasible":
        return found
    # Then ask how few hosts each restricted pool of VMs could use, smallest first.
    m = Model(snapshot)
    fixed = [v for v in m.vms if v not in m.optional and v not in m.removable]
    pools = {}
    for v in fixed:
        pools.setdefault(frozenset(m.allowed[v]), []).append(v)
    groups = [[v for p, vs in pools.items() if p <= pool for v in vs] for pool in pools]
    until = monotonic()+1
    for ids in sorted([*groups, fixed], key=len):
        if len(ids) < 2:
            continue         # certify() covers a single VM.
        if len(ids) > 512 or monotonic() >= until:
            break
        try:
            # The LP only proposes prices. weighted() checks them exactly.
            found = weighted(snapshot, suggest(snapshot, ids, budget=20_000, seconds=1), budget=100_000)
        except (ValueError, RuntimeError, TimeoutError):
            continue         # No usable prices, or too many combinations.
        if found["status"] == "infeasible":
            return found
    # Last, split cases over destinations. replay() turns the same search into a Lean proof.
    from .proof import numbers
    from .refute import script
    items = script(numbers(snapshot, m), budget=50_000, seconds=1)
    if items is None:
        return None
    return dict(schema=1, snapshot_sha256=digest(snapshot), status="infeasible",
                contradiction=dict(kind="case_split", steps=len(items)))


def _unordered(snapshot):
    """A certificate that no plan has a direct order of moves, or None."""
    from .optimal import NO_ORDER, bound
    from .proof import numbers
    items = bound(numbers(snapshot), NO_ORDER, budget=50_000, seconds=1)
    return items and dict(schema=1, snapshot_sha256=digest(snapshot), status="infeasible",
                          contradiction=dict(kind="no_direct_order", steps=len(items)))


def propose_many(snapshot, limit=20, seconds=5, **options):
    """Yield distinct assignments, in objective order if optimal. seconds applies to each."""
    require(type(limit) is int and limit >= 0, "bad limit")
    cuts = []
    for _ in range(limit):
        result = propose(snapshot, seconds, _cuts=cuts, **options)
        if result["status"] != "feasible":
            return
        yield result
        assign = result["plan"]["assign"]
        cuts.append({v: assign.get(v) for v in snapshot["vms"]})


def _relative(model, terms):
    """Compare increases exactly if possible. Never lose the minimum-count search."""
    scale = 1
    for _, _, old in terms:
        scale = lcm(scale, old)
        if scale >= BIG:
            break
    if scale < BIG and sum(most*(scale//old) for _, most, old in terms) < BIG:
        return sum(var*(scale//old) for var, _, old in terms), "exact"
    sizes = []
    for var, most, old in terms:
        g = gcd(ROUNDED, old)
        den, num = old//g, ROUNDED//g
        high = ceil_div(most*num, den)
        if high*den >= BIG:
            return None, "skipped"
        sizes.append((var, num, den, high))
    if sum(t[3] for t in sizes) >= BIG:
        return None, "skipped"
    parts = []
    for var, num, den, high in sizes:
        part = model.new_int_var(0, high, "")
        model.add(part*den >= var*num)
        parts.append(part)
    return sum(parts), "millionths"


def raised(snapshot, changes):
    """The snapshot with the raise_limits of explain() applied."""
    # A caller may reuse a capacity dict for multiple hosts. Copy each row
    # independently so changing one host cannot alter another host's limits.
    result = dict(snapshot, hosts={h: dict(row) for h, row in snapshot["hosts"].items()})
    if "end_limits" in snapshot:
        result["end_limits"] = {h: dict(row) for h, row in snapshot["end_limits"].items()}
    for change in changes:
        kind, more = change["limit"], change["increase"]
        if kind in ("capacity", "end_limit"):
            row, r = result["hosts" if kind == "capacity" else "end_limits"][change["host"]], change["resource"]
            row[r] = decimal(Fraction(row[r])+Fraction(more))
        elif kind == "max_moves":
            result["max_moves"] += more
        else:
            part = "service_caps" if kind == "service_cap" else kind
            result[part] = result[part] | {change["service"]: result[part][change["service"]]+more}
    return result


def _stationary_repair(search, until):
    """Price each destination without CP-SAT. Exact for one new required VM
    with residents fixed, greedy for several. Return a hint, never a proof.
    """
    m = search.m
    if m.retire or m.pools or m.zones or m.rules or monotonic() >= until:
        return None
    a = dict(m.current)
    if any(h is not None and h not in m.allowed[v] for v, h in a.items()):
        return None
    if any(a[v] is not None and a[v] == a[u] and m.conflict(v, u, a[v]) for v, u in m.apart):
        return None
    if any(all(a[v] == h for v, h in row.items()) for row in m.forbidden):
        return None

    # Keep all quantities in the same integer units as the full relaxation.
    load = {h: [int(m.start[h][r]*search.unit[r]) for r in m.resources] for h in m.hosts}
    counts = m.count.copy()

    def excess(h, service, extra=None):
        for i, r in enumerate(m.resources):
            now = load[h][i]+(extra[i] if extra else 0)
            if now > search.policy[h][i]:
                # m.allowed prevents arrivals on protected resources.
                yield ("capacity", h, r), now-search.policy[h][i], search.capacity[h][i]
            most = int(m.ends.get(h, {}).get(r, 0)*search.unit[r])
            if r in m.ends.get(h, {}) and now > most:
                yield ("end_limit", h, r), now-most, most
        if service in m.caps:
            n = counts.get((h, service), 0)+1-m.slots(h, service)
            if n > 0:
                yield ("service_cap", service), n, m.caps[service]

    def extend(old, terms):
        changes, size = old
        changes = changes.copy()
        for key, more, base in terms:
            if more > changes.get(key, 0):
                size += Fraction(more-changes.get(key, 0), max(1, base))
                changes[key] = more
        return changes, size

    terms = []
    for h in m.hosts:
        if any((h, r) in m.over and m.start[h][r] > m.policy[h][r] for r in m.resources):
            return None     # Protected zero-capacity violation must be cleared.
        terms.extend(excess(h, None))
    for (h, service), n in counts.items():
        if service in m.caps:
            terms.append((("service_cap", service), n-m.slots(h, service), m.caps[service]))
    current = extend(({}, Fraction(0)), terms)

    missing = [v for v in m.vms if a[v] is None and v not in m.optional]
    for v in sorted(missing, key=lambda u: len(m.allowed[u])):
        conflicts = {a[y if x == v else x] for x, y in m.apart if v in (x, y)}
        conflicts.update(row[v] for row in m.forbidden if v in row and
                         all(u == v or a[u] == target for u, target in row.items()))
        service, extra = m.service[v], search.demand[v]
        best = None
        for h in m.allowed[v]:
            if monotonic() >= until:
                return None
            if h in conflicts:
                continue
            candidate = extend(current, excess(h, service, extra))
            key = (len(candidate[0]), candidate[1])
            if best is None or key < best[0]:
                best = (key, h, candidate)
        if best is None:
            return None
        _, h, current = best
        a[v] = h
        counts[h, service] = counts.get((h, service), 0)+1
        load[h] = [x+y for x, y in zip(load[h], extra)]
    raised, size = current
    return dict(assign=a, retired=[], raised=raised, size=size,
                mode="skipped" if raised else "exact", refined=not raised)


def explain(snapshot, seconds=5, *, workers=1, plan=None):
    """Fewest limits to raise for required placements, then a relative-increase tie break.

    The returned plan passes check() on the snapshot with those limits raised.
    That this is the fewest is the solver's claim, made only if fewest is true.
    Otherwise it is the best found, and fewest_at_least is a lower bound.
    Eligibility, apart pairs, domain caps, retirement and forbidden assignments are never
    relaxed. Soft limits and the order of moves do not affect the choice.

    plan is a known plan for this snapshot, such as one from propose(). It
    shows that nothing has to be raised.
    """
    from ortools.sat.python import cp_model
    require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, "bad seconds")
    require(type(workers) is int and workers > 0, "bad workers")
    deadline = monotonic()+seconds
    m = Model(snapshot)
    require(not m.failure, "explain does not support host_failure yet")
    require(not m.proportional, "explain does not support proportional pools")
    search = Search(m, 1)
    every = {v: m.reach[v]+[None]*(v in m.optional or v in m.removable) for v in m.vms}
    result = dict(status="unknown", snapshot_sha256=digest(snapshot))

    def attempt(options, until, best):
        """Fewest raised limits over these options, starting from best. Return (status, repair or None, bound)."""
        try:
            model, x, fixed, off, *_ = search.build(options, [], relax=True, until=until)
        except TimeoutError:
            return "UNKNOWN", None, 0
        used, terms = {}, []
        for key, (var, most) in search.slack.items():
            used[key] = model.new_bool_var("")
            model.add(var <= most*used[key])
            model.add(var >= used[key])
            if key[0] == "capacity":
                old = search.capacity[key[1]][m.resources.index(key[2])]
            elif key[0] == "end_limit":
                old = int(m.ends[key[1]][key[2]]*search.unit[key[2]])
            else:
                old = m.max_moves if key[0] == "max_moves" else (
                    m.caps if key[0] == "service_cap" else m.move_caps)[key[1]]
            terms.append((key, var, most, max(1, old)))
        if best:
            for (v, h), var in x.items():
                model.add_hint(var, best["assign"].get(v) == h)
            for h, var in off.items():
                model.add_hint(var, h in best["retired"])
            for key, var in used.items():
                model.add_hint(var, key in best["raised"])
                model.add_hint(search.slack[key][0], best["raised"].get(key, 0))
        found, bound, first = None, 0, "UNKNOWN"
        for phase in range(2):
            if phase == 0:
                goal, mode = sum(used.values()), "skipped"
            else:
                goal, mode = _relative(model, [t[1:] for t in terms])
                if goal is None:
                    break
            model.minimize(goal)
            err = model.validate()
            if err and phase:
                break
            require(not err, err)
            left = until-monotonic()
            if left <= 0:
                break
            # Leave time for the tie break, which needs a proved count.
            solver = limited(model, left, workers)
            status = solver.status
            if phase == 0:
                first = status
                bound = max(0, solver.lower)
            if status not in ("OPTIMAL", "FEASIBLE"):
                break
            assign = dict(fixed)
            assign.update({v: h for (v, h), var in x.items() if solver.value(var)})
            raised = {key: solver.value(var) for key, var, _, _ in terms if solver.value(var)}
            found = dict(assign=assign, retired=[h for h in off if solver.value(off[h])], raised=raised,
                         size=sum(Fraction(solver.value(var), old) for _, var, _, old in terms),
                         mode=mode if phase or raised else "exact",
                         refined=status == "OPTIMAL" if phase else not raised)
            if phase == 0:
                count = len(raised)
                if not count or solver.late:
                    break
                model.add(goal <= count)
                if status != "OPTIMAL":
                    break
        return first, found, bound if first != "OPTIMAL" else len(found["raised"])

    def whole(plan):
        return dict(assign={v: plan["assign"].get(v) for v in m.vms}, retired=plan["retired"], raised={},
                    size=Fraction(0), mode="exact", refined=True)

    def better(a, b):
        if a and b:
            return a if (len(a["raised"]), a["size"]) <= (len(b["raised"]), b["size"]) else b
        return a or b

    # Cheap case first: every VM that is allowed to stay does. The hosts with the
    # most room are freed if some must retire.
    empty = set(search.roomy()[:2*m.retire])
    stay = {v: hs if m.current[v] not in hs or m.current[v] in empty else [m.current[v]]+[None]*(v in m.removable)
            for v, hs in every.items()}
    now = monotonic()
    if plan is not None:
        check(snapshot, {k: x for k, x in plan.items() if k in ("assign", "retired", "removed")})
        best = whole(plan)
    else:
        best = _stationary_repair(search, now+(deadline-now)/8)
    needed = False      # Whether something certainly has to be raised.
    if not best or best["raised"]:
        # Without slack the model is much easier, so first look for a plan that raises nothing.
        now = monotonic()
        status, found = search.any_plan(now+(deadline-now)*2/5, workers)
        needed = status == "INFEASIBLE"
        best = whole(found) if found else best
    if stay != every and (not best or best["raised"]):
        now = monotonic()
        _, local, _ = attempt(stay, now+(deadline-now)/3, best)
        best = better(local, best)
    if best and not best["raised"]:
        status, full, bound = "OPTIMAL", best, 0
    else:
        status, full, bound = attempt(every, deadline, best)
        bound = max(bound, int(needed))
    if status == "INFEASIBLE" and best is None:
        return dict(result, status="infeasible_unverified", reason="no plan even after relaxing the supported limits")
    best = better(full, best)
    if best is None:
        return result
    fewest = not best["raised"] or status in ("OPTIMAL", "FEASIBLE") and len(best["raised"]) == bound
    if best is not full and full:
        best["refined"] = False
    changes = []
    for key, more in best["raised"].items():
        if key[0] in ("capacity", "end_limit"):
            _, h, r = key
            changes.append(dict(limit=key[0], host=h, resource=r, increase=decimal(Fraction(more, search.unit[r]))))
        elif key[0] == "max_moves":
            changes.append(dict(limit="max_moves", increase=more))
        else:
            changes.append(dict(limit=key[0], service=key[1], increase=more))
    relaxed = raised(snapshot, changes)
    plan = dict(assign={v: h for v, h in best["assign"].items() if h is not None}, retired=best["retired"])
    if m.pools:
        plan["removed"] = sorted(v for v in m.removable if best["assign"][v] is None)
    receipt = check(relaxed, plan)
    result.update(status="relaxed" if changes else "feasible", raise_limits=changes, fewest=fewest,
                  raise_needed="no" if not changes else "yes" if bound else "unknown",
                  fewest_at_least=min(bound, len(changes)), relative_mode=best["mode"],
                  relative_optimal=fewest and best["refined"], plan=plan, receipt=receipt)
    if not m.pools:
        try:
            now = monotonic()
            steps, _ = _order(relaxed, plan, until=max(deadline, now+min(1, seconds/10)))
            result["order"] = "none" if steps is None else "found"
            if steps is not None:
                plan["steps"] = steps
                result["receipt"] = receipt = check(relaxed, plan)
        except TimeoutError:
            result["order"] = "unknown"
    if receipt.get("unplaced"):
        result["blocked"] = blocked(relaxed, plan)
    return result


def decimal(x):
    """An exact decimal string, rounded up in the ninth place if x has no short one."""
    d = x.denominator
    for p in (2, 5):
        while d % p == 0:
            d //= p
    places = 9
    if d == 1:
        places = 0
        while x.denominator and 10**places % x.denominator:
            places += 1
    n = ceil_div(x.numerator*10**places, x.denominator)
    whole, part = divmod(n, 10**places)
    return f"{whole}.{part:0{places}d}" if places and part else str(whole)
