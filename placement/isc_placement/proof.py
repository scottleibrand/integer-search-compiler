"""Generate numeric Lean replay files. Never interpolate input names into code."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm, prod
from pathlib import Path
from time import monotonic
from . import Model, check, digest, require
from .optimal import NO_ORDER, Bounder, bound, goals
from .failures import survive
from .refute import script
from .solve import shortage


def array(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def flag(b):
    return str(b).lower()


def numbers(snapshot, m=None, way=None, demand=None, sid=None):
    """The snapshot as the numeric Case that Lean reads, in whole units.

    `way` is how pools share their load where the snapshot asks for several, and
    demand the resulting table. Without a table each member of a proportional
    pool keeps its own load, because its share is unknown until the removed VMs
    are, and never falls below that load.
    """
    m = m or Model(snapshot)
    hid = {h: i+1 for i, h in enumerate(sorted(m.capacity))}
    vid = {v: i for i, v in enumerate(m.vms)}
    services, watched = sorted(m.caps), {k: i+1 for i, k in enumerate(sorted(m.move_caps))}
    pools = {k: i+1 for i, k in enumerate(sorted(m.pools))}
    sid = sid or {k: i for i, k in enumerate(sorted({*m.service.values(), *m.caps, *m.move_caps, *m.pools, *m.zones}))}
    share = {k: way if way in ways else ways[0] for k, ways in m.splits.items()}
    demand = demand or {v: (m.before if share.get(m.service[v]) == "proportional" else m.demand)[v] for v in m.vms}
    soft = [{r: x} for table in (m.soft, m.hard) for row in table.values() for r, x in row.items()]
    rows = [*m.capacity.values(), *m.before.values(), *demand.values(), *soft, *m.ends.values(), *m.brim.values()]
    unit = {r: lcm(*(row[r].denominator for row in rows if r in row)) for r in m.resources}

    def quantities(v, table):
        return ([int(table[v][r]*unit[r]) for r in m.resources] +
                [int(m.service[v] == k) for k in services])

    jobs = [dict(src=hid.get(m.current[v], 0),
                 allowed=[hid[h] for h in sorted(snapshot["vms"][v].get("eligible", m.capacity))],
                 before=quantities(v, m.before), after=quantities(v, demand), cost=m.cost[v],
                 optional=v in m.optional, pool=pools.get(m.service[v], 0),
                 group=watched.get(m.service[v], 0), service=sid[m.service[v]]) for v in m.vms]
    limits = []
    for h in m.hosts:
        for i, r in enumerate(m.resources):
            stay, whole = m.keep[r].numerator, m.keep[r].denominator
            low = m.soft.get(h, {}).get(r)
            high = m.hard.get(h, {}).get(r, m.capacity[h][r])
            limits.append(dict(host=hid[h], dim=i, cap=int(m.capacity[h][r]*unit[r]*whole), physical=True,
                               selected=r in m.peak_resources, stay=stay, free=whole-stay,
                               soft=None if low is None else (int(low*unit[r]*whole), int(high*unit[r]*whole)), last=False))
        for i, k in enumerate(services, len(m.resources)):
            limits.append(dict(host=hid[h], dim=i, cap=m.caps[k], physical=False, selected=False,
                               stay=0, free=1, soft=None, last=False))
        for r, x in m.ends.get(h, {}).items():
            stay, whole = m.keep[r].numerator, m.keep[r].denominator
            limits.append(dict(host=hid[h], dim=m.resources.index(r), cap=int(x*unit[r]*whole), physical=True,
                               selected=False, stay=stay, free=whole-stay, soft=None, last=True))
    move_in = []
    for h, row in sorted(m.brim.items()):
        for r, x in row.items():
            stay, whole = m.keep[r].numerator, m.keep[r].denominator
            move_in.append(dict(host=hid[h], dim=m.resources.index(r), cap=int(x*unit[r]*whole), physical=True,
                                selected=False, stay=stay, free=whole-stay, soft=None, last=True))
    raw = snapshot.get("domains", {})
    kinds = {k: i for i, k in enumerate(sorted(raw))}
    domains = [[[hid[h] for h in sorted(raw[k]) if raw[k][h] == z] for z in sorted(set(raw[k].values()))] for k in kinds]
    return dict(units=[unit[r] for r in m.resources], resources=len(m.resources), hid=hid, vid=vid,
                online=[hid[h] for h in m.hosts],
                remove=m.retire, jobs=jobs, limits=limits, apart=[(vid[a], vid[b]) for a, b in m.apart],
                no_worse=m.no_worse, max_moves=m.max_moves, move_caps=[(i, m.move_caps[k]) for k, i in watched.items()],
                forbidden=[sorted((vid[v], hid[h]) for v, h in row.items()) for row in m.forbidden],
                domains=domains, sid=sid,
                spreads=[(kinds[k], sid[s], n) for s in sorted(m.zones) for k, _, n in m.zones[s]],
                pools=[(i, m.pools[k][0], share[k]) for k, i in pools.items()], changed_only=m.changed_only, move_in=move_in)


def pairs(xs):
    return array(f"({a},{b})" for a, b in xs)


def maybe(x):
    return "none" if x is None else f"some {x}"


def stated(snapshot, m):
    """Lean source of the snapshot itself, with names numbered in sorted order and amounts as fractions."""
    c, amount = numbers(snapshot, m), lambda x: f"⟨{x.numerator},{x.denominator}⟩"
    sid, lists = c["sid"], {}

    def shared(xs):
        return array(xs) if len(xs) < 8 else lists.setdefault(tuple(xs), f"allowed{len(lists)}")

    def vector(row):
        return array(amount(row[r]) for r in m.resources)
    vms = array(f'⟨{x["src"]},{shared(x["allowed"])},{vector(m.before[v])},{sid[m.service[v]]},'
                f'{x["cost"]},{flag(x["optional"])}⟩' for v, x in zip(m.vms, c["jobs"]))
    bands = array(f'⟨{c["hid"][h]},{m.resources.index(r)},{amount(x)},'
                  f'{amount(m.hard.get(h, {}).get(r, m.capacity[h][r]))}⟩'
                  for h in m.hosts for r, x in m.soft.get(h, {}).items())
    ends, brim = (array(f'({c["hid"][h]},{m.resources.index(r)},{amount(x)})' for h in m.hosts for r, x in table.get(h, {}).items())
                  for table in (m.ends, m.brim))
    pools = array(f'⟨{sid[k]},{m.pools[k][0]},{array("."+w for w in m.splits[k])}⟩' for k in sorted(m.pools))
    return "".join(f"def {k} : List Nat := {array(xs)}\n" for xs, k in lists.items()) + f"""def fleet : Snapshot :=
  ⟨{array(vector(m.capacity[h]) for h in sorted(m.capacity))},
   {array(c["hid"][h] for h in sorted(m.offline))}, {m.retire},
   {vms},
   {pairs(c["apart"])}, {pairs((sid[k], m.caps[k]) for k in sorted(m.caps))}, {flag(m.no_worse)}, {maybe(m.max_moves)}, {pairs((sid[k], m.move_caps[k]) for k in sorted(m.move_caps))},
   {array(map(pairs, c["forbidden"]))}, {array(array(map(array, zones)) for zones in c["domains"])},
   {array(f"({k},{s},{n})" for k, s, n in c["spreads"])}, {pools}, {array(amount(1-m.keep[r]) for r in m.resources)}, {bands}, {ends}, {brim},
   {array(i for i, r in enumerate(m.resources) if r in m.peak_resources)}, {flag(m.changed_only)}⟩
"""


def new_loads(c):
    """What the members of shrinking pools use once the pools have shrunk."""
    return array(f'({i},{array(x["after"][:c["resources"]])})' for i, x in enumerate(c["jobs"]) if x["pool"])


def join(a, b):
    """One case for two ways of sharing. Resources of b follow the dimensions of a."""
    n = len(a["jobs"][0]["before"])

    def fair(l, one, two):
        """Whether l may count toward the peak: its host must not count as changed for a load of the other way alone."""
        return l["selected"] and (not a["changed_only"] or any(
            x["src"] == l["host"] and x["before"] != x["after"] for x in one["jobs"]) or all(
            x["src"] != l["host"] or x["before"] != x["after"] or y["before"] == y["after"]
            for x, y in zip(one["jobs"], two["jobs"])))
    jobs = [x | dict(before=x["before"]+y["before"], after=x["after"]+y["after"]) for x, y in zip(a["jobs"], b["jobs"])]
    limits = [l | dict(selected=fair(l, a, b)) for l in a["limits"]]
    limits += [l | dict(dim=l["dim"]+n, selected=fair(l, b, a)) for l in b["limits"] if l["physical"]]
    return a | dict(jobs=jobs, limits=limits, resources=n+b["resources"])


class Views:
    """Proofs that cover every plan of a snapshot, and their Lean source.

    A view is one case to search. If no pool shares its load in proportion, one
    view covers every plan. Otherwise one view with a lower bound on each share
    may do. If not, each choice of removed VMs gets a view with exact shares.
    Where a plan has to fit under two ways of sharing, a view can hold both.
    """
    MOST = 256          # choices of removed VMs
    ENTRIES = 40_000    # VMs written out over all views

    def __init__(self, snapshot, m=None):
        self.snapshot, self.m = snapshot, m or Model(snapshot)
        self.ways = [w for w in ("equal", "proportional") if any(w in own for own in self.m.splits.values())] or ["equal"]
        self.cases, self.names, self.covers, self.text = {}, {}, {}, []

    def case(self, ways, gone=None, tables={}):
        """The case for one or two ways of sharing. tables has the loads of each once gone is known."""
        if (ways, gone) not in self.cases:
            if len(ways) == 2:
                c = join(*(self.case((way,), gone, tables) for way in ways))
            else:
                c = numbers(self.snapshot, self.m, ways[0], tables.get(ways[0]))
                for l in c["limits"]:
                    l["soft"] = None
                c["move_in"] = []
                for i in gone or ():
                    c["jobs"][i]["allowed"] = []
                c["pools"] = [(i, n, "any") for i, n, _ in c["pools"]]
            self.cases[ways, gone] = c
        return self.cases[ways, gone]

    def choices(self):
        """Tuples of removed VMs, or None if there are too many."""
        pools = [self.m.pools[k] for k in sorted(self.m.pools)]
        count = prod(comb(len(placed), k) for k, placed in pools)
        if count > min(self.MOST, self.ENTRIES//len(self.m.vms)):
            return None
        return (sum(parts, ()) for parts in product(*(combinations(placed, k) for k, placed in pools)))

    def search(self, prove, seconds, joint=True):
        """Return [((ways, removed), proof)] covering every plan, or None.

        prove(case, seconds) returns a proof or None. With joint, a case may hold two ways of sharing.
        """
        until = monotonic()+seconds
        tries = [(way,) for way in self.ways] + [tuple(self.ways)]*(joint and len(self.ways) == 2)

        def attempt(more, *args):
            for i, ways in enumerate(tries):
                left = until-monotonic()
                if left <= 0:
                    return None
                # Leave time for the attempts that follow.
                found = prove(self.case(ways, *args), left/4 if more or i+1 < len(tries) else left)
                if found is not None:
                    return (ways, args[0] if args else None), found
        choices = self.choices() if self.m.proportional else None
        first = attempt(choices is not None)
        if first or choices is None:
            return first and [first]
        result, vid = [], {v: i for i, v in enumerate(self.m.vms)}
        for removed in choices:
            tables = {way: self.m.demand | changes for way, changes in
                      self.m.overrides(set(removed), skip_invalid=True)}
            if not tables:
                continue        # Nobody is left to share by.
            found = attempt(False, tuple(map(vid.get, removed)), tables)
            if found is None:
                return None
            result.append(found)
        return result

    def view(self, key):
        """Name the view, writing it out on first use."""
        if key not in self.names:
            i, (ways, gone) = len(self.names), key
            self.names[key] = i
            first, *other = (f"⟨{array(c['units'])},.{way},{new_loads(c)}⟩"
                             for way in ways for c in [self.cases[(way,), gone]])
            self.text.append(f"def view{i} : View := ⟨{first},{maybe(None if gone is None else array(gone))},"
                             f"{maybe(other[0] if other else None)}⟩\n" + sample(self.cases[key], name=f"case{i}") +
                             f"theorem same{i} : case{i} = view{i}.case fleet := by kernel_rfl\n")
        return self.names[key]

    def cover(self, found):
        """Name the cover that these views make, writing it out on first use."""
        views = tuple(self.view(key) for key, _ in found)
        if views not in self.covers:
            i = self.covers[views] = len(self.covers)
            base = numbers(self.snapshot, self.m, demand=self.m.before)["units"]
            self.text.append(f"def cover{i} : Cover := ⟨{array(base)},{array(f'view{v}' for v in views)}⟩\n"
                             f"theorem covers{i} : fleet.covers cover{i} = true := by decide +kernel\n")
        return self.covers[views]

    def prove(self, found, name, kind, prop, rule):
        """Write each script as a definition. Return the cover's number and one term for all views.

        prop is what each view's case must satisfy, and rule(script) proves it.
        """
        cover, term = self.cover(found), f"(last ({prop}) fleet)"
        for n, (key, items) in enumerate(found):
            self.text.append(f"def {name}{n} : List {kind} :=\n  {array(items)}\n")
        for n, (key, _) in reversed([*enumerate(found)]):
            term = f"(each (P := {prop}) same{self.names[key]} ({rule(f'{name}{n}')}) {term})"
        return cover, term

    def source(self):
        return "".join(self.text)


def sample(c, assign=(), retired=(), trace="none", name="sample"):
    """Lean source of a case. assign maps VM numbers to host numbers and defaults to unplaced."""
    assign = dict(assign)
    # Long lists repeat across VMs. Name each once so that Lean reads it once.
    lists, prefix = {}, "shared" if name == "sample" else name+"Shared"

    def shared(xs):
        return array(xs) if len(xs) < 8 else lists.setdefault(tuple(xs), f"{prefix}{len(lists)}")

    def amounts(row):
        """Resources in place, then the service counts, which VMs of one service have in common."""
        n = c["resources"]
        return "("+"".join(f"{x}::" for x in row[:n])+shared(row[n:])+")"

    jobs = array(f'⟨{x["src"]},{assign.get(i, 0)},{shared(x["allowed"])},{amounts(x["before"])},'
                 f'{amounts(x["after"])},{x["cost"]},{flag(x["optional"])},{x["pool"]},{x["group"]},{x["service"]}⟩'
                 for i, x in enumerate(c["jobs"]))
    limits, move_in = (array(f'⟨{l["host"]},{l["dim"]},{l["cap"]},{flag(l["physical"])},{flag(l["selected"])},'
                   f'{l["stay"]},{l["free"]},{maybe(l["soft"] and "({},{})".format(*l["soft"]))},{flag(l["last"])}⟩' for l in rows)
                       for rows in (c["limits"], c["move_in"]))

    up = set(c["online"])
    spreads = [f'⟨{s},{n},{array(array(h for h in hs if h in up) for hs in c["domains"][k])}⟩' for k, s, n in c["spreads"]]
    shared = "".join(f"def {k} : List Nat := {array(hs)}\n" for hs, k in lists.items())
    return shared + f"""def {name} : Case :=
  ⟨{array(c["online"])},{array(retired)},{c["remove"]},
   {jobs}, {pairs(c["apart"])}, {limits},
   {flag(c["no_worse"])}, {maybe(c["max_moves"])}, {pairs(c["move_caps"])}, {array(map(pairs, c["forbidden"]))},
   {array(spreads)}, {array(f"⟨{i},{n},.{how}⟩" for i, n, how in c["pools"])}, {flag(c["changed_only"])}, {move_in}, {trace}⟩
"""


def library(*names):
    return "".join(Path(__file__).with_name(f"{n}.lean").read_text(encoding="utf-8") for n in names)


CORE = "Placement", "Snapshot"
SEARCH = *CORE, "Refute", "Cover"


def head(snapshot, note=""):
    return f"""
open Placement
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
-- snapshot {digest(snapshot)}
""" + note


def unordered_note(m):
    return "".join(f"-- {kind} limits judge single moves and are not part of this claim\n"
                   for kind, used in (("soft", m.soft), ("arrival", m.brim)) if used) + (
        "-- host failures are not part of this claim\n" if m.failure else "")


def refutation(snapshot, *, budget=200_000, seconds=5):
    """Lean source proving that no final assignment exists, or None if the search found no proof."""
    m = Model(snapshot)
    views = Views(snapshot, m)
    found = views.search(lambda c, left: script(c, budget=budget, seconds=left), seconds)
    if found is None:
        return None
    cover, term = views.prove(found, "script", "(Item Reason)", "NoPlan",
                              lambda x: f"no_plan (script := {x}) (by decide +kernel)")
    return library(*SEARCH) + head(snapshot, unordered_note(m)) + stated(snapshot, m) + views.source() + f"""theorem impossible : fleet.NoPlan :=
  Snapshot.no_plan cover{cover} covers{cover} {term}
#print axioms impossible
"""


def barred(views, found, name, goal):
    """A term showing that no plan meets the goal, which found refutes in every view."""
    peak = goal["peak"] and f'({goal["peak"][0]},{goal["peak"][1]})'
    text = f'⟨{array(goal["weights"])},{maybe(goal["missed"])},{maybe(goal["cost"])},{maybe(peak)},{flag(goal["ordered"])}⟩'
    cover, term = views.prove(found, name, "(Item Ending)", f"(Unmet · {text})",
                              lambda x: f"unmet_sound (script := {x}) (by decide +kernel)")
    return f"(Snapshot.barred cover{cover} covers{cover} (by decide +kernel) {term})"


def unordered(snapshot, *, budget=200_000, seconds=5):
    """Lean source proving that no plan has a direct order of moves, or None if the search found no proof."""
    m = Model(snapshot)
    if m.pools:
        return None
    views = Views(snapshot, m)
    found = views.search(lambda c, left: bound(c, NO_ORDER, budget=budget, seconds=left), seconds)
    if found is None:
        return None
    term = barred(views, found, "script", NO_ORDER)
    return library(*SEARCH, "Optimal") + head(snapshot, unordered_note(m)) + stated(snapshot, m) + views.source() + f"""theorem unreachable : fleet.NoOrder :=
  Snapshot.no_order {term}
#print axioms unreachable
"""


def key(l):
    if l["last"]:
        return f'.ending {l["host"]} {l["dim"]}'
    return f'.capacity {l["host"]} {l["dim"]}' if l["physical"] else f'.count {l["dim"]}'


def cited(c, items):
    """The limits that a refutation depends on, as Lean keys."""
    found = set()
    for item in items:
        kind, *rest = item.strip(".stop ()").split(None, 1)
        if kind == "limit":
            found.add(key(c["limits"][int(rest[0])]))
        elif kind == "closed":
            found |= {key(c["limits"][int(k)]) for k in rest[0].strip("[]").split(",")}
        elif kind == "room":
            d, _, *sets = rest[0].split()
            hs, ends = ({int(h) for h in x.strip("[]").split(",") if h} for x in sets)
            found |= {key(l) for l in c["limits"] if l["dim"] == int(d) and l["host"] in hs and
                      l["last"] == (l["host"] in ends)}
        elif kind == "moves":
            found.add(".moves")
        elif kind == "group":
            found.add(".group "+rest[0].split()[0])
    return sorted(found)


def minimum(snapshot, count, *, budget=200_000, seconds=30, most=2_000):
    """Lean source proving that fewer than count raised limits never allow a plan, or None."""
    def prove(c, seconds):
        until, out = monotonic()+seconds, []

        def climb(raised):
            if len(raised) == count:
                return True
            less = c | dict(
                limits=[l | dict(stay=0, free=0) if key(l) in raised else l for l in c["limits"]],
                max_moves=None if ".moves" in raised else c["max_moves"],
                move_caps=[(g, n) for g, n in c["move_caps"] if f".group {g}" not in raised])
            left = until-monotonic()
            items = script(less, budget=budget, seconds=left) if left > 0 and len(out) < most else None
            if items is None:
                return False
            keys = cited(c, items)
            out.append(f"⟨{array(keys)},\n  {array(items)}⟩")
            return all(climb(raised | {k}) for k in keys)
        return out if climb(frozenset()) else None
    views = Views(snapshot)
    found = views.search(prove, seconds, joint=False)
    if found is None:
        return None
    cover, term = views.prove(found, "raises", "Cited", f"fun c => ∃ es, climbs c {count} es = true",
                              lambda x: f"⟨{x}, by decide +kernel⟩")
    return stated(snapshot, views.m) + views.source() + f"""theorem smallest : fleet.Fewest {count} :=
  Snapshot.fewest cover{cover} covers{cover} (by decide +kernel) {term}
#print axioms smallest
"""


def explanation(snapshot, result, *, seconds=30):
    """Return (Lean source, whether fewest is proved) for a result of solve.explain.

    The source replays the plan under the raised limits. If the search finds a
    proof, it also shows that raising fewer limits, however far, is not enough.
    """
    from .solve import raised
    require(result.get("plan"), "nothing to replay")
    changes = result["raise_limits"]
    source = replay(raised(snapshot, changes), result["plan"], final=True)
    if not changes:
        return source, True
    found = minimum(snapshot, len(changes), seconds=seconds)
    if found is None:
        return source, False
    return (library(*SEARCH, "Fewest") + source[len(library(*CORE)):] +
            f"namespace Original\n-- original snapshot {digest(snapshot)}\n{found}end Original\n"), True


def importance(m):
    """Per VM weights under which one optional VM outweighs all of lower priority together."""
    weight, step = {}, 1
    for level in sorted(set(m.optional.values())):
        vs = [v for v in m.optional if m.optional[v] == level]
        weight.update(dict.fromkeys(vs, step))
        step *= len(vs)+1
    return [weight.get(v, 0) for v in m.vms]


def objectives(snapshot, plan):
    """The weight a plan leaves unplaced, its move cost and its peak, as Lean scores them."""
    m, receipt = Model(snapshot), check(snapshot, plan)
    weights = importance(m)
    missed = sum(w for v, w in zip(m.vms, weights) if v not in plan["assign"])
    return weights, missed, receipt.get("cost", receipt["moves"]), Fraction(receipt["peak"])


def straight(plan):
    """Whether the plan's steps move each VM once, with no swap."""
    vms = [step.get("vm") for step in plan.get("steps", ())]
    return "steps" in plan and None not in vms and len(vms) == len(set(vms))


def optimality(snapshot, plan, *, budget=200_000, seconds=30):
    """Return (Lean source, objectives proved best in order, whether among ordered plans only).

    The objectives are weight left unplaced, move cost and peak. Every plan is
    covered, including those that need several moves of one VM. If that finds
    no proof for all of them and the plan moves each VM once in order, the
    search tries again among plans that have such an order. The list stops at
    the first objective without a proof.
    """
    require("balance" not in snapshot.get("objective", {}), "Lean cannot prove yet that a plan has the best balance")
    m = Model(snapshot)
    weights, missed, cost, peak = objectives(snapshot, plan)
    views, until = Views(snapshot, m), monotonic()+seconds

    def search(ordered, stop):
        proved, proofs = [], []
        for name, goal in zip(("unplaced", "cost", "peak"), goals(weights, missed, cost, peak, ordered)):
            found = goal and views.search(lambda c, left: bound(c, goal, budget=budget, seconds=max(0, left)),
                                          max(0, stop-monotonic()))
            if goal and found is None:
                break
            proved.append(name)
            proofs.append((goal, found))
        return proved, proofs
    direct = straight(plan)
    ordered, (proved, proofs) = False, search(False, monotonic()+seconds/2 if direct else until)
    if direct and len(proved) < 3:
        again = search(True, until)
        if len(again[0]) > len(proved):
            ordered, (proved, proofs) = True, again
    source = replay(snapshot, plan)
    if len(proved) < 2:
        return source, proved, ordered
    source = library(*SEARCH, "Optimal") + source[len(library(*CORE)):]
    o = flag(ordered)
    parts = ["(.inl rfl)" if goal is None else f"(.inr {barred(views, found, f'script{i}x', goal)})"
             for i, (goal, found) in enumerate(proofs)]
    source += unordered_note(m) + views.source() + f"""def weights : List Nat := {array(weights)}
theorem scored : fleet.lost weights (final.getD · 0) = {missed} ∧ fleet.cost (final.getD · 0) = {cost} := by
  decide +kernel
theorem leastCost : fleet.Cheapest weights {missed} {cost} {o} :=
  Snapshot.cheapest {parts[0]} {parts[1]}
#print axioms leastCost
"""
    if len(proved) == 3:
        source += f"""theorem optimal : fleet.Best weights {missed} {cost} {peak.numerator} {peak.denominator} {o} :=
  Snapshot.best leastCost {parts[2]}
#print axioms optimal
"""
    return source, proved, ordered


def operations(c, steps):
    return [".swap {} {}".format(*map(c["vid"].get, step["swap"])) if "swap" in step else
            f'.put {c["vid"][step["vm"]]} {c["hid"][step["to"]]}' for step in steps]


def replay(snapshot, plan=None, *, final=False, shares=None):
    """Lean source checking a plan, or without one, that every plan fails.

    Soft limits judge each move, so they need explicit steps unless final is
    true. Then the source checks the final state alone and says so. For a
    snapshot with some time steps only, shares has the highest shares of all.
    """
    m = Model(snapshot)
    if plan is None:
        full = refutation(snapshot)
        if full:
            return full
        c = shortage(snapshot)
        if not c:
            from .packing import replay as packing_replay
            from .solve import contradiction
            found = contradiction(snapshot)
            require(found and "weights" in found, "no proof found that every plan fails")
            return packing_replay(snapshot, found)
        count = min(len(c["hosts"]), len(m.hosts)-m.retire)
        if c["kind"] == "capacity":
            caps = sorted((m.limit[h][c["resource"]] for h in c["hosts"]),
                          reverse=True)[:count]
            need = Fraction(c["need"])
        else:
            caps = (sorted((m.slots(h, c["service"]) for h in c["hosts"]), reverse=True)[:count]
                    if c["kind"] == "service" else [])
            need = c["need"]
        unit = lcm(need.denominator, *(x.denominator for x in caps))
        cs = array(int(x*unit) for x in caps)
        n = int(need*unit)
        return library("Placement") + head(snapshot) + f"""theorem impossibleDistribution :
    ¬ ∃ xs, Bounded xs {cs} ∧ xs.sum = {n} :=
  shortage {n} {cs} (by decide +kernel)
#print axioms impossibleDistribution
"""
    require(final or not (m.soft or m.brim) or "steps" in plan, "Lean replay of soft and arrival limits needs explicit steps")
    receipt = check(snapshot, plan)
    tables = m.split(set(plan.get("removed", ())))
    numbered = numbers(snapshot, m)
    hid, vid = numbered["hid"], numbered["vid"]
    out = library(*CORE) + head(snapshot, f"-- plan {digest(plan)}\n")
    if (m.soft or m.brim) and "steps" not in plan:
        out += "-- soft and arrival limits judge single moves and were not checked\n"
    trace = "none"
    if "steps" in plan:
        ops = operations(numbered, plan["steps"])
        trace = f'some ⟨{array(ops)},{receipt["sequence_moves"]},{receipt["sequence_cost"]}⟩'
    assign = {vid[v]: hid[h] for v, h in plan["assign"].items()}
    out += stated(snapshot, m) + f"def final : List Nat := {array(assign.get(i, 0) for i in range(len(m.vms)))}\n"
    out += f"theorem everyWay : fleet.ways = {array('.'+way for way, _ in tables)} := by decide +kernel\n"
    for way, demand in tables:
        # Each way of sharing a pool is a case of its own, with its own peak.
        c = numbers(snapshot, m, way, demand)
        name, theorem = ("sample", "verified") if way == tables[0][0] else (way, f"verified{way.capitalize()}")
        peak = Fraction(receipt["peak_by_split"][way] if len(tables) > 1 else receipt["peak"])
        score = f'{receipt["moves"]} {peak.numerator} {peak.denominator} {receipt.get("cost", receipt["moves"])}'
        retired = array(map(hid.get, plan["retired"]))
        out += sample(c, assign, map(hid.get, plan["retired"]), trace, name)
        ok = "(by decide +kernel)"
        if m.balance:       # The balance needs this too.
            ok = "accepted"
            out += f"theorem accepted : quick sample {score} = true := by decide +kernel\n"
        out += f"""theorem {theorem} : fleet.Passes .{way} final {retired} ({trace}) {score} :=
  Snapshot.passes {array(c["units"])} {new_loads(c)} {name} (by decide +kernel) (by kernel_rfl) {ok}
#print axioms {theorem}
"""
    if m.failure:
        out = library(*CORE, "Failure") + out[len(library(*CORE)):] + survivals(m, plan, receipt, numbered)
    if m.balance:
        used = library(*CORE, "Failure") if m.failure else library(*CORE)
        out = used + library("Balance") + out[len(used):] + balances(m, plan, receipt, numbered, trace, score.split(), shares)
    return out


def balances(m, plan, receipt, c, trace, score, whole):
    """Lean source for the balance before and after the plan.

    whole has the shares and value over all time steps, if this snapshot has some of them only.
    """
    from .balance import fitting, judge, tops
    amount = lambda x: f"⟨{x.numerator},{x.denominator}⟩"
    rational = lambda x: f"mkRat {x.numerator} {x.denominator}"
    aims = array(f'⟨{amount(a.weight)},{maybe(None if a.target is None else amount(a.target))},{array(map(m.resources.index, a.of))},{array(f"({m.resources.index(r)},{amount(x)})" for r, x in a.guest.items())},{a.keep},{amount(a.keep_weight)}⟩'
                 for a in m.balance.values())

    def table(shares):
        return array(array([rational(shares[k][h]) for h in m.hosts] + ([rational(empty(k))] if m.balance[k].guest else [])) for k in m.balance)

    def empty(k):
        """The guests that would fit without any load."""
        aim = m.balance[k]
        return Fraction(sum(fitting(m, aim, h, dict.fromkeys(aim.guest, 0)) for h in m.hosts))
    first = tops(m, m.start)
    last = tops(m, {h: {r: Fraction(x) for r, x in row.items()} for h, row in receipt["loads"].items()})
    retired = array(c["hid"][h] for h in plan["retired"])
    out = sample(c, name="untouched") + f"""def aims : List Aim := {aims}
def first : List (List Rat) := {table(first)}
def last : List (List Rat) := {table(last)}
theorem evened : fleet.Balances aims final {retired} ({trace}) first last :=
  Snapshot.balances (m := {score[0]}) (n := {score[1]}) (d := {score[2]}) (k := {score[3]}) {array(c["units"])} untouched sample
    (by decide +kernel) (by kernel_rfl) (by kernel_rfl) accepted (by decide +kernel)
#print axioms evened
"""
    names = "first", "last"
    if whole:
        names = "firstOfAll", "lastOfAll"
        for name, part, shares, every in zip(names, ("first", "last"), whole, (first, last)):
            out += f"-- The highest shares at any time step. The other files show the same for the other time steps.\n"
            out += f"def {name} : List (List Rat) := {table(shares)}\n"
            out += f"theorem {name}Holds : below {part} {name} = true := by decide +kernel\n"
            # A share that is reached here is not too high.
            met = [(i, j) for i, k in enumerate(m.balance) for j, h in enumerate(m.hosts) if shares[k][h] == every[k][h]]
            if met:
                out += (f"theorem {name}Reached : ∀ p ∈ ({pairs(met)} : List (Nat × Nat)), ({part}[p.1]?.bind (·[p.2]?)) = "
                        f"({name}[p.1]?.bind (·[p.2]?)) := by decide +kernel\n")
        first, last = whole
    for name, shares in zip(names, (first, last)):
        out += f"theorem {name}Score : score aims {name} = {rational(judge(m, shares)[0])} := by decide +kernel\n"
    gain = judge(m, first)[0]-judge(m, last)[0]
    paid = m.min_gain*receipt.get("sequence_cost", receipt.get("cost", receipt["moves"]))
    if gain >= paid:
        out += (f"/-- The score falls by at least the least gain times the move cost. -/\ntheorem pays : score aims {names[1]} + "
                f"{rational(m.min_gain)} * {receipt.get('sequence_cost', receipt.get('cost', receipt['moves']))} ≤ score aims {names[0]} := by decide +kernel\n")
    return out


def survivals(m, plan, receipt, c):
    """Lean source showing that any one of the listed hosts may fail once the plan is done."""
    hid, sid, react = c["hid"], c["sid"], m.failure
    require(not (m.sticky and "steps" in plan and receipt["sequence_moves"] > receipt["moves"]),
            "Lean replay of host_failure does not support temporary stops with departure_credit")
    known = lambda services: sorted(s for s in services if s in sid)
    raised = array(f"({hid[h]},{i},⟨{x.numerator},{x.denominator}⟩)" for h in sorted(m.capacity) for i, r in enumerate(m.resources)
                   for x in [react.limits[h][r]] if x != m.capacity[h][r])
    takeover = array(f"({sid[s]},{array(sorted(map(m.resources.index, react.takeover[s])))})" for s in known(react.takeover))
    out = f"def reaction : Reaction := ⟨{takeover},{array(sid[s] for s in known(react.down))},{raised}⟩\n"
    retired, terms = array(map(hid.get, plan["retired"])), "List.forall_mem_nil _"
    names = receipt["host_failures"]
    for f, row in names.items():
        i = hid[f]
        left, done, score = survive(m, plan["assign"], plan["retired"], f, row["restart"])
        model, home = Model(left), {c["vid"][v]: hid[h] for v, h in done["assign"].items()}
        n = numbers(left, model, sid=sid)
        out += sample(n, home, name=f"without{i}")
        out += f"""theorem survives{i} : fleet.Survives reaction final {retired} {i} :=
  Snapshot.survives {array(home.get(k, 0) for k in range(len(m.vms)))} {array(n["units"])} without{i} (m := {score["moves"]}) (n := {Fraction(score["peak"]).numerator}) (d := {Fraction(score["peak"]).denominator}) (k := {score["moves"]})
    (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by decide +kernel)
"""
    for f in reversed(names):
        terms = f"List.forall_mem_cons.2 ⟨survives{hid[f]}, {terms}⟩"
    return out + f"""theorem anyHostMayFail : ∀ f ∈ {array(map(hid.get, names))}, fleet.Survives reaction final {retired} f :=
  {terms}
#print axioms anyHostMayFail
"""


def detour_replay(snapshot, plan):
    """Return (Lean source, whether the moves are proved fewest) for a plan with temporary stops.

    The source replays the plan. If it makes one move more than the direct moves, it
    also proves that no order of single moves gets by without an extra one.
    """
    source, receipt, m = replay(snapshot, plan), check(snapshot, plan), Model(snapshot)
    n = receipt["moves"]
    if "steps" not in plan or any("swap" in step for step in plan["steps"]) or receipt["sequence_moves"] != n+1:
        return source, "steps" in plan and receipt["sequence_moves"] == n
    c = numbers(snapshot, m)
    r = Bounder(c, NO_ORDER, 0, float("inf"))
    r.at = {c["vid"][v]: c["hid"][h] for v, h in plan["assign"].items()}
    found = r.deadlock() or r.leaf()
    if found is None:
        return source, False
    text, facts = found
    end = array(c["hid"][h] for h in plan["retired"])
    return (library(*SEARCH, "Optimal", "Detour") + source[len(library(*CORE)):] + sample(c, name="idle") +
            f"""theorem longer : fleet.Longer final {end} {n} :=
  Snapshot.longer {array(c["units"])} idle {pairs(sorted(facts))} {text.split(" ", 1)[1]} (by decide +kernel) (by kernel_rfl) (by decide +kernel)
#print axioms longer
"""), True


def nights_replay(snapshot, result, spec):
    """Return (Lean source, whether fewest is proved) for a result of nights.nightly.

    The source replays the plan, the time and arrivals of each night, and that
    the plan may stop where the nights say so. If no night has to be followed by
    another and time alone calls for this many nights, it proves that too.
    """
    from .nights import MEASURES, Progress, Spec, movers, weights
    from . import State
    rows = result.get("nights")
    require(rows, "no nights to replay")
    m = Model(snapshot)
    limits, c = Spec(m, spec), numbers(snapshot, m)
    steps = [step for row in rows for step in row["steps"]]
    state = State(m, result["retired"])
    progress, first = Progress(m), dict(state.at)
    windows = limits.windows or [limits.each]*len(rows)
    unit = lcm(*(x.denominator for x in [*limits.minutes.values(), *windows]))
    top = lcm(*(l["cap"] for l in c["limits"] if l["selected"] and l["cap"]))
    last, nights = progress(state), []
    for i, row in enumerate(rows):
        for step in row["steps"]:
            vs = movers(step)
            for v, h in zip(vs, [step["to"]] if "to" in step else [state.at[vs[1]], state.at[vs[0]]]):
                state.put(v, h)
        now = progress(state)
        # The highest load that differs shows that the state is cooler.
        t = next((a for a, b in zip(last[-1], now[-1]) if a != b), 0)*top
        nights.append(f'⟨{array(operations(c, row["steps"]))},{maybe(int(t) if row["stop"] else None)}⟩')
        last = now if row["stop"] else last
    source = replay(snapshot, dict(assign=dict(state.at), retired=result["retired"], steps=steps))
    weight, end = weights(m), array(c["hid"].get(h) for h in result["retired"])
    vid = c["vid"]
    source = library(*CORE, "Nights") + source[len(library(*CORE)):]
    arrivals = pairs((c["hid"][h], n) for h, n in sorted(limits.most.items()))
    source += sample(c, {vid[v]: c["hid"][h] for v, h in state.at.items()}, map(c["hid"].get, result["retired"]), name="calm")
    source += f"""def rules : Rules := ⟨{array(int(limits.minutes[v]*unit) for v in m.vms)},{array(int(x*unit) for x in windows)},
  {arrivals},{array(weight.get(v, 0) for v in m.vms)},{top}⟩
def nights : List Night := {array(nights)}
theorem scheduled : fleet.Scheduled rules final {end} nights :=
  Snapshot.scheduled {array(c["units"])} calm (by decide +kernel) (by kernel_rfl) (by decide +kernel)
#print axioms scheduled
"""
    n = len(rows)-1
    moved = sum(limits.minutes[v] for v, h in state.at.items() if first.get(v) != h)
    proved = all(row["stop"] for row in rows) and sum(windows[:n]) < moved
    if proved:
        source += f"""theorem fewest (ns : List Night) (h : fleet.Scheduled rules final {end} ns) : {n} < ns.length :=
  Snapshot.more_nights {n} (by decide +kernel) h
#print axioms fewest
"""
    return source, proved
