"""Generate numeric Lean replay files. Never interpolate input names into code."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from time import monotonic
from . import Model, check, digest, require
from .optimal import NO_ORDER, bound, goals
from .refute import script
from .solve import shortage


def array(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def flag(b):
    return str(b).lower()


def numbers(snapshot, m=None, way=None, demand=None):
    """The snapshot as the numeric Case that Lean reads.

    Without a way to share pools it is the case before any plan is chosen. A
    proportional split is not known then, so demand is each member's own load,
    which its share never falls below. Rules left out that way, and rules about
    the order of moves, are listed under "omitted". A proof that no plan meets
    the weaker rules still covers the snapshot.
    """
    m = m or Model(snapshot)
    demand = demand or m.demand
    hid = {h: i+1 for i, h in enumerate(sorted(m.capacity))}
    vid = {v: i for i, v in enumerate(m.vms)}
    services, watched = sorted(m.caps), {k: i+1 for i, k in enumerate(sorted(m.move_caps))}
    pools = {k: i+1 for i, k in enumerate(sorted(m.pools))}
    soft = [{r: x} for table in (m.soft, m.hard) for row in table.values() for r, x in row.items()]
    rows = [*m.capacity.values(), *m.before.values(), *demand.values(), *soft]
    unit = {r: lcm(*(row[r].denominator for row in rows if r in row)) for r in m.resources}

    def share(k):
        ways = m.splits[k]
        return (way if way in ways else ways[0]) if way else "equal" if "equal" in ways else "any"
    omitted = ["soft_limits"]*bool(m.soft) + ["proportional_pools"]*any(
        way is None and "proportional" in m.splits[k] for k in pools)

    def quantities(v, table):
        return ([int(table[v][r]*unit[r]) for r in m.resources] +
                [int(m.service[v] == k) for k in services])

    jobs = [dict(src=hid.get(m.current[v], 0),
                 allowed=[hid[h] for h in sorted(snapshot["vms"][v].get("eligible", m.capacity))],
                 before=quantities(v, m.before), after=quantities(v, demand), cost=m.cost[v],
                 optional=v in m.optional, pool=pools.get(m.service[v], 0),
                 group=watched.get(m.service[v], 0)) for v in m.vms]
    limits = []
    for h in m.hosts:
        for i, r in enumerate(m.resources):
            stay, whole = m.keep[r].numerator, m.keep[r].denominator
            low = m.soft.get(h, {}).get(r)
            high = m.hard.get(h, {}).get(r, m.capacity[h][r])
            limits.append(dict(host=hid[h], dim=i, cap=int(m.capacity[h][r]*unit[r]*whole), physical=True,
                               selected=r in m.peak_resources, stay=stay, free=whole-stay,
                               soft=None if low is None else (int(low*unit[r]*whole), int(high*unit[r]*whole))))
        for i, k in enumerate(services, len(m.resources)):
            limits.append(dict(host=hid[h], dim=i, cap=m.caps[k], physical=False, selected=False,
                               stay=0, free=1, soft=None))
    return dict(omitted=omitted, resources=len(m.resources), hid=hid, vid=vid, online=[hid[h] for h in m.hosts],
                remove=m.retire, jobs=jobs, limits=limits, apart=[(vid[a], vid[b]) for a, b in m.apart],
                no_worse=m.no_worse, max_moves=m.max_moves, move_caps=[(i, m.move_caps[k]) for k, i in watched.items()],
                forbidden=[sorted((vid[v], hid[h]) for v, h in row.items()) for row in m.forbidden],
                pools=[(i, m.pools[k][0], share(k)) for k, i in pools.items()], changed_only=m.changed_only)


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

    def maybe(x):
        return "none" if x is None else f"some {x}"
    jobs = array(f'⟨{x["src"]},{assign.get(i, 0)},{shared(x["allowed"])},{amounts(x["before"])},'
                 f'{amounts(x["after"])},{x["cost"]},{flag(x["optional"])},{x["pool"]},{x["group"]}⟩'
                 for i, x in enumerate(c["jobs"]))
    limits = array(f'⟨{l["host"]},{l["dim"]},{l["cap"]},{flag(l["physical"])},{flag(l["selected"])},'
                   f'{l["stay"]},{l["free"]},{maybe(l["soft"] and "({},{})".format(*l["soft"]))}⟩' for l in c["limits"])

    def pairs(xs):
        return array(f"({a},{b})" for a, b in xs)
    shared = "".join(f"def {k} : List Nat := {array(hs)}\n" for hs, k in lists.items())
    return shared + f"""def {name} : Case :=
  ⟨{array(c["online"])},{array(retired)},{c["remove"]},
   {jobs}, {pairs(c["apart"])}, {limits},
   {flag(c["no_worse"])}, {maybe(c["max_moves"])}, {pairs(c["move_caps"])}, {array(map(pairs, c["forbidden"]))}, {array(f"⟨{i},{n},.{how}⟩" for i, n, how in c["pools"])}, {flag(c["changed_only"])}, {trace}⟩
"""


def library(*names):
    return "".join(Path(__file__).with_name(f"{n}.lean").read_text(encoding="utf-8") for n in names)


def head(snapshot, c):
    text = f"""
open Placement
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
-- snapshot {digest(snapshot)}
"""
    return text + (f"-- weaker rules for {', '.join(c['omitted'])}\n" if c["omitted"] else "")


def refutation(snapshot, *, budget=200_000, seconds=5):
    """Lean source proving that no final assignment exists, or None if the search found no proof."""
    c = numbers(snapshot)
    items = script(c, budget=budget, seconds=seconds)
    if items is None:
        return None
    return library("Placement", "Refute") + head(snapshot, c) + f"""{sample(c)}def script : List (Item Reason) :=
  {array(items)}
theorem impossible : NoPlan sample := no_plan (script := script) (by decide +kernel)
#print axioms impossible
"""


def unordered(snapshot, *, budget=200_000, seconds=5):
    """Lean source proving that no plan has a direct order of moves, or None if the search found no proof."""
    c = numbers(snapshot)
    items = bound(c, NO_ORDER, budget=budget, seconds=seconds)
    if items is None:
        return None
    return library("Placement", "Refute", "Optimal") + head(snapshot, c) + f"""{sample(c)}def script : List (Item Ending) :=
  {array(items)}
theorem unreachable : NoOrder sample := no_order (script := script) (by decide +kernel)
#print axioms unreachable
"""


def key(l):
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
            d, _, hs = rest[0].split()
            hs = set(map(int, hs.strip("[]").split(",")))
            found |= {key(l) for l in c["limits"] if l["dim"] == int(d) and l["host"] in hs}
        elif kind == "moves":
            found.add(".moves")
        elif kind == "group":
            found.add(".group "+rest[0].split()[0])
    return sorted(found)


def minimum(snapshot, count, *, budget=200_000, seconds=30, most=2_000):
    """Lean source proving that fewer than count raised limits never allow a plan, or None."""
    c, until, out = numbers(snapshot), monotonic()+seconds, []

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
    if not climb(frozenset()):
        return None
    return f"""def raises : List Cited :=
  {array(out)}
theorem smallest : Fewest original {count} := fewest (es := raises) (by decide +kernel)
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
    c = numbers(snapshot)
    base = library("Placement")
    return (library("Placement", "Refute", "Fewest") + source[len(base):] +
            f"-- original snapshot {digest(snapshot)}\n" + sample(c, name="original") + found), True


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
    the first objective without a proof. With proportional pools that is the
    peak, because Lean does not compare splits across plans.
    """
    m = Model(snapshot)
    weights, missed, cost, peak = objectives(snapshot, plan)
    c = numbers(snapshot, m)
    until = monotonic()+seconds

    def search(ordered, stop):
        proved, scripts = [], []
        for name, goal in zip(("unplaced", "cost", "peak"), goals(weights, missed, cost, peak, ordered)):
            if name == "peak" and m.proportional:
                break
            items = goal and bound(c, goal, budget=budget, seconds=max(0, stop-monotonic()))
            if goal and items is None:
                break
            proved.append(name)
            scripts.append(items)
        return proved, scripts
    direct = straight(plan)
    ordered, (proved, scripts) = False, search(False, monotonic()+seconds/2 if direct else until)
    if direct and len(proved) < 3-bool(m.proportional):
        again = search(True, until)
        if len(again[0]) > len(proved):
            ordered, (proved, scripts) = True, again
    source = replay(snapshot, plan)
    if len(proved) < 2:
        return source, proved, ordered
    source = library("Placement", "Refute", "Optimal") + source[len(library("Placement")):]
    case, o = "sample", flag(ordered)
    if m.proportional:      # Shares in the plan's own case fit only its choice of removed VMs.
        case = "rules"
        source += f"-- weaker rules for {', '.join(c['omitted'])}\n" + sample(c, name=case)
    source += f"def weights : List Nat := {array(weights)}\n"
    parts = []
    for i, items in enumerate(scripts):
        if items is None:
            parts.append("(.inl rfl)")
        else:
            source += f"def script{i} : List (Item Ending) :=\n  {array(items)}\n"
            parts.append(f"(.inr (unmet_sound (script := script{i}) (by decide +kernel)))")
    source += f"""theorem unplaced : lost {case} weights (fun i => (sample.jobs[i]?.map VM.dst).getD 0) = {missed} := by
  decide +kernel
theorem leastCost : Cheapest {case} weights {missed} {cost} {o} :=
  cheapest {parts[0]} {parts[1]}
#print axioms leastCost
"""
    if len(proved) == 3:
        source += f"""theorem optimal : Best sample weights {missed} {cost} {peak.numerator} {peak.denominator} {o} :=
  best leastCost {parts[2]}
#print axioms optimal
"""
    return source, proved, ordered


def replay(snapshot, plan=None, *, final=False):
    """Lean source checking a plan, or without one, that every plan fails.

    Soft limits judge each move, so they need explicit steps unless final is
    true. Then the source checks the final state alone and says so.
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
        return library("Placement") + head(snapshot, dict(omitted=[])) + f"""theorem impossibleDistribution :
    ¬ ∃ xs, Bounded xs {cs} ∧ xs.sum = {n} :=
  shortage {n} {cs} (by decide +kernel)
#print axioms impossibleDistribution
"""
    require(final or not m.soft or "steps" in plan, "Lean replay of soft limits needs explicit steps")
    receipt = check(snapshot, plan)
    out = library("Placement")
    tables = m.split(set(plan.get("removed", ())))
    for way, demand in tables:
        c = numbers(snapshot, m, way, demand)
        if "steps" in plan:
            c["omitted"] = []       # The trace checks every soft limit.
        hid, vid = c["hid"], c["vid"]
        if way == tables[0][0]:
            out += head(snapshot, c) + "-- plan " + digest(plan) + "\n"
        trace = "none"
        if "steps" in plan:
            ops = []
            for step in plan["steps"]:
                if "swap" in step:
                    a, b = step["swap"]
                    ops.append(f".swap {vid[a]} {vid[b]}")
                else:
                    ops.append(f'.put {vid[step["vm"]]} {hid[step["to"]]}')
            trace = f'some ⟨{array(ops)},{receipt["sequence_moves"]},{receipt["sequence_cost"]}⟩'
        # Each way of sharing a pool is a case of its own, with its own peak.
        name, theorem = ("sample", "verified") if way == tables[0][0] else (way, f"verified{way.capitalize()}")
        peak = Fraction(receipt["peak_by_split"][way] if len(tables) > 1 else receipt["peak"])
        score = f'{receipt["moves"]} {peak.numerator} {peak.denominator} {receipt.get("cost", receipt["moves"])}'
        out += sample(c, {vid[v]: hid[h] for v, h in plan["assign"].items()},
                      map(hid.get, plan["retired"]), trace, name)
        out += f"""theorem {theorem} : ∃ s, finish {name} = some s ∧ Fits {name} s ∧ Score {name} s {score} :=
  quick_sound (by decide +kernel)
#print axioms {theorem}
"""
    return out
