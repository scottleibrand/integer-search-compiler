"""Generate numeric Lean replay files. Never interpolate input names into code."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from time import monotonic
from . import Model, check, digest, require
from .optimal import bound, goals
from .refute import script
from .solve import shortage


def array(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def flag(b):
    return str(b).lower()


def numbers(snapshot, m=None, plan=None):
    """The snapshot as the numeric Case that Lean reads, before any plan is chosen.

    Rules outside the base case appear under "omitted". A supplied plan
    enables their numerical replay. Refutations may use weaker constraints
    only when every pool has to satisfy the equal split.
    """
    m = m or Model(snapshot)
    omitted = [name for name, there in dict(
        departure_credit=any(0 < k < 1 for k in m.keep.values()), max_moves_by_service=m.move_caps,
        soft_limits=m.soft, proportional_pools=m.proportional).items() if there]
    hid = {h: i+1 for i, h in enumerate(sorted(m.capacity))}
    vid = {v: i for i, v in enumerate(m.vms)}
    services = sorted(m.caps)
    pools = {k: i+1 for i, k in enumerate(sorted(m.pools))}
    rows = [*m.capacity.values(), *m.before.values(), *m.demand.values()]
    splits = m.split(set(plan.get("removed", []))) if plan is not None and omitted else []
    if splits:
        rows.extend([*m.soft.values(), *m.hard.values()])
        for _, demand in splits:
            rows.extend(demand.values())
    unit = {r: lcm(*(row[r].denominator for row in rows if r in row)) for r in m.resources}

    def quantities(v, table):
        return ([int(table[v][r]*unit[r]) for r in m.resources] +
                [int(m.service[v] == k) for k in services])

    jobs = [dict(src=hid.get(m.current[v], 0),
                 allowed=[hid[h] for h in sorted(snapshot["vms"][v].get("eligible", m.capacity))],
                 before=quantities(v, m.before), after=quantities(v, m.demand), cost=m.cost[v],
                 optional=v in m.optional, pool=pools.get(m.service[v], 0)) for v in m.vms]
    limits = []
    for h in m.hosts:
        for i, r in enumerate(m.resources):
            limits.append(dict(host=hid[h], dim=i, cap=int(m.capacity[h][r]*unit[r]), physical=True,
                               selected=r in m.peak_resources, sticky=m.keep[r] == 1))
        for i, k in enumerate(services, len(m.resources)):
            limits.append(dict(host=hid[h], dim=i, cap=m.caps[k], physical=False, selected=False, sticky=False))
    policy = None
    if splits:
        bands = [(hid[h], m.resources.index(r), int(x*unit[r]),
                  int(m.hard.get(h, {}).get(r, m.capacity[h][r])*unit[r]))
                 for h in sorted(m.soft) for r, x in sorted(m.soft[h].items())]
        groups = [([vid[v] for v in m.vms if m.service[v] == service], k)
                  for service, k in sorted(m.move_caps.items())]
        scenarios = []
        for way, demand in splits:
            prop = sorted(pools[k] for k in m.proportional if way == "proportional" or "equal" not in m.splits[k])
            scenarios.append((prop, [quantities(v, demand) for v in m.vms] if prop else []))
        policy = dict(bands=bands, groups=groups, scenarios=scenarios, retained=[m.keep[r] for r in m.resources])
    return dict(policy=policy, omitted=omitted, resources=len(m.resources), hid=hid, vid=vid, online=[hid[h] for h in m.hosts], remove=m.retire, jobs=jobs, limits=limits,
                apart=[(vid[a], vid[b]) for a, b in m.apart], no_worse=m.no_worse, max_moves=m.max_moves,
                forbidden=[sorted((vid[v], hid[h]) for v, h in row.items()) for row in m.forbidden],
                pools=[(i, m.pools[k][0]) for k, i in pools.items()], changed_only=m.changed_only)


def sample(c, assign=(), retired=(), trace="none"):
    """Lean source of a case. assign maps VM numbers to host numbers and defaults to unplaced."""
    assign = dict(assign)
    # Long lists repeat across VMs. Name each once so that Lean reads it once.
    lists = {}

    def shared(xs):
        return array(xs) if len(xs) < 8 else lists.setdefault(tuple(xs), f"shared{len(lists)}")

    def amounts(row):
        """Resources in place, then the service counts, which VMs of one service have in common."""
        n = c["resources"]
        return "("+"".join(f"{x}::" for x in row[:n])+shared(row[n:])+")"
    jobs = array(f'⟨{x["src"]},{assign.get(i, 0)},{shared(x["allowed"])},{amounts(x["before"])},'
                 f'{amounts(x["after"])},{x["cost"]},{flag(x["optional"])},{x["pool"]}⟩'
                 for i, x in enumerate(c["jobs"]))
    limits = array(f'⟨{l["host"]},{l["dim"]},{l["cap"]},{flag(l["physical"])},{flag(l["selected"])},'
                   f'{flag(l["sticky"])}⟩' for l in c["limits"])

    def pairs(xs):
        return array(f"({a},{b})" for a, b in xs)
    budget = "none" if c["max_moves"] is None else f'some {c["max_moves"]}'
    shared = "".join(f"def {k} : List Nat := {array(hs)}\n" for hs, k in lists.items())
    return shared + f"""def sample : Case :=
  ⟨{array(c["online"])},{array(retired)},{c["remove"]},
   {jobs}, {pairs(c["apart"])}, {limits},
   {flag(c["no_worse"])}, {budget}, {array(map(pairs, c["forbidden"]))}, {array(f"⟨{i},{n}⟩" for i, n in c["pools"])}, {flag(c["changed_only"])}, {trace}⟩
"""


def refutation(snapshot, *, budget=200_000, seconds=5):
    """Lean source proving that no final assignment exists, or None if the search found no proof."""
    c = numbers(snapshot)
    if any("equal" not in ways for ways in Model(snapshot).splits.values()):
        return None     # Case would require equal shares, which no plan needs to meet.
    items = script(c, budget=budget, seconds=seconds)
    if items is None:
        return None
    here = Path(__file__)
    return (here.with_name("Placement.lean").read_text(encoding="utf-8") +
            here.with_name("Refute.lean").read_text(encoding="utf-8") + f"""
open Placement
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
-- snapshot {digest(snapshot)}
{f"-- weaker rules for {', '.join(c['omitted'])}" if c["omitted"] else ""}
{sample(c)}def script : List (Item Reason) :=
  {array(items)}
theorem impossible : NoPlan sample := no_plan (script := script) (by decide +kernel)
#print axioms impossible
""")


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


def optimality(snapshot, plan, *, budget=200_000, seconds=30):
    """Return (Lean source, objectives proved best in order) for a feasible plan.

    The objectives are weight left unplaced, move cost and peak. Every plan is
    covered, including those that need several moves of one VM. The list stops
    at the first objective for which the search found no proof.
    """
    weights, missed, cost, peak = objectives(snapshot, plan)
    c, proved, scripts = numbers(snapshot, plan=plan), [], []
    if "proportional_pools" in c["omitted"]:
        # The base lower-bound search assumes equal shares. It cannot justify
        # a bound for a pool whose only required split is proportional.
        return replay(snapshot, plan), []
    until = monotonic()+seconds
    for name, goal in zip(("unplaced", "cost", "peak"), goals(weights, missed, cost, peak)):
        items = goal and bound(c, goal, budget=budget, seconds=max(0, until-monotonic()))
        if goal and items is None:
            break
        proved.append(name)
        scripts.append(items)
    source = replay(snapshot, plan)
    if len(proved) < 2:
        return source, proved
    here = Path(__file__)
    lib = "".join(here.with_name(f"{n}.lean").read_text(encoding="utf-8") for n in ("Placement", "Refute", "Optimal"))
    source = lib + source[len(here.with_name("Placement.lean").read_text(encoding="utf-8")):]
    source += f"def weights : List Nat := {array(weights)}\n"
    parts = []
    for i, items in enumerate(scripts):
        if items is None:
            parts.append("(.inl rfl)")
        else:
            source += f"def script{i} : List (Item Ending) :=\n  {array(items)}\n"
            parts.append(f"(.inr (unmet_sound (script := script{i}) (by decide +kernel)))")
    source += f"""theorem unplaced : lost sample weights (fun i => (sample.jobs[i]?.map VM.dst).getD 0) = {missed} := by
  decide +kernel
theorem leastCost : Cheapest sample weights {missed} {cost} :=
  cheapest {parts[0]} {parts[1]}
#print axioms leastCost
"""
    if len(proved) == 3:
        source += f"""theorem optimal : Best sample weights {missed} {cost} {peak.numerator} {peak.denominator} :=
  best leastCost {parts[2]}
#print axioms optimal
"""
    return source, proved


def replay(snapshot, plan=None):
    m = Model(snapshot)
    if plan is None:
        full = refutation(snapshot)
        if full:
            return full
    pre = Path(__file__).with_name("Placement.lean").read_text(encoding="utf-8")
    pre += "\nopen Placement\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n-- snapshot " + digest(snapshot) + "\n"
    if plan is None:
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
        return pre + f"""theorem impossibleDistribution :
    ¬ ∃ xs, Bounded xs {cs} ∧ xs.sum = {n} :=
  shortage {n} {cs} (by decide +kernel)
#print axioms impossibleDistribution
"""
    receipt = check(snapshot, plan)
    pre += "-- plan " + digest(plan) + "\n"
    c = numbers(snapshot, m, plan)
    require(not m.soft or "steps" in plan, "Lean replay of soft limits needs explicit steps")
    hid, vid = c["hid"], c["vid"]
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
    peak = Fraction(receipt["peak"])
    score = f'{receipt["moves"]} {peak.numerator} {peak.denominator} {receipt.get("cost", receipt["moves"])}'
    case = sample(c, {vid[v]: hid[h] for v, h in plan["assign"].items()}, map(hid.get, plan["retired"]), trace)
    if c["policy"]:
        p = c["policy"]
        rates = array(f"({x.numerator},{x.denominator})" for x in p["retained"])
        bands = array(f"⟨{h},{i},{lo},{hi}⟩" for h, i, lo, hi in p["bands"])
        groups = array(f"({array(vs)},{k})" for vs, k in p["groups"])
        variants = array(f"⟨{array(prop)},{array(map(array, rows))}⟩" for prop, rows in p["scenarios"])
        lib = Path(__file__).with_name("Policy.lean").read_text(encoding="utf-8")
        return pre + lib + case + f"""def rules : Placement.Policy.Rules :=
  ⟨{rates},{bands},{groups},{variants}⟩
theorem verified : Placement.Policy.Verified sample rules {score} := by
  decide +kernel
#print axioms verified
"""
    return pre + case + f"""theorem verified : ∃ s, finish sample = some s ∧ Fits sample s ∧ Score sample s {score} :=
  quick_sound (by decide +kernel)
#print axioms verified
"""
