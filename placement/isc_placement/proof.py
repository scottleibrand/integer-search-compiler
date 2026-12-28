"""Generate numeric Lean replay files. Never interpolate input names into code."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from . import Model, check, digest, require
from .solve import shortage


def array(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def replay(snapshot, plan=None):
    m = Model(snapshot)
    pre = Path(__file__).with_name("Placement.lean").read_text(encoding="utf-8")
    pre += "\nopen Placement\n-- snapshot " + digest(snapshot) + "\n"
    if plan is None:
        c = shortage(snapshot)
        require(c, "no supported shortage witness")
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
    hid = {h:i+1 for i,h in enumerate(sorted(m.capacity))}
    vid = {v:i for i,v in enumerate(m.vms)}
    services = sorted(m.caps)
    pools = {k:i+1 for i,k in enumerate(sorted(m.pools))}
    rows = [*m.capacity.values(), *m.before.values(), *m.demand.values()]
    unit = {r:lcm(*(row[r].denominator for row in rows)) for r in m.resources}

    def flag(b):
        return str(b).lower()

    def quantities(v, table):
        values = [int(table[v][r]*unit[r]) for r in m.resources]
        values.extend(int(m.service[v] == k) for k in services)
        return array(values)

    jobs, limits = [], []
    for v in m.vms:
        src, dst = hid.get(m.current[v], 0), hid.get(plan["assign"].get(v), 0)
        allowed = sorted(snapshot["vms"][v].get("eligible", m.capacity))
        jobs.append(f"⟨{src},{dst},{array(map(hid.get,allowed))},{quantities(v,m.before)},"
                    f"{quantities(v,m.demand)},{m.cost[v]},{flag(v in m.optional)},{pools.get(m.service[v],0)}⟩")
    for h in m.hosts:
        for i,r in enumerate(m.resources):
            limits.append(f"⟨{hid[h]},{i},{int(m.capacity[h][r]*unit[r])},true,"
                          f"{flag(r in m.peak_resources)},{flag(r in m.sticky)}⟩")
        for i,k in enumerate(services, len(m.resources)):
            limits.append(f"⟨{hid[h]},{i},{m.caps[k]},false,false,false⟩")
    apart = array(f"({vid[a]},{vid[b]})" for a,b in m.apart)
    blocked = array(array(f"({vid[v]},{hid[h]})" for v,h in sorted(row.items())) for row in m.forbidden)
    groups = array(f"⟨{i},{m.pools[k][0]}⟩" for k,i in pools.items())
    budget = "none" if m.max_moves is None else f"some {m.max_moves}"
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
    return pre + f"""def sample : Case :=
  ⟨{array(map(hid.get,m.hosts))},{array(map(hid.get,plan["retired"]))},{m.retire},
   {array(jobs)}, {apart}, {array(limits)},
   {flag(m.no_worse)}, {budget}, {blocked}, {groups}, {flag(m.changed_only)}, {trace}⟩
theorem verified : ∃ s, finish sample = some s ∧ Fits sample s ∧ Score sample s {score} :=
  (accept_iff sample {score}).mp (by decide +kernel)
#print axioms verified
"""
