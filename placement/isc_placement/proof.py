"""Generate numeric Lean replay files. Never interpolate input names into code."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from . import Model, changed, check, digest, require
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
    require(not m.sticky, "Lean replay does not support departure_credit 0")
    # The Lean model has absolute limits, so it cannot excuse a remaining violation.
    require(not any(Fraction(v["end"]) > Fraction(v["limit"]) if "limit" in v else v["end"]
                    for v in receipt.get("existing_violations", [])),
            "Lean replay does not support plans that keep an existing violation")
    pre += "-- plan " + digest(plan) + "\n"
    hid = {h:i+1 for i,h in enumerate(sorted(m.capacity))}
    placed = sorted(plan["assign"])
    vid = {v:i for i,v in enumerate(placed)}
    measured = set(changed(m, plan["assign"]) if m.changed_only else m.hosts)
    services = sorted(m.caps)
    unit = {r:lcm(*(row[r].denominator for row in [*m.capacity.values(), *m.demand.values()]))
            for r in m.resources}
    jobs, limits = [], []
    for v in placed:
        values = [int(m.demand[v][r]*unit[r]) for r in m.resources]
        values.extend(int(m.service[v] == k) for k in services)
        src, dst = hid.get(m.current[v], 0), hid[plan["assign"][v]]
        jobs.append(f"⟨{src},{dst},{array(map(hid.get,m.allowed[v]))},{array(values)}⟩")
    for h in m.hosts:
        for i,r in enumerate(m.resources):
            limits.append(f"⟨{hid[h]},{i},{int(m.capacity[h][r]*unit[r])},{str(h in measured and r in m.peak_resources).lower()}⟩")
        for i,k in enumerate(services, len(m.resources)):
            limits.append(f"⟨{hid[h]},{i},{m.caps[k]},false⟩")
    apart = array(f"({vid[a]},{vid[b]})" for a,b in m.apart if a in vid and b in vid)
    peak = Fraction(receipt["peak"])
    score = f'{receipt["moves"]} {peak.numerator} {peak.denominator}'
    return pre + f"""def sample : Case :=
  ⟨{array(map(hid.get,m.hosts))},{array(map(hid.get,plan["retired"]))},{m.retire},
   {array(jobs)}, {apart}, {array(limits)}⟩
theorem verified : Fits sample ∧ Score sample {score} :=
  (accept_iff sample {score}).mp (by decide +kernel)
#print axioms verified
"""
