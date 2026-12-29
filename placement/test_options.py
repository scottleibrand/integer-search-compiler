"""Every placement option against enumeration that restates the rules without the checker."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, lcm
from random import Random
import importlib.util
import unittest

from isc_placement.certify import certify
from isc_placement import check, check_sequence, order
from isc_placement.solve import explain, propose, propose_many

RESOURCES = ("cpu", "ram")


def sample(rng):
    hs = ["h0", "h1", "h2"]
    hosts = {h: dict(cpu=rng.randrange(1, 8), ram=rng.choice([rng.randrange(9), "6.5"])) for h in hs}
    vms = {}
    for i in range(rng.randrange(2, 5)):
        row = dict(service=str(rng.randrange(2)), current=rng.choice(hs+[None]),
                   eligible=rng.sample(hs, rng.choice([1, 2, 3, 3])), move_cost=rng.randrange(4),
                   demand=dict(cpu=rng.randrange(5), ram=rng.choice([0, 1, 2, "1.5", 4])))
        if row["current"] is None and rng.random() < .6:
            row |= dict(optional=True, priority=rng.randrange(3))
        vms[f"v{i}"] = row
    s = dict(hosts=hosts, vms=vms, service_caps={"0": rng.randrange(3)},
             apart=[["v0", "v1"]] if rng.random() < .4 else [], offline=rng.choice([[], [], ["h2"]]),
             retire=rng.choice([0, 0, 1]), existing_violations=rng.choice(["forbid", "no_worse"]),
             max_moves=rng.randrange(1, 4), pools={},
             objective=dict(peak_resources=rng.choice([["cpu"], ["ram"], ["cpu", "ram"]]),
                            peak_over=rng.choice(["all_hosts", "changed_hosts"])),
             departure_credit={r: 0 for r in RESOURCES if rng.random() < .25},
             forbidden_assignments=[{v: rng.choice(hs) for v in rng.sample(list(vms), rng.randrange(1, 3))}
                                    for _ in range(rng.randrange(3))])
    members = [v for v in vms if vms[v]["service"] == "1"]
    placed = [v for v in members if vms[v]["current"]]
    if len(members) > 1 and placed and not any("optional" in vms[v] for v in members) and not s["departure_credit"] and rng.random() < .7:
        s["pools"] = {"1": dict(remove=rng.randint(1, min(len(placed), len(members)-1)))}
    return s


def judge(s, a, retired):
    """None if a hard rule fails, else (score, limits exceeded as {key: relative increase})."""
    hosts, vms, no_worse = s["hosts"], s["vms"], s["existing_violations"] == "no_worse"
    here = {v: h for v, h in a.items() if h}
    old = {v: {r: F(row["demand"][r]) for r in RESOURCES} for v, row in vms.items()}
    size = {v: dict(d) for v, d in old.items()}
    for service, row in s["pools"].items():
        members = [v for v in vms if vms[v]["service"] == service]
        left = [v for v in members if v in here]
        if len(members)-len(left) != row["remove"] or any(v not in here and not vms[v]["current"] for v in members):
            return None
        for r in RESOURCES:
            for v in members:
                size[v][r] = sum(old[u][r] for u in members)/len(left)
    if any(h not in vms[v]["eligible"] or h in s["offline"] or h in retired for v, h in here.items()):
        return None
    if any(all(a[v] == h for v, h in row.items()) for row in s["forbidden_assignments"]):
        return None
    over, moved = {}, [v for v in here if vms[v]["current"] not in (None, here[v])]
    touched, peak = set(), F(0)
    def final(h, r):
        if r in s["departure_credit"] and h not in retired:
            return sum(old[v][r] for v in vms if h in (vms[v]["current"], here.get(v)))
        return sum(size[v][r] for v in here if here[v] == h)
    if len(moved) > s["max_moves"]:
        over["max_moves"] = F(len(moved)-s["max_moves"], max(1, s["max_moves"]))
    for h in hosts:
        now = {v for v in here if here[v] == h}
        was = {v for v in vms if vms[v]["current"] == h}
        if now != was or any(size[v] != old[v] for v in now):
            touched.add(h)
        for r in RESOURCES:
            cap = F(hosts[h][r])
            before, after = sum(old[v][r] for v in was), final(h, r)
            if no_worse and before > cap and h not in s["offline"]:
                if (not cap and after) or after > before or any(size[v][r] for v in now-was):
                    return None
            elif after > cap and h not in s["offline"]:
                if not cap:
                    unit = lcm(*(F(row[r]).denominator for row in [*hosts.values(), *old.values(), *size.values()]))
                    cap_unit = F(1, unit)
                else:
                    cap_unit = cap
                over["capacity", h, r] = (after-cap)/cap_unit
        for service, cap in s["service_caps"].items():
            n = {v for v in now if vms[v]["service"] == service}
            b = {v for v in was if vms[v]["service"] == service}
            if no_worse and len(b) > cap and h not in s["offline"]:
                if n-b:
                    return None
            elif len(n) > cap:
                k = "cap", service
                over[k] = max(over.get(k, 0), F(len(n)-cap, max(1, cap)))
        for pair in s["apart"]:
            if set(pair) <= now and not (no_worse and set(pair) <= was):
                return None
    for h in hosts:
        if h not in s["offline"] and (h in touched or s["objective"]["peak_over"] == "all_hosts"):
            for r in s["objective"]["peak_resources"]:
                if F(hosts[h][r]):
                    peak = max(peak, final(h, r)/F(hosts[h][r]))
    # Fewer unplaced at the highest priority wins, then the next priority, and so on.
    lost = tuple(sum(v not in here and row.get("priority") == p for v, row in vms.items()) for p in (2, 1, 0))
    return (lost, sum(vms[v]["move_cost"] for v in moved), peak), over


def score(s, r):
    if r["status"] != "feasible":
        return None
    receipt = r["receipt"]
    gone = [s["vms"][v]["priority"] for v in receipt.get("unplaced", [])]
    return tuple(gone.count(p) for p in (2, 1, 0)), receipt["cost"], F(receipt["peak"])


def run(rng, cases, many=20):
    seen = {}
    def note(k):
        seen[k] = seen.get(k, 0)+1
    for _ in range(cases):
        s = sample(rng)
        vms, pools = s["vms"], s["pools"]
        online = [h for h in s["hosts"] if h not in s["offline"]]
        choices = [list(s["hosts"])+[None]*(("optional" in row) or (row["service"] in pools and bool(row["current"])))
                   for row in vms.values()]
        good, near = [], []
        for retired in combinations(online, s["retire"]):
            for t in product(*choices):
                a = dict(zip(vms, t))
                verdict = judge(s, a, retired)
                plan = dict(assign={v: h for v, h in a.items() if h}, retired=list(retired))
                if pools:
                    plan["removed"] = [v for v in vms if a[v] is None and "optional" not in vms[v]]
                try:
                    got = score(s, dict(status="feasible", receipt=check(s, plan)))
                except ValueError:
                    got = None
                want = verdict[0] if verdict and not verdict[1] else None
                assert got == want, (s, plan, got, verdict)
                if verdict:
                    near.append((len(verdict[1]), verdict[1]))
                if want is None:
                    continue
                direct = None
                if not pools:
                    direct = False
                    for p in permutations(v for v in plan["assign"] if a[v] != vms[v]["current"]):
                        try:
                            check_sequence(s, [dict(vm=v, to=a[v]) for v in p], retired)
                            direct = True
                            break
                        except ValueError:
                            pass
                    assert (order(s, plan) is not None) == direct, (s, plan)
                good.append((want, direct, t))
        best = min((g[0] for g in good), default=None)
        r = propose(s, 20)
        note(r["status"])
        assert r["status"].startswith("infeasible") or r["solver_status"] == "OPTIMAL", r
        assert score(s, r) == best, (s, r, best)
        c = certify(s, r.get("plan"))
        if good:
            for (lost, cost, peak), _, targets in good:
                moves = sum(h is not None and vms[v]["current"] not in (None, h)
                            for v, h in zip(vms, targets))
                assert c["moves"]["lower"] <= moves and c["cost"]["lower"] <= cost, (s, c, targets)
                assert F(c["peak_lower"]) <= peak, (s, c, targets)
            if c["minimum_cost"]:
                note("minimum_cost")
            if c["optimal"]:
                note("optimal")
                assert score(s, r) == min(g[0] for g in good)
        elif "certificate" in r:
            note("additional_certificate")
            assert r["certificate"]["status"] == "infeasible", (s, r)
        elif r["status"] == "infeasible":
            assert c["status"] == "infeasible", (s, c)
        if best and any(best[0]):
            note("unplaced")
            assert set(r["blocked"]) == set(r["receipt"]["unplaced"])
        if pools and best:
            note("pool")
        if not pools:
            first = min((g[0] for g in good if g[1]), default=None)
            e = propose(s, 20, executable=True)
            assert score(s, e) == first, (s, e, first)
            if best and first is None:
                note("noorder")
                assert e["reason"] == "no executable order"
        rounded = score(s, propose(s, 20, peak_scale=1000))
        assert (rounded is None) == (best is None), s
        assert best is None or rounded[:2] == best[:2] and rounded[2] <= best[2]+F(len(vms), 1000), (s, rounded, best)
        if good and len(good) < 30 and many:
            many -= 1
            plans = [(score(s, x), tuple(x["plan"]["assign"].get(v) for v in vms)) for x in propose_many(s, 99, 20)]
            each = {}
            for g, _, t in good:
                each[t] = min(g, each.get(t, g))
            assert [x for x, _ in plans] == sorted(each.values()) and len({t for _, t in plans}) == len(plans), s
        x = explain(s, 20)
        if near:
            fewest = min(n for n, _ in near)
            assert "raise_limits" in x, (s, x, near)
            assert len(x["raise_limits"]) == fewest and x["fewest"], (s, x, near)
            if x["relative_optimal"]:
                def measure(values):
                    if x["relative_mode"] == "millionths":
                        return sum(ceil(f*1_000_000) for f in values.values())
                    return sum(values.values())
                a = {v: x["plan"]["assign"].get(v) for v in vms}
                actual = judge(s, a, x["plan"]["retired"])[1]
                assert measure(actual) == min(measure(v) for n, v in near if n == fewest), (s, x, near)
            if fewest:
                note("relaxed")
        else:
            assert x["status"] == "infeasible_unverified", (s, x)
    return seen


@unittest.skipUnless(importlib.util.find_spec("ortools"), "install solve extra")
class Oracle(unittest.TestCase):
    def test_options(self):
        seen = run(Random(21), 150)
        for kind in ("feasible", "infeasible", "additional_certificate", "unplaced", "pool", "relaxed"):
            self.assertIn(kind, seen)


if __name__ == "__main__":
    unittest.main()
