"""Every placement option against enumeration that restates the rules without the checker."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, lcm
from random import Random
import importlib.util
import unittest

from isc_placement.certify import certify
from isc_placement import _order, check, check_sequence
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


def extend(rng, s):
    """Add the options that sample() leaves out."""
    s["departure_credit"] = {} if s["pools"] else {
        r: rng.choice([0, "0.5", "0.25", 1]) for r in RESOURCES if rng.random() < .5}
    s["max_moves_by_service"] = {k: rng.randrange(2) for k in "01" if rng.random() < .3}
    for row in s["pools"].values():
        row["redistribute"] = rng.choice(["equal", "proportional", ["equal", "proportional"]])
    if not s["pools"] and rng.random() < .6:
        s["soft_limits"] = {h: {r: rng.choice([0, 1, 2, 3, "3.5", 4]) for r in RESOURCES if rng.random() < .6}
                            for h in s["hosts"]}
        if rng.random() < .5:
            s["hard_limits"] = {h: {r: x for r in row if (x := rng.choice(range(1, 7))) and
                                    F(row[r]) <= x <= F(s["hosts"][h][r])} for h, row in s["soft_limits"].items()}
    if rng.random() < .4:
        s["end_limits"] = {h: {r: rng.choice([0, 2, 3, "3.5", "4.25", 5, 6, 8]) for r in RESOURCES if rng.random() < .5}
                           for h in s["hosts"] if rng.random() < .6}
    if not s["pools"] and rng.random() < .3:
        s["arrival_limits"] = {h: {r: rng.choice([0, 2, 3, "3.5", 5, 6]) for r in RESOURCES if rng.random() < .6}
                               for h in s["hosts"] if rng.random() < .7}
    return racks(rng, s) if rng.random() < .5 else s


def racks(rng, s):
    """Add one or two kinds of failure domain with caps."""
    s["domains"] = {k: {h: rng.choice("xy") for h in s["hosts"]} for k in rng.choice([["rack"], ["rack", "power"]])}
    s["domain_caps"] = {k: {j: rng.randrange(3) for j in "01" if rng.random() < .7} for k in s["domains"]}
    return s


def zones(s):
    """(service, cap, online hosts) of each capped domain."""
    return [(k, cap, {h for h in s["hosts"] if row[h] == z and h not in s["offline"]})
            for kind, row in s.get("domains", {}).items() for k, cap in s["domain_caps"].get(kind, {}).items()
            for z in set(row.values())]


def walk(s, a, steps, retired):
    """Whether moving each VM once in this order respects every rule on the way. No swaps."""
    hosts, vms = s["hosts"], s["vms"]
    on = {h: {v for v in vms if vms[v]["current"] == h} for h in hosts}
    size = {v: {r: F(vms[v]["demand"][r]) for r in RESOURCES} for v in vms}
    start = {h: {r: sum(size[v][r] for v in on[h]) for r in RESOURCES} for h in hosts}
    load = {h: dict(row) for h, row in start.items()}
    no_worse = s["existing_violations"] == "no_worse"
    count = {(h, k): sum(vms[v]["service"] == k for v in on[h]) for h in hosts for k in s["service_caps"]}
    for v in steps:
        h, src, k = a[v], vms[v]["current"], vms[v]["service"]
        if h in retired or h in s["offline"] or h not in vms[v]["eligible"]:
            return False
        for r in RESOURCES:
            cap, x = F(hosts[h][r]), size[v][r]
            if x and (load[h][r]+x > cap or (no_worse and start[h][r] > cap)):
                return False
            most = s.get("arrival_limits", {}).get(h, {}).get(r)
            if x and src is not None and most is not None and load[h][r]+x > F(most):
                return False
            soft = s.get("soft_limits", {}).get(h, {}).get(r)
            if soft is not None and load[h][r]+x > F(soft):
                if src is None or src in s["offline"] or not cap or not F(hosts[src][r]):
                    return False
                was = load[src][r]/F(hosts[src][r])
                left = (load[src][r]-x*F(s["departure_credit"].get(r, 1)))/F(hosts[src][r])
                there = (load[h][r]+x)/cap
                if not (max(left, there) < was and load[h][r]+x < F(s.get("hard_limits", {}).get(h, {}).get(r, cap))):
                    return False
        if k in s["service_caps"] and (sum(vms[u]["service"] == k for u in on[h]) >= s["service_caps"][k] or
                                       (no_worse and count[h, k] > s["service_caps"][k])):
            return False
        if any(v in pair and set(pair)-{v} <= on[h] for pair in s["apart"]):
            return False
        for service, cap, hs in zones(s):
            if k == service and h in hs and src not in hs and (
                    sum(vms[u]["service"] == k for g in hs for u in on[g]) >= cap or
                    no_worse and sum(vms[u]["service"] == k and vms[u]["current"] in hs for u in vms) > cap):
                return False
        for r in RESOURCES:
            load[h][r] += size[v][r]
            if src:
                load[src][r] -= size[v][r]*F(s["departure_credit"].get(r, 1))
        on[h].add(v)
        if src:
            on[src].remove(v)
    return True


def judge(s, a, retired):
    """None if a hard rule fails, else (score, limits exceeded as {key: relative increase})."""
    ways = {w: 0 for row in s["pools"].values()
            for w in ([row.get("redistribute", "equal")] if type(row.get("redistribute", "equal")) is str
                      else row["redistribute"])} or ["equal"]
    found = [judge_split(s, a, retired, way) for way in ways]
    if None in found:
        return None
    lost, cost, _ = found[0][0]
    over = {}
    for _, more in found:
        for k, x in more.items():
            over[k] = max(x, over.get(k, 0))
    return (lost, cost, max(row[2] for row, _ in found)), over


def judge_split(s, a, retired, way):
    hosts, vms, no_worse = s["hosts"], s["vms"], s["existing_violations"] == "no_worse"
    here = {v: h for v, h in a.items() if h}
    old = {v: {r: F(row["demand"][r]) for r in RESOURCES} for v, row in vms.items()}
    size = {v: dict(d) for v, d in old.items()}
    for service, row in s["pools"].items():
        rule = row.get("redistribute", "equal")
        use = rule if isinstance(rule, str) else way if len(rule) > 1 else rule[0]
        members = [v for v in vms if vms[v]["service"] == service]
        left = [v for v in members if v in here]
        if len(members)-len(left) != row["remove"] or any(v not in here and not vms[v]["current"] for v in members):
            return None
        for r in RESOURCES:
            whole, kept = sum(old[u][r] for u in members), sum(old[u][r] for u in left)
            if use == "proportional" and whole and not kept:
                return None
            for v in members:
                size[v][r] = whole/len(left) if use == "equal" else old[v][r]*whole/kept if kept else F(0)
    if any(h not in vms[v]["eligible"] or h in s["offline"] or h in retired for v, h in here.items()):
        return None
    if any(all(a[v] == h for v, h in row.items()) for row in s["forbidden_assignments"]):
        return None
    for service, cap, hs in zones(s):
        was = {v for v in vms if vms[v]["service"] == service and vms[v]["current"] in hs}
        now = {v for v in here if vms[v]["service"] == service and here[v] in hs}
        if now-was if no_worse and len(was) > cap else len(now) > cap:
            return None
    over, moved = {}, [v for v in here if vms[v]["current"] not in (None, here[v])]
    touched, peak = set(), F(0)
    def final(h, r):
        gone = [v for v in vms if vms[v]["current"] == h != here.get(v)] if h not in retired else []
        return (sum(size[v][r] for v in here if here[v] == h) +
                sum(old[v][r] for v in gone)*(1-F(s["departure_credit"].get(r, 1))))
    if len(moved) > s["max_moves"]:
        over["max_moves"] = F(len(moved)-s["max_moves"], max(1, s["max_moves"]))
    for k, most in s.get("max_moves_by_service", {}).items():
        n = sum(vms[v]["service"] == k for v in moved)
        if n > most:
            over["max_moves_by_service", k] = F(n-most, max(1, most))
    for h in hosts:
        now = {v for v in here if here[v] == h}
        was = {v for v in vms if vms[v]["current"] == h}
        if now != was or any(size[v] != old[v] for v in now):
            touched.add(h)
        for r in RESOURCES:
            cap = F(hosts[h][r])
            before, after = sum(old[v][r] for v in was), final(h, r)
            worse = after > cap
            if no_worse and before > cap:       # A raise has to clear the starting load too.
                worse = (not cap and after) or after > before or any(size[v][r] for v in now-was)
                after = max(after, before)
            most, end = s.get("end_limits", {}).get(h, {}).get(r), final(h, r)
            if h in s["offline"] or most is None or end <= F(most):
                most = None
            if (worse or most is not None) and h not in s["offline"]:
                if not cap or most is not None and not F(most):
                    # The tie break prices a zero capacity in integer model units.
                    # Partial credit and soft ceilings can refine that unit.
                    amounts = [F(row[r]) for row in [*hosts.values(), *old.values(), *size.values()]]
                    keep = 1-F(s["departure_credit"].get(r, 1))
                    amounts.extend(d[r]*keep for d in size.values())
                    amounts.extend(F(row[r]) for row in s.get("soft_limits", {}).values() if r in row)
                    amounts.extend(F(row[r]) for g, row in s.get("end_limits", {}).items() if r in row and g not in s["offline"])
                    unit = lcm(*(x.denominator for x in amounts))
                if worse:
                    over["capacity", h, r] = (after-cap)/(cap or F(1, unit))
                if most is not None:
                    over["end", h, r] = (end-F(most))/(F(most) or F(1, unit))
        for service, cap in s["service_caps"].items():
            n = {v for v in now if vms[v]["service"] == service}
            b = {v for v in was if vms[v]["service"] == service}
            excused = no_worse and len(b) > cap and h not in s["offline"]
            if n-b if excused else len(n) > cap:
                k = "cap", service
                most = max(len(n), len(b)) if excused else len(n)
                over[k] = max(over.get(k, 0), F(most-cap, max(1, cap)))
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


def run(rng, cases, many=20, new=False):
    """Compare on random snapshots. With new, include the options that extend() adds."""
    seen = {}
    def note(k):
        seen[k] = seen.get(k, 0)+1
    for _ in range(cases):
        s = extend(rng, sample(rng)) if new else sample(rng)
        soft = s.get("soft_limits") or s.get("arrival_limits")
        split = any(row.get("redistribute", "equal") != "equal" for row in s["pools"].values())
        vms, pools = s["vms"], s["pools"]
        online = [h for h in s["hosts"] if h not in s["offline"]]
        choices = [list(s["hosts"])+[None]*(("optional" in row) or (row["service"] in pools and bool(row["current"])))
                   for row in vms.values()]
        good, near, cuts = [], [], []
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
                    movers = [v for v in plan["assign"] if a[v] != vms[v]["current"]]
                    for p in permutations(movers):
                        try:
                            check_sequence(s, [dict(vm=v, to=a[v]) for v in p], retired)
                            passed = True
                        except ValueError:
                            passed = False
                        assert passed == walk(s, a, p, retired), (s, plan, p)
                        direct = direct or passed
                    steps, cut = _order(s, plan)
                    assert (steps is not None) == direct, (s, plan)
                    if cut:
                        cuts.append(cut)
                good.append((want, direct, t))
        for cut in cuts:     # Nothing with an order may be ruled out.
            assert not any(direct and all(dict(zip(vms, t))[v] == h for v, h in cut.items())
                           for _, direct, t in good), (s, cut)
            if len(cut) < len(vms):
                note("small_cut")
        best = min((g[0] for g in good if g[1] or not soft), default=None)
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
            if c.get("minimum_cost"):
                note("minimum_cost")
            if c.get("optimal"):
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
        assert best is None or rounded[:2] == best[:2] and rounded[2] <= best[2]+F(len(vms)*(1+new), 1000), (s, rounded, best)
        if good and len(good) < 30 and many and not soft:
            many -= 1
            plans = [(score(s, x), tuple(x["plan"]["assign"].get(v) for v in vms)) for x in propose_many(s, 99, 20)]
            each = {}
            for g, _, t in good:
                each[t] = min(g, each.get(t, g))
            assert [x for x, _ in plans] == sorted(each.values()) and len({t for _, t in plans}) == len(plans), s
        if split:
            note("split")
            continue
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


def mixed_pools(rng, cases):
    """Enumerate all legal removal pairs and destinations independently of CP-SAT."""
    feasible = 0
    for _ in range(cases):
        hosts = {h: dict(cpu=rng.randrange(2, 16), ram=1) for h in "abc"}
        vms = {}
        for v in "uvxyz":
            src = rng.choice("abc")
            vms[v] = dict(current=src, demand=dict(cpu=rng.randrange(8), ram=0),
                          eligible=[src] if rng.random() < .65 else list("abc"),
                          service="s" if v in "uv" else "t", move_cost=rng.randrange(3))
        s = dict(hosts=hosts, vms=vms, service_caps={}, apart=[], offline=[], retire=0, max_moves=5,
                 forbidden_assignments=[], departure_credit={}, existing_violations=rng.choice(["forbid", "no_worse"]),
                 objective=dict(peak_over=rng.choice(["all_hosts", "changed_hosts"]), peak_resources=["cpu"]),
                 pools=dict(s=dict(remove=1, redistribute="proportional"),
                            t=dict(remove=1, redistribute=["equal", "proportional"])))
        good = []
        for gone in product("uv", "xyz"):
            kept = [v for v in vms if v not in gone]
            for choices in product(*(vms[v]["eligible"] for v in kept)):
                assign = dict(zip(kept, choices))
                verdict = judge(s, dict.fromkeys(gone) | assign, [])
                plan = dict(assign=assign, retired=[], removed=list(gone))
                try:
                    got = score(s, dict(status="feasible", receipt=check(s, plan)))
                except ValueError:
                    got = None
                want = verdict[0] if verdict and not verdict[1] else None
                assert got == want, (s, plan, got, want)
                if want is not None:
                    good.append(want)
        result = propose(s)
        assert score(s, result) == min(good, default=None), (s, result, good)
        if good:
            assert result["proven_optimal"] and result["objectives"][-1]["at_least"] == str(min(good)[2])
            certify(s, result["plan"])
            feasible += 1
        else:
            assert result["status"].startswith("infeasible"), result
    return feasible, cases-feasible


@unittest.skipUnless(importlib.util.find_spec("ortools"), "install solve extra")
class Oracle(unittest.TestCase):
    def test_mixed_pools(self):
        feasible, impossible = mixed_pools(Random(20516), 20)
        self.assertTrue(feasible and impossible)

    def test_options(self):
        seen = run(Random(21), 150)
        for kind in ("feasible", "infeasible", "additional_certificate", "unplaced", "pool", "relaxed"):
            self.assertIn(kind, seen)

    def test_new_options(self):
        seen = run(Random(24), 300, new=True)
        for kind in ("feasible", "infeasible", "unplaced", "split", "relaxed", "small_cut"):
            self.assertIn(kind, seen)


if __name__ == "__main__":
    unittest.main()
