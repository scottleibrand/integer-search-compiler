"""The fast check of all time steps must agree with check() on a snapshot that has every time step."""
import random
import unittest
from collections import Counter
from decimal import Decimal
from fractions import Fraction

from isc_placement import Model, check
from isc_placement.failures import Aftermath, survive
from isc_placement.series import _receipt, at_steps, bare, broken, check_series, label, peaks, whole
from isc_placement.tape import Tape

STEPS = 5


def fleet(g):
    hosts = [f"h{i}" for i in range(g.randint(2, 4))]
    small, timed = g.choice([1, 1, Decimal("0.5"), Decimal("0.3")]), g.random() < .5

    def amount(top):
        return str(g.randint(0, top)*small)
    vms = {}
    for i in range(g.randint(2, 6)):
        vm = vms[f"v{i}"] = dict(service=g.choice("abc"), demand=dict(
            cpu=[amount(4) for _ in range(STEPS)], nic=[amount(3) for _ in range(STEPS)] if timed else amount(2), ram=g.randint(0, 3)))
        if g.random() < .85:
            vm["current"] = g.choice(hosts)
        elif g.random() < .5:
            vm["optional"] = True
    s = dict(hosts={h: dict(cpu=g.randint(5, 14), nic=g.randint(4, 9), ram=g.randint(4, 12)) for h in hosts}, vms=vms)
    if g.random() < .5:
        s["host_load"] = {h: dict(cpu=[amount(14) for _ in range(STEPS)]) for h in hosts if g.random() < .6}
    if g.random() < .5:
        s["existing_violations"] = "no_worse"
    if g.random() < .4:
        s["departure_credit"] = dict(cpu=g.choice(["0", "0.5", "0.6"]))
    for key in "end_limits", "arrival_limits":
        if g.random() < .4:
            s[key] = {h: dict(cpu=g.randint(4, 12)) for h in hosts if g.random() < .7}
    if g.random() < .5:
        s["service_caps"] = dict(a=g.randint(1, 3))
    if g.random() < .3:
        s["objective"] = dict(over="changed_hosts")
    if g.random() < .6:
        f = s["host_failure"] = {}
        if g.random() < .7:
            f["takeover"] = {x: g.choice([["cpu"], ["nic", "cpu"], ["ram"]]) for x in g.sample("abc", g.randint(1, 2))}
        f["others"] = g.choice(["restart", "down"])
        if g.random() < .5:
            f["limits"] = {h: dict(cpu=g.randint(6, 16)) for h in hosts if g.random() < .7}
        if g.random() < .5:
            f["hosts"] = g.sample(hosts, 1)
    return s


def plan(g, s):
    hosts, a = sorted(s["hosts"]), {}
    for v, vm in s["vms"].items():
        a[v] = vm.get("current") if vm.get("current") and g.random() < .6 else g.choice(hosts)
        if vm.get("optional") and g.random() < .4:
            del a[v]
    p = dict(assign=a, retired=[])
    if g.random() < .6:
        todo = [v for v in a if a[v] != s["vms"][v].get("current")]
        g.shuffle(todo)
        steps, at = [], {v: vm.get("current") for v, vm in s["vms"].items()}
        while todo:
            v = todo.pop()
            u = next((u for u in todo if at[u] == a[v] and at[v] == a[u] and at[v]), None)
            if u and g.random() < .7:
                todo.remove(u)
                steps.append(dict(swap=[v, u]))
            else:
                steps.append(dict(vm=v, to=a[v]))
        p["steps"] = steps
    return p


def loose(g, s):
    """Often a plan breaks many rules. Give most hosts room, so that one rule at one time step decides."""
    for row in s["hosts"].values():
        for r in row:
            row[r] += g.choice([0, 4, 10])
    return s


class Tapes(unittest.TestCase):
    def test_agrees_with_check(self):
        g, seen = random.Random(5), Counter()
        for _ in range(1500):
            s = loose(g, fleet(g))
            try:
                Model(at_steps(s))
            except ValueError:
                continue
            p = plan(g, s)
            entire = whole(s, p)
            if "host_failure" in s and g.random() < .5:     # Given homes, right or wrong.
                react = Model(at_steps(s)).failure
                p["recovery"] = {f: {v: g.choice(sorted(set(s["hosts"])-{f})) for v, h in entire["assign"].items()
                                     if h == f and v in s["vms"] and react.starts(s["vms"][v]["service"])}
                                 for f in react.hosts}
                entire = whole(s, p)
            try:
                slow = check(at_steps(s), entire)
            except ValueError as e:
                slow = str(e)
            if type(slow) is str and "found no room" in slow:
                continue
            try:
                fast = check_series(s, p)
            except ValueError as e:
                fast = str(e)
            self.assertEqual(type(slow), type(fast), (s, p, slow, fast))
            if type(slow) is str:
                seen["refused"] += 1
                seen["refused at a later step"] += "time step 0" not in fast
                seen["after a failure"] += " fails: " in slow
                for t, why in broken(s, p).items() if "host_failure" not in s or "recovery" in p else ():
                    if t:       # The very time step that is named breaks a rule.
                        with self.assertRaises(ValueError, msg=(s, p, t, why)):
                            check(at_steps(s, {t}), entire)
                continue
            seen["accepted"] += 1
            self.assertEqual(slow["peak"], fast["peak"], (s, p))
            self.assertEqual(peaks(s, bare(s, p)), fast["peaks"], (s, p))
            brief = _receipt(s, p, Tape(s), brief=True)
            self.assertEqual({k: x for k, x in fast.items() if k != "host_failures"}, brief)
            for f, row in slow.get("host_failures", {}).items():
                if "recovery" in p and "tightest" in row:
                    seen["tightest"] += 1
                    mine = fast["host_failures"][f]["tightest"]
                    self.assertEqual(*(Fraction(x["load"])/(Fraction(x["limit"]) or 1) for x in (row["tightest"], mine)), (s, p, f))
        for what in "accepted", "refused", "refused at a later step", "after a failure", "tightest":
            self.assertGreater(seen[what], 50, seen)

    def test_search_judges_failures_like_check(self):
        g, seen = random.Random(6), Counter()
        for _ in range(9000):
            s = loose(g, fleet(g))
            try:
                m = Model(at_steps(s, {0}))
            except ValueError:
                continue
            p = whole(s, plan(g, s))
            p = {k: x for k, x in p.items() if k in ("assign", "retired")}
            try:
                check(at_steps({k: x for k, x in s.items() if k != "host_failure"}, {0}), p)
            except ValueError:
                continue
            for f in m.failure.hosts if m.failure else ():
                try:
                    slow = survive(m, p["assign"], [], f)[1]
                    slow = {v for v, h in p["assign"].items() if h == f and v in slow["assign"]}
                except ValueError as e:
                    slow = str(e)
                try:
                    fast = set(Aftermath(m, p["assign"], []).fail(f))
                except ValueError as e:
                    fast = str(e)
                self.assertEqual(type(slow), type(fast), (s, p, f, slow, fast))
                seen[type(slow)] += 1
        self.assertGreater(min(seen[set], seen[str]), 100, seen)


if __name__ == "__main__":
    unittest.main()
