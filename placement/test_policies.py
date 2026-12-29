"""Violation policy, order, exclusions, costs and scale. Cases follow the reviewed feedback."""
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from isc_placement import Model, _order, check, check_sequence, order
from isc_placement.packing import verify
from isc_placement.proof import replay
from isc_placement.solve import Search, explain, propose, propose_many, shortage


def vm(ram, current=None, eligible=None, service="s", **more):
    row = dict(service=service, demand={"ram": ram}, **more)
    if current:
        row["current"] = current
    if eligible:
        row["eligible"] = eligible
    return row


def hosts(**ram):
    return {h: {"ram": x} for h, x in ram.items()}


OVER = dict(hosts=hosts(a=10, b=10), vms=dict(old=vm(12, "a", ["a"]), new=vm(2)))
CROSS = dict(hosts=hosts(a=10, b=10), vms=dict(
    p=vm(6, "a", ["b"]), q=vm(6, "b", ["a"]), r=vm(4, "a", ["a"]), t=vm(4, "b", ["b"])))
CROSSED = dict(assign=dict(p="b", q="a", r="a", t="b"), retired=[])


class Policy(unittest.TestCase):
    def refuse(self, why, f, *args):
        with self.assertRaisesRegex(ValueError, why):
            f(*args)

    def test_existing_violation(self):
        plan = dict(assign=dict(old="a", new="b"), retired=[])
        self.refuse("capacity", check, OVER, plan)
        s = OVER | dict(existing_violations="no_worse")
        self.assertIsNone(shortage(s))
        self.assertEqual(check(s, plan)["existing_violations"],
                         [dict(host="a", resource="ram", limit="10", start="12", end="12")])
        self.refuse("forbidden destination", check, s, dict(plan, assign=dict(old="a", new="a")))
        s["vms"] = dict(x=vm(1, "a", service="w"), y=vm(1, "a", service="w"), new=vm(1), z=vm(1, service="w"))
        s |= dict(service_caps={"w": 1}, apart=[["x", "y"]])
        a = dict(x="a", y="a", new="a", z="b")
        self.assertEqual(len(check(s, dict(plan, assign=a))["existing_violations"]), 2)
        self.refuse("forbidden destination", check, s, dict(plan, assign=a | dict(z="a")))
        self.refuse("apart", check, s | dict(service_caps={}), dict(plan, assign=a | dict(x="b", y="b")))

    def test_order(self):
        check(CROSS, CROSSED)
        self.assertIsNone(order(CROSS, CROSSED))
        for first, second in ["pq", "qp"]:
            self.refuse("step 1: .* capacity", check_sequence, CROSS,
                        [dict(vm=first, to=CROSSED["assign"][first]), dict(vm=second, to=CROSSED["assign"][second])])
        r = check_sequence(CROSS, [dict(swap=["p", "q"])])
        self.assertEqual((r["moves"], r["steps"]), (2, 1))
        # Taking a's free space with x first would strand y.
        s = dict(hosts=hosts(a=10, b=10, c=10), vms=dict(
            x=vm(5, "c", ["a"]), y=vm(5, "b", ["a"]), z=vm(6, "a", ["b"]), w=vm(4, "b", ["b"]), n=vm(4, None, ["c"])))
        plan = dict(assign=dict(x="a", y="a", z="b", w="b", n="c"), retired=[])
        self.assertIsNone(order(s, plan))
        s["hosts"]["a"]["ram"] = 11
        self.assertEqual([x["vm"] for x in order(s, plan)][:2], ["y", "z"])
        self.refuse("reach the assignment", check, s, dict(plan, steps=[]))

    def test_zero_capacity_is_a_hard_limit(self):
        s = dict(hosts=hosts(a=0, b=3), vms=dict(old=vm(1, "a"), idle=vm(0, "a")),
                 existing_violations="no_worse")
        self.refuse("capacity", check, s, dict(assign=dict(old="a", idle="a"), retired=[]))
        r = check(s, dict(assign=dict(old="b", idle="a"), retired=[]))
        self.assertEqual((r["peak"], r["moves"]), ("1/3", 1))
        self.assertEqual(r["existing_violations"][0]["end"], "0")
        s["vms"]["old"]["eligible"] = ["a"]
        self.assertEqual(shortage(s)["kind"], "capacity")

    def test_executable_flag_with_supplied_plan(self):
        # A final-state check must never silently satisfy a request to check steps.
        with tempfile.TemporaryDirectory() as d:
            s, p = Path(d)/"snapshot.json", Path(d)/"plan.json"
            s.write_text(json.dumps(CROSS))
            for plan, valid in [(CROSSED, False), (dict(CROSSED, steps=[dict(swap=["p", "q"])]), True)]:
                p.write_text(json.dumps(plan))
                r = subprocess.run([sys.executable, "-m", "isc_placement", s, p, "--executable"],
                                   capture_output=True, text=True, timeout=10)
                if valid:
                    self.assertEqual(r.returncode, 0, r.stderr)
                    self.assertEqual(json.loads(r.stdout)["steps"], 1)
                else:
                    self.assertEqual((r.returncode, r.stdout), (2, ""))
                    self.assertIn("explicit steps", r.stderr)

    def test_exclusions_and_moves(self):
        self.refuse("forbidden assignment", check, CROSS | dict(forbidden_assignments=[dict(p="b", q="a")]), CROSSED)
        check(CROSS | dict(forbidden_assignments=[dict(p="b", q="b")]), CROSSED)
        self.refuse("too many moves", check, CROSS | dict(max_moves=1), CROSSED)
        for row in [dict(max_moves=-1), dict(existing_violations="maybe"), dict(forbidden_assignments=[{}]),
                    dict(forbidden_assignments=[dict(p="nowhere")]), dict(vms=dict(p=vm(1, move_cost=1.5)))]:
            self.refuse("invalid", check, CROSS | row, CROSSED)


@unittest.skipUnless(importlib.util.find_spec("ortools"), "install solve extra")
class Domains(unittest.TestCase):
    """Two racks of two hosts. At most one web VM each."""
    S = dict(hosts=hosts(a=9, b=9, c=9, d=9), domains=dict(rack=dict(a="r1", b="r1", c="r2", d="r2")),
             domain_caps=dict(rack=dict(web=1)))

    def refuse(self, why, f, *args):
        with self.assertRaisesRegex(ValueError, why):
            f(*args)

    def test_rules(self):
        web = dict(service="web")
        s = self.S | dict(vms=dict(x=vm(1, "a", **web), y=vm(1, "c", **web), z=vm(1, "a")))
        check(s, dict(assign=dict(x="b", y="d", z="b"), retired=[]))
        self.refuse("rack r1: web cap", check, s, dict(assign=dict(x="a", y="b", z="a"), retired=[]))
        # Moves within a rack are free. Between racks each one has to wait for the other.
        check_sequence(s, [dict(vm="x", to="b"), dict(vm="y", to="d"), dict(vm="x", to="a")])
        self.refuse("web cap in rack r2", check_sequence, s, [dict(vm="x", to="d")])
        check_sequence(s, [dict(swap=["x", "y"])])
        traded = dict(assign=dict(x="c", y="a", z="a"), retired=[])
        self.assertIsNone(order(s, traded))
        self.assertEqual(_order(s, traded)[1], dict(x="c", y="a"))
        # A VM on an offline host counts toward no rack.
        gone = s | dict(offline=["c"])
        steps = order(gone, dict(assign=dict(x="d", y="b", z="a"), retired=[]))
        self.assertEqual(steps, [dict(vm="x", to="d"), dict(vm="y", to="b")])

    def test_existing_violation(self):
        web = dict(service="web")
        s = self.S | dict(vms=dict(x=vm(1, "a", **web), y=vm(1, "b", **web), z=vm(1, "c", **web)))
        stay = dict(assign=dict(x="a", y="b", z="c"), retired=[])
        self.refuse("rack r1: web cap", check, s, stay)
        s["existing_violations"] = "no_worse"
        self.assertEqual(check(s, stay)["existing_violations"], [
            dict(domain="rack", name="r1", service="web", limit=1, start=2, end=2)])
        check(s, dict(assign=dict(x="b", y="a", z="c"), retired=[]))       # within the rack
        # Both left, but z may still not enter.
        self.refuse("z: forbidden destination", check, s, dict(assign=dict(x="c", y="d", z="a"), retired=[]))

    def test_input(self):
        s = self.S | dict(vms={})
        for change in (dict(domains=dict(rack=dict(a="r1"))), dict(domains=dict(rack=dict(a=1, b=1, c=1, d=1))),
                       dict(domain_caps=dict(row=dict(web=1))), dict(domain_caps=dict(rack=dict(web=-1))),
                       dict(domain_caps=dict(rack=1))):
            self.refuse("domain", check, s | change, dict(assign={}, retired=[]))


class Solve(unittest.TestCase):
    def test_unlike_capacities(self):
        s = dict(hosts=hosts(**{f"h{i}": c for i, c in enumerate([1009, 1013, 1019, 1021, 1031, 1033])}), vms=dict(a=vm(10)))
        r = propose(s)
        self.assertEqual((r["solver_status"], r["peak_exact"], r["receipt"]["peak"]), ("OPTIMAL", False, "10/1033"))
        s["vms"]["a"]["demand"]["ram"] = 1033     # limits stay exact
        self.assertEqual(propose(s, peak_scale=7)["plan"]["assign"]["a"], "h5")
        gib = 2**30
        s = dict(hosts=hosts(a=512*gib-4097, b=768*gib-12289), vms={str(i): vm((i+1)*gib+i) for i in range(20)})
        self.assertEqual(propose(s)["solver_status"], "OPTIMAL")

    def test_existing_violation(self):
        self.assertEqual(propose(OVER)["status"], "infeasible")
        r = propose(OVER | dict(existing_violations="no_worse"))
        self.assertEqual(r["plan"]["assign"], dict(old="a", new="b"))

    def test_executable(self):
        self.assertEqual(propose(CROSS)["receipt"]["moves"], 2)
        r = propose(CROSS, executable=True)
        self.assertEqual((r["status"], r["reason"]), ("infeasible", "no executable order"))
        s = dict(CROSS, hosts=hosts(a=10, b=10, c=6), vms={k: dict(v) for k, v in CROSS["vms"].items()})
        s["vms"]["p"]["eligible"] = ["b", "c"]
        r = propose(s, executable=True)
        self.assertEqual(r["plan"]["assign"]["p"], "c")
        self.assertEqual(r["receipt"]["steps"], 2)

    def test_deadlock_is_ruled_out_once(self):
        """Unrelated VMs that move for free must not bring the same deadlock back."""
        s = dict(CROSS, hosts=CROSS["hosts"] | hosts(**{f"x{i}": 10 for i in range(5)}), vms=dict(CROSS["vms"]))
        for i in range(4):
            s["vms"][f"f{i}"] = vm(1, f"x{i}", [f"x{j}" for j in range(5)], move_cost=0)
        r = propose(s, 20, executable=True)
        self.assertEqual((r["solver_status"], r["reason"], r["rejected_without_order"]),
                         ("INFEASIBLE", "no executable order", 1))

    def test_next_plan(self):
        s = dict(hosts=hosts(a=10, b=20, c=40), vms=dict(n=vm(5)))
        self.assertEqual([r["plan"]["assign"]["n"] for r in propose_many(s)], ["c", "b", "a"])
        r = propose(s | dict(forbidden_assignments=[dict(n="c")]))
        self.assertEqual(r["plan"]["assign"]["n"], "b")

    def test_certificate(self):
        """No pair of VMs fits together. CP-SAT's word is not needed, even after a timeout."""
        s = dict(hosts=hosts(a=10, b=10), vms={k: vm(6) for k in "xyz"})
        r = propose(s)
        self.assertEqual((r["status"], r["certificate"]["minimum_hosts_lower"]), ("infeasible", 3))
        self.assertTrue(verify(s, r["certificate"]))
        with patch.object(Search, "run", return_value=("UNKNOWN", None, {})):
            r = propose(s)
            self.assertEqual((r["status"], r["solver_status"]), ("infeasible", "UNKNOWN"))
            self.assertEqual(propose(s | dict(vms=dict(x=vm(6))))["status"], "unknown")
        self.assertEqual(propose(s, 0)["status"], "unknown")

    def test_move_cost(self):
        s = dict(hosts=hosts(a=10, b=5), vms=dict(
            big=vm(5, "a", move_cost=1000), small=vm(5, "a", move_cost=10), new=vm(5, eligible=["a"])))
        r = propose(s)
        self.assertEqual((r["plan"]["assign"]["small"], r["receipt"]["cost"]), ("b", 10))
        self.assertEqual(propose(s | dict(max_moves=0))["status"], "infeasible")

    def test_balance(self):
        s = dict(hosts=hosts(a=10, b=10, c=10), vms=dict(x=vm(10, "a", ["a"]), y=vm(6, "b", ["b"]), new=vm(3)))
        r = propose(s | dict(objective=dict(peak_over="changed_hosts")))
        self.assertEqual((r["plan"]["assign"]["new"], r["receipt"]["peak"], r["receipt"]["overall_peak"]),
                         ("c", "3/10", "1"))
        for h, cpu in zip("abc", (9, 2, 5)):
            s["hosts"][h]["cpu"] = cpu
        for row in s["vms"].values():
            row["demand"]["cpu"] = 1
        r = propose(s | dict(objective=dict(peak_resources=["cpu"])))
        self.assertEqual((r["plan"]["assign"]["new"], r["receipt"]["peak"]), ("c", "1/2"))

    def test_partial(self):
        s = dict(hosts=hosts(a=10), vms=dict(m=vm(6, optional=True), n=vm(6, optional=True, priority=1)))
        r = propose(s)
        self.assertEqual((r["plan"]["assign"], r["receipt"]["unplaced"]), ({"n": "a"}, ["m"]))
        self.assertEqual(r["blocked"], {"m": {"a": "ram capacity"}})
        for v in "xyz":     # Priority beats number.
            s["vms"][v] = vm(3, optional=True)
        self.assertIn("n", propose(s)["plan"]["assign"])

    def test_unplaced_explanations(self):
        s = dict(hosts=hosts(a=10), vms=dict(x=vm(1, optional=True)))
        _, alternative = propose_many(s, limit=2)
        self.assertEqual(alternative["blocked"], {"x": {"a": "fits this plan"}})
        s = dict(hosts=hosts(a=1, b=2, c=3), vms=dict(x=vm(1, optional=True), old=vm(2, "a")),
                 offline=["b"], existing_violations="no_worse", forbidden_assignments=[dict(x="c")])
        r = propose(s)
        self.assertEqual(r["blocked"]["x"], dict(a="existing violation (no_worse)", b="offline",
                                                c="forbidden assignment"))

    def test_pool(self):
        s = dict(hosts=hosts(**{f"h{i}": 20 for i in range(6)}), pools={"web": dict(remove=2, redistribute="equal")},
                 vms={f"w{i}": vm(10, f"h{i}", service="web") for i in range(6)})
        s["vms"] |= dict(x=vm(4, "h1", ["h1"]), y=vm(5, "h4", ["h4"]))
        r = propose(s)
        self.assertEqual((r["plan"]["removed"], r["receipt"]["moves"], r["receipt"]["peak"]), (["w1", "w4"], 0, "3/4"))
        with self.assertRaisesRegex(ValueError, "redistribute"):
            propose(s | dict(pools={"web": dict(remove=2, redistribute="even")}))
        with self.assertRaisesRegex(ValueError, "pools"):
            propose(s, executable=True)

    def test_no_departure_credit(self):
        s = dict(hosts=hosts(a=10, b=20), vms=dict(
            go=vm(4, "a", ["b"]), stay=vm(5, "a", ["a"]), new=vm(4, eligible=["a"])))
        self.assertEqual(propose(s)["receipt"]["loads"]["a"]["ram"], "9")
        s["departure_credit"] = {"ram": 0}
        r = propose(s)
        self.assertEqual((r["status"], r["certificate"]["contradiction"]["kind"]), ("infeasible", "no_destination"))
        with self.assertRaisesRegex(ValueError, "a: ram capacity"):
            check(s, dict(assign=dict(go="b", stay="a", new="a"), retired=[]))
        self.assertEqual(explain(s)["raise_limits"],
                         [dict(limit="capacity", host="a", resource="ram", increase="3")])

    def test_explain(self):
        s = dict(hosts=hosts(a=10, b=11), vms={k: vm(6) for k in "xyz"})
        r = explain(s)
        self.assertEqual((r["raise_limits"], r["fewest"]),
                         ([dict(limit="capacity", host="b", resource="ram", increase="1")], True))
        s["hosts"]["b"]["ram"] = 12
        self.assertEqual(propose(s)["status"], "feasible")
        self.assertEqual(explain(s)["raise_limits"], [])
        self.assertEqual(explain(CROSS | dict(max_moves=1))["raise_limits"], [dict(limit="max_moves", increase=1)])
        self.assertEqual(explain(CROSS | dict(forbidden_assignments=[dict(p="b")]))["status"], "infeasible_unverified")

    def test_explain_precise_and_independent_limits(self):
        # Both options cost one rounded millionth, but host a needs half as much.
        s = dict(hosts=hosts(a=10_000_001, b=10_000_000), vms=dict(x=vm(10_000_002)))
        r = explain(s)
        self.assertTrue(r["relative_optimal"])
        self.assertEqual(r["relative_mode"], "exact")
        self.assertEqual(r["raise_limits"], [dict(limit="capacity", host="a", resource="ram", increase="1")])
        # API clients may reuse the very same dict to initialize identical hosts.
        s = dict(hosts=dict.fromkeys("ab", {"ram": 1}),
                 vms=dict(x=vm(3, eligible=["a"]), y=vm(2, eligible=["b"])))
        r = explain(s)
        self.assertEqual([row["increase"] for row in r["raise_limits"]], ["2", "1"])
        self.assertEqual(s["hosts"], hosts(a=1, b=1))
        self.assertEqual(r["receipt"], check(s | dict(hosts=hosts(a="3", b="2")), r["plan"]))

    def test_explain_large_and_optional(self):
        # Constructing all millionth-scale bounds up front used to overflow.
        s = dict(hosts=hosts(a=0, b=32*2**40), vms=dict(x=vm(16*2**40)))
        self.assertEqual(explain(s)["raise_limits"], [])
        s = dict(hosts=hosts(a=1), vms=dict(x=vm(2, optional=True)))
        r = explain(s)
        self.assertEqual(r["receipt"]["unplaced"], ["x"])
        self.assertEqual(r["blocked"], {"x": {"a": "ram capacity"}})

    def test_explain_scaling_fallback(self):
        caps = [1009, 1013, 1019, 1021, 1031, 1033, 1039]
        s = dict(hosts=hosts(**{str(i): c for i, c in enumerate(caps)}), vms=dict(x=vm(1040)))
        r = explain(s)
        self.assertEqual((r["fewest"], r["relative_mode"], r["relative_optimal"]), (True, "millionths", True))
        s["hosts"]["empty"] = {"ram": 0}
        s["vms"]["x"] = vm(16*2**40)
        r = explain(s)
        self.assertEqual((r["fewest"], r["relative_mode"], r["relative_optimal"]), (True, "skipped", False))
        self.assertEqual(len(r["raise_limits"]), 1)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_replay(self):
        pool = dict(hosts=hosts(a=30, b=30, c=30), pools={"w": dict(remove=1)}, objective=dict(peak_over="changed_hosts"),
                    vms={h: vm(10, h, service="w") for h in "abc"} | dict(z=vm(99, optional=True)))
        for s in (pool, dict(pool, vms={"n": vm(3), "m": vm(20, "a", ["a"])}, pools={})):
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp)/"Case.lean"
                path.write_text(replay(s, propose(s)["plan"]), encoding="utf-8")
                r = subprocess.run(["lean", path], capture_output=True, text=True, timeout=60)
                self.assertEqual(r.returncode, 0, r.stdout)
                self.assertNotIn("sorryAx", r.stdout)

    def test_known_moves(self):
        """The least number of moves is known even if the wide search has no time."""
        s = dict(hosts=hosts(a=10, b=10), vms=dict(x=vm(5, "a", move_cost=3), y=vm(5, "b", move_cost=2), n=vm(8)))
        r = propose(s)
        self.assertEqual((r["receipt"]["cost"], r["solver_bounds"]["cost"]), (2, 2))
        s = dict(hosts=hosts(a=10, b=10, c=10), retire=1,
                 vms=dict(x=vm(1, "a"), y=vm(1, "a"), z=vm(1, "b"), w=vm(1, "c"), v=vm(1, "c")))
        self.assertEqual(Search(Model(s)).repairs()[1], 1)
        s["pools"] = {"s": dict(remove=1)}
        self.assertEqual(Search(Model(s)).repairs()[1], 0)

    def test_scale(self):
        H, V = 60, 1200
        vms = {f"v{i}": dict(service=f"s{i % 40}", current=f"h{i % H}", demand=dict(cpu=1+i % 3, ram=5+i % 7))
               for i in range(V)}
        vms["new"] = dict(service="n", demand=dict(cpu=2, ram=9))
        s = dict(hosts={f"h{i}": dict(cpu=64, ram=256) for i in range(H)}, vms=vms,
                 service_caps={f"s{i}": 20 for i in range(40)})
        r = propose(s, 20)
        self.assertEqual((r["solver_status"], r["receipt"]["moves"]), ("OPTIMAL", 0))


if __name__ == "__main__":
    unittest.main()
