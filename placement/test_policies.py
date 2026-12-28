"""Violation policy, order, exclusions, costs and scale. Cases follow the reviewed feedback."""
import importlib.util
import unittest

from isc_placement import check, check_sequence, order
from isc_placement.solve import propose, propose_many, shortage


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

    def test_exclusions_and_moves(self):
        self.refuse("forbidden assignment", check, CROSS | dict(forbidden_assignments=[dict(p="b", q="a")]), CROSSED)
        check(CROSS | dict(forbidden_assignments=[dict(p="b", q="b")]), CROSSED)
        self.refuse("too many moves", check, CROSS | dict(max_moves=1), CROSSED)
        for row in [dict(max_moves=-1), dict(existing_violations="maybe"), dict(forbidden_assignments=[{}]),
                    dict(forbidden_assignments=[dict(p="nowhere")]), dict(vms=dict(p=vm(1, move_cost=1.5)))]:
            self.refuse("invalid", check, CROSS | row, CROSSED)


@unittest.skipUnless(importlib.util.find_spec("ortools"), "install solve extra")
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
        self.assertEqual((r["status"], r["reason"]), ("infeasible_unverified", "no executable order"))
        s = dict(CROSS, hosts=hosts(a=10, b=10, c=6), vms={k: dict(v) for k, v in CROSS["vms"].items()})
        s["vms"]["p"]["eligible"] = ["b", "c"]
        r = propose(s, executable=True)
        self.assertEqual(r["plan"]["assign"]["p"], "c")
        self.assertEqual(r["receipt"]["steps"], 2)

    def test_next_plan(self):
        s = dict(hosts=hosts(a=10, b=20, c=40), vms=dict(n=vm(5)))
        self.assertEqual([r["plan"]["assign"]["n"] for r in propose_many(s)], ["c", "b", "a"])
        r = propose(s | dict(forbidden_assignments=[dict(n="c")]))
        self.assertEqual(r["plan"]["assign"]["n"], "b")

    def test_unverified(self):
        s = dict(hosts=hosts(a=10, b=10), vms={k: vm(6) for k in "xyz"})
        self.assertEqual(propose(s)["status"], "infeasible_unverified")
        self.assertEqual(propose(s, 0)["status"], "unknown")

    def test_move_cost(self):
        s = dict(hosts=hosts(a=10, b=5), vms=dict(
            big=vm(5, "a", move_cost=1000), small=vm(5, "a", move_cost=10), new=vm(5, eligible=["a"])))
        r = propose(s)
        self.assertEqual((r["plan"]["assign"]["small"], r["receipt"]["cost"]), ("b", 10))
        self.assertEqual(propose(s | dict(max_moves=0))["status"], "infeasible_unverified")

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
