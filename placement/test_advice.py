"""Reasons for having no plan, what blocks an order, and the best balance for each number of moves."""
import importlib.util
import itertools
import unittest
from collections import Counter
from fractions import Fraction
from random import Random

from isc_placement import Model, State, check
from isc_placement.series import at_steps, check_series, propose_series, whole
from test_balance import fleet, goal
from test_policies import hosts, vm


@unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
class Reasons(unittest.TestCase):
    # x and y can only trade places, and neither host has room for both.
    STUCK = dict(hosts=dict(a=dict(cpu=10), b=dict(cpu=10)), vms=dict(
        x=dict(service="x", demand=dict(cpu=6), current="a", eligible=["b"]), y=dict(service="y", demand=dict(cpu=7), current="b", eligible=["a"])))

    def test_infeasible(self):
        from isc_placement.solve import propose, raised
        s = dict(hosts=hosts(a=10, b=10), vms=dict(x=vm(6, "a", ["a"]), y=vm(2, "b")), end_limits=dict(a=dict(ram=5)))
        r = propose(s, 5)
        self.assertEqual((r["status"], r["reason"]), ("infeasible", "a can end with 5 ram at most, and the 1 VMs that may go nowhere else need 6. "
                                                   "The current placement is over a limit already: a: ram 6 of 5 (end limit)"))
        s = dict(hosts=hosts(a=10, b=10), vms={v: vm(6) for v in "xy"} | dict(z=vm(5)))
        s["vms"]["z"]["demand"]["ram"] = 5
        r = propose(s | dict(hosts=hosts(a=10, b=10)), 5)
        self.assertIn("ram", r["reason"])
        s = dict(hosts=hosts(a=10, b=10), vms={v: vm(6) for v in "xy"} | dict(z=vm(6, "a")), max_moves=0, end_limits=dict(a=dict(ram=9)))
        s["vms"].pop("y")
        s["vms"]["x"]["eligible"] = ["a", "b"]
        s["vms"]["w"] = vm(3, "b")
        s["hosts"]["b"]["ram"] = 8
        r = propose(s, 5)
        self.assertTrue(r["status"].startswith("infeasible"))
        self.assertIn("At least this has to be raised", r["reason"])
        check(raised(s, r["raise_limits"]), propose(raised(s, r["raise_limits"]), 5)["plan"])
        r = propose(dict(hosts=hosts(a=10, b=10), vms={v: vm(1) for v in "xyz"}, apart=[["x", "y"], ["y", "z"], ["x", "z"]]), 5)
        self.assertIn("must be apart", r["reason"])
        r = propose(dict(hosts=hosts(a=10, b=10), vms=dict(x=vm(6, "a"), y=vm(6, "b")), host_failure=dict(others="restart")), 5)
        self.assertIn("take over", r["reason"])

    def test_every_infeasible_result_has_a_reason(self):
        from isc_placement.solve import propose, raised
        g, seen = Random(8), Counter()
        for _ in range(400):
            s = fleet(g)
            s["end_limits"] = {h: dict(cpu=g.randint(2, 6)) for h in s["hosts"] if g.random() < .6}
            r = propose(s, 5, executable=g.random() < .5)
            if not r["status"].startswith("infeasible"):
                continue
            self.assertTrue(r["reason"], (s, r))
            seen["none"] += 1
            if r.get("raise_limits"):
                seen["raised"] += 1
                bare = {k: x for k, x in s.items() if k != "host_failure"}
                self.assertEqual(propose(raised(bare, r["raise_limits"]), 5)["status"], "feasible", (s, r))
        self.assertGreater(min(seen["none"], seen["raised"]), 20, seen)

    def test_what_blocks_an_order(self):
        from isc_placement.solve import propose
        r = propose(self.STUCK, 5, executable=True)
        self.assertTrue(r["status"].startswith("infeasible"))
        found = r["fits_without_order"]
        self.assertEqual((found["steps"], found["blocked"]), ([], [dict(vm="x", to="b", why="cpu capacity", short=dict(cpu="3")),
                                                                  dict(vm="y", to="a", why="cpu capacity", short=dict(cpu="3"))]))
        s = self.STUCK | dict(vms={v: x | dict(demand=dict(cpu=[1, x["demand"]["cpu"], 2])) for v, x in self.STUCK["vms"].items()})
        r = propose_series(s, 5, executable=True)
        self.assertEqual(r["fits_without_order"]["blocked"][0], dict(
            vm="x", to="b", why="cpu capacity at time step 1", short=dict(cpu=dict(amount="3", time_step=1))))

    def test_better_balance_without_order(self):
        """The plan has an order. The better layout that has none is reported next to it."""
        from isc_placement.solve import propose
        s = dict(hosts=dict(a=dict(cpu=10, ram=10), b=dict(cpu=10, ram=10)), vms=dict(
            x=dict(service="x", demand=dict(cpu=6, ram=6), current="a"), y=dict(service="y", demand=dict(cpu=2, ram=6), current="b"),
            z=dict(service="z", demand=dict(cpu=2, ram=3), current="a", eligible=["a"])), objective=goal(cpu={}))
        self.assertGreater(propose(s, 5)["receipt"]["moves"], 0)
        r = propose(s, 5, executable=True)
        self.assertEqual((r["status"], r["receipt"]["moves"]), ("feasible", 0))
        self.assertTrue(r["fits_without_order"]["blocked"])
        self.assertTrue(all("ram" in row["short"] for row in r["fits_without_order"]["blocked"]))

    def test_partial_order_is_real(self):
        from isc_placement.advice import where_stuck
        g, seen = Random(3), 0
        for _ in range(3000):
            s = fleet(g)
            m = Model(s)
            plan = dict(assign={v: g.choice(m.allowed[v]) for v in m.vms if m.allowed[v]}, retired=[])
            r = where_stuck(m, plan)
            state = State(m)
            for step in r["steps"]:
                self.assertIsNone(state.problem(step["vm"], step["to"]))
                state.put(step["vm"], step["to"])
            for row in r["blocked"]:
                self.assertEqual(state.problem(row["vm"], row["to"]), row["why"])
                seen += 1
        self.assertGreater(seen, 200)


@unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
class Curve(unittest.TestCase):
    def test_every_layout(self):
        from isc_placement.curve import propose_curve
        g, seen = Random(12), Counter()
        for i in range(80):
            s = fleet(g)
            timed = i % 4 == 0
            if timed:
                for x in s["vms"].values():
                    x["demand"]["cpu"] = [g.randint(0, 5) for _ in range(3)]
            judge = check_series if timed else check
            best = {}
            for gone in itertools.combinations(s["hosts"], s.get("retire", 0)):
                for to in itertools.product(*(x.get("eligible", list(s["hosts"]))+[None]*x.get("optional", False) for x in s["vms"].values())):
                    try:
                        r = judge(s, dict(assign={v: h for v, h in zip(s["vms"], to) if h}, retired=list(gone)))
                    except ValueError:
                        continue
                    key = len(r.get("unplaced", [])), Fraction(r["balance"]["end"])
                    best[r["moves"]] = min(best.get(r["moves"], key), key)
            want, now = [], None
            for n in sorted(best):
                if now is None or best[n] < now:
                    now = best[n]
                    want.append((n, now))
            r = propose_curve(s, 20, 5)
            got = [(x["moves"], (len(x.get("unplaced", [])), Fraction(x["score"]))) for x in r["curve"]]
            self.assertEqual(got, want, (s, r))
            for x in r["curve"]:
                self.assertEqual(judge(s, x["plan"])["balance"], x["receipt"]["balance"])
                self.assertTrue(x["proven_optimal"] or x["moves"] == 0, (s, x))
            seen["rows"] += len(got) > 2
            if got:
                price = Fraction(s["objective"]["min_gain"])
                least = min(got, key=lambda x: x[1][0])[1][0]
                value = {x["moves"]: Fraction(x["score"])+price*x["cost"] for x in r["curve"] if len(x.get("unplaced", [])) == least}
                self.assertEqual(value[r["best"]], min(value.values()))
        self.assertGreater(seen["rows"], 10)

    def test_with_order(self):
        from isc_placement.curve import propose_curve
        s = dict(hosts=hosts(a=100, b=100, c=100), vms={f"v{i}": vm(10, "a") for i in range(8)}, objective=goal("0.06", ram={}), max_moves=4)
        r = propose_curve(s, 10, 9, executable=True)
        self.assertEqual([(x["moves"], x["score"], x.get("gain")) for x in r["curve"]],
                         [(0, "4/5", None), (1, "7/10", "1/10"), (2, "3/5", "1/10"), (3, "1/2", "1/10"), (4, "2/5", "1/10")])
        self.assertEqual((r["best"], r["tried"]), (4, [1, 2, 3, 4]))
        self.assertTrue(all(x["moves"] == len(x["plan"].get("steps", [])) for x in r["curve"]))
        with self.assertRaisesRegex(ValueError, "balance"):
            propose_curve({k: x for k, x in s.items() if k != "objective"}, 5)


if __name__ == "__main__":
    unittest.main()
