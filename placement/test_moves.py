"""Rules about single moves, and what a search returns when it cannot finish."""
import importlib.util
from time import monotonic
import unittest

from isc_placement import _deadlock, blocked, Model, check, check_sequence, order
from test_policies import hosts, vm


def go(v, h):
    return dict(vm=v, to=h)


class Soft(unittest.TestCase):
    """Soft 60, capacity 100. The destination d starts at 45."""
    def fleet(self, **more):
        return dict(hosts=hosts(s=100, t=100, d=100), soft_limits=dict(d=dict(ram=60)), vms=dict(
            here=vm(45, "d"), a=vm(20, "s"), b=vm(10, "s"), rest=vm(60, "s"),
            c=vm(10, "t"), other=vm(68, "t"))) | more

    def test_each_move_has_its_own_source(self):
        s = self.fleet()
        check_sequence(s, [go("a", "d")])
        with self.assertRaisesRegex(ValueError, "step 2: b to d: ram soft limit"):
            check_sequence(s, [go("a", "d"), go("b", "d")])       # 75 against a source at 70
        check_sequence(s, [go("a", "d"), go("c", "d")])           # 75 against a source at 78

    def test_hard_ceiling_is_independent_of_capacity(self):
        s = self.fleet(hard_limits=dict(d=dict(ram=80)))
        # 75/100 is cooler than the second source at 78/100. Normalizing
        # the destination by 80 instead would incorrectly reject this.
        check_sequence(s, [go("a", "d"), go("c", "d")])
        s["hard_limits"]["d"]["ram"] = 75
        with self.assertRaisesRegex(ValueError, "step 2: c to d: ram soft limit"):
            check_sequence(s, [go("a", "d"), go("c", "d")])
        for hard in (dict(d=dict(ram=101)), dict(d=dict(ram=59)), dict(s=dict(ram=80))):
            with self.assertRaisesRegex(ValueError, "hard_limits"):
                Model(self.fleet(hard_limits=hard))

    def test_bounds_are_strict(self):
        s = self.fleet()
        s["vms"]["c"], s["vms"]["other"] = vm(10, "t"), vm(65, "t")     # The source was at 75 too.
        with self.assertRaisesRegex(ValueError, "soft limit"):
            check_sequence(s, [go("a", "d"), go("c", "d")])
        s = dict(hosts=hosts(s=101, d=20), soft_limits=dict(d=dict(ram=5)), vms=dict(a=vm(20, "s"), b=vm(81, "s")))
        with self.assertRaisesRegex(ValueError, "soft limit"):          # Exactly full is not below hard.
            check_sequence(s, [go("a", "d")])

    def test_unknown_source(self):
        s = self.fleet()
        s["vms"]["new"] = vm(16)
        with self.assertRaisesRegex(ValueError, "soft limit"):
            check_sequence(s, [go("new", "d")])
        s["vms"]["new"] = vm(15)
        check_sequence(s, [go("new", "d")])
        with self.assertRaisesRegex(ValueError, "soft limit"):
            check_sequence(self.fleet(offline=["s"]), [go("a", "d")])

    def test_credit(self):
        # Without credit s stays at 90 after a leaves, so it never gets cooler.
        with self.assertRaisesRegex(ValueError, "soft limit"):
            check_sequence(self.fleet(departure_credit=dict(ram=0)), [go("a", "d")])
        r = check_sequence(self.fleet(departure_credit=dict(ram="0.25")), [go("a", "d")])
        self.assertEqual((r["loads"]["s"]["ram"], r["loads"]["d"]["ram"]), ("85", "65"))
        self.assertTrue(r["soft_limits_checked"])

    def test_order_matters(self):
        s = self.fleet()
        plan = dict(assign=dict(here="d", a="s", b="d", rest="s", c="d", other="t"), retired=[])
        self.assertFalse(check(s, plan)["soft_limits_checked"])
        self.assertEqual(len(order(s, plan)), 2)
        plan["assign"] |= dict(a="d", c="t")
        # b then a reaches 75 from a source at 80. The reverse reaches 75 from 70.
        self.assertEqual(order(s, plan), [go("b", "d"), go("a", "d")])


class Limits(unittest.TestCase):
    def test_moves_by_service(self):
        s = dict(hosts=hosts(a=9, b=9, c=9), max_moves_by_service=dict(control=1), vms=dict(
            p=vm(1, "a", service="control"), q=vm(1, "a", service="control"), r=vm(1, "a")))
        check(s, dict(assign=dict(p="b", q="a", r="b"), retired=[]))
        with self.assertRaisesRegex(ValueError, "too many moves of control"):
            check(s, dict(assign=dict(p="b", q="b", r="a"), retired=[]))
        with self.assertRaisesRegex(ValueError, "too many moves of control"):     # A detour counts twice.
            check_sequence(s, [go("p", "b"), go("p", "c")])

    def test_partial_credit(self):
        s = dict(hosts=hosts(a=10, b=10), departure_credit=dict(ram="0.5"),
                 vms=dict(x=vm(8, "a"), y=vm(6, "b", ["b"]), n=vm(6, eligible=["a"])))
        plan = dict(assign=dict(x="b", y="b", n="a"), retired=[])
        with self.assertRaisesRegex(ValueError, "b: ram capacity"):
            check(s, plan)
        s["hosts"]["b"] = dict(ram=14)
        self.assertEqual(check(s, plan)["loads"]["a"]["ram"], "10")

    def test_split(self):
        # Sizes 6, 3 and 3. Removing a 3 leaves 6+6 equally, but 8+4 in proportion.
        s = dict(hosts=hosts(a=7, b=7, c=7), pools=dict(web=dict(remove=1)), vms=dict(
            x=vm(6, "a", service="web"), y=vm(3, "b", service="web"), z=vm(3, "c", service="web")))
        plan = dict(assign=dict(x="a", y="b"), removed=["z"], retired=[])
        self.assertEqual(check(s, plan)["loads"]["a"]["ram"], "6")
        for ways in ("proportional", ["equal", "proportional"]):
            s["pools"]["web"]["redistribute"] = ways
            with self.assertRaisesRegex(ValueError, "a: ram capacity with proportional shares"):
                check(s, plan)
        s["hosts"] = hosts(a=8, b=6, c=7)
        r = check(s, plan)
        self.assertEqual({w: (x["a"]["ram"], x["b"]["ram"]) for w, x in r["loads_by_split"].items()},
                         dict(equal=("6", "6"), proportional=("8", "4")))
        s["vms"]["extra"] = vm(1, eligible=["a"], optional=True)
        self.assertEqual(blocked(s, plan)["extra"]["a"], "ram capacity with proportional shares")
        s["hosts"] = hosts(a=8, b=5, c=7)
        with self.assertRaisesRegex(ValueError, "b: ram capacity with equal shares"):
            check(s, plan)

    def test_removal_limit_precedes_product(self):
        from isc_placement.solve import Search
        from unittest.mock import patch
        s = dict(hosts=hosts(a=100), pools=dict(s=dict(remove=15, redistribute="proportional")),
                 vms={str(i): vm(1, "a") for i in range(30)})
        with patch("isc_placement.solve.product", side_effect=AssertionError("eager enumeration")):
            with self.assertRaisesRegex(ValueError, "over 500"):
                Search(Model(s))

    def test_smaller_cycle_survives_greedy_deletion(self):
        # Removing the earliest VM first would leave only the longer cycle.
        for first, second in (("ab", "xyz"), ("abc", "wxyz")):
            fleet = first+second
            s = dict(hosts=hosts(**{v: 10 for v in fleet}), vms={v: vm(6, v) for v in fleet})
            def cycle(group):
                return dict(zip(group, group[1:]+group[:1]))
            self.assertEqual(_deadlock(Model(s), cycle(first) | cycle(second)), cycle(first))

    def test_smallest_conflict(self):
        s = dict(hosts=hosts(a=10, b=10, c=50), vms=dict(
            p=vm(6, "a"), q=vm(6, "b"), i=vm(4, "a"), j=vm(4, "b"), k=vm(1, "c")))
        sent = dict(p="b", q="a", i="a", j="c", k="c")
        self.assertEqual(_deadlock(Model(s), sent), dict(p="b", q="a"))
        s["hosts"]["a"] = dict(ram=16)
        self.assertIsNone(_deadlock(Model(s), sent))


@unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
class Search(unittest.TestCase):
    def test_proportional_shortage(self):
        from isc_placement.solve import propose, shortage
        from isc_placement.certify import certify
        s = dict(hosts=hosts(a=2, b=80), pools=dict(s=dict(remove=1, redistribute="proportional")),
                 vms=dict(x=vm(1, "a", ["a"]), y=vm(9, "a", ["a"]), z=vm(50, "b", ["b"])))
        # Dropping x would overload a, but dropping y leaves a load of 20/17.
        witness = dict(assign=dict(x="a", z="b"), retired=[], removed=["y"])
        self.assertEqual(check(s, witness)["loads"]["a"]["ram"], "20/17")
        self.assertIsNone(shortage(s))
        self.assertNotEqual(certify(s)["status"], "infeasible")
        r = propose(s)
        self.assertEqual(r["plan"], witness)
        self.assertTrue(r["proven_optimal"])
        self.assertEqual(34*r["solver_bounds"]["peak"], 25*r["peak_scale"])

    def test_changed_hosts_depend_on_split(self):
        from isc_placement.solve import propose
        s = dict(hosts=hosts(a=8, b=12, c=18), pools=dict(s=dict(remove=1, redistribute=["equal", "proportional"])),
                 objective=dict(peak_over="changed_hosts"),
                 vms=dict(x=vm(8, "a", ["a"]), y=vm(2, "b", ["b"]), z=vm(0, "c", ["c"])))
        r = propose(s)
        self.assertEqual((r["plan"]["removed"], r["receipt"]["peak"]), (["z"], "5/8"))
        self.assertEqual(8*r["solver_bounds"]["peak"], 5*r["peak_scale"])

    def test_mixed_pool_rules(self):
        from isc_placement.solve import propose
        # x takes 5 under both rules. y takes 6 equally or 3 proportionally.
        # Neither x's raw load of 1 nor y's smaller share can justify capacity 10.
        s = dict(hosts=hosts(a=10, b=15), pools=dict(
            s=dict(remove=1, redistribute="proportional"),
            t=dict(remove=1, redistribute=["equal", "proportional"])),
            vms=dict(x=vm(1, "a", ["a"]), gone1=vm(4, "b", ["b"]),
                     y=vm(3, "a", ["a"], service="t"), z=vm(9, "b", ["b"], service="t"),
                     gone2=vm(0, "b", ["b"], service="t")))
        for v in ("gone1", "gone2"):
            s["vms"][v]["eligible"] = []
        self.assertTrue(propose(s)["status"].startswith("infeasible"))
        s["hosts"]["a"]["ram"] = 11
        r = propose(s)
        loads = r["receipt"]["loads_by_split"]
        self.assertEqual([loads[k]["a"]["ram"] for k in ("equal", "proportional")], ["11", "8"])
        self.assertEqual(r["receipt"]["peak"], "1")

    def test_ties_place_the_most(self):
        from isc_placement.solve import propose
        s = dict(hosts=hosts(a=6), vms=dict(big=vm(6, optional=True), x=vm(3, optional=True), y=vm(3, optional=True)))
        self.assertEqual(propose(s)["receipt"]["unplaced"], ["big"])

    def test_soft(self):
        from isc_placement.solve import propose
        s = dict(hosts=hosts(s=100, d=100), soft_limits=dict(d=dict(ram=60)), vms=dict(
            here=vm(45, "d", ["d"]), a=vm(20, "s"), b=vm(10, "s"), rest=vm(60, "s", ["s"]), n=vm(30, eligible=["s"])))
        r = propose(s)
        self.assertEqual(r["plan"]["steps"][:1], [go("a", "d")])
        self.assertTrue(r["proven_optimal"] and r["receipt"]["soft_limits_checked"])

    def test_keep_what_works(self):
        from isc_placement.solve import propose
        # n fits only if p and q swap, which has no direct order. m always fits.
        s = dict(hosts=hosts(a=10, b=10, c=3), vms=dict(
            p=vm(6, "a", ["a", "b"]), q=vm(7, "b", ["a", "b"]), i=vm(3, "a", ["a"]), j=vm(3, "b", ["b"]),
            n=vm(1, eligible=["b"], optional=True, priority=1), m=vm(3, eligible=["c"], optional=True)))
        r = propose(s, executable=True)
        self.assertEqual((r["rejected_without_order"], r["receipt"]["unplaced"]), (1, ["n"]))
        self.assertTrue(r["proven_optimal"])

    def test_part_of_a_plan(self):
        from isc_placement.solve import _reachable
        from isc_placement import Model
        # p and q could only swap. m needs r to leave c, and r needs t to leave d. u moves for no reason.
        s = dict(hosts=hosts(a=10, b=10, c=5, d=4, e=9), vms=dict(
            p=vm(6, "a"), q=vm(6, "b"), r=vm(3, "c"), t=vm(2, "d"), u=vm(1, "e"),
            n=vm(4, eligible=["a"], optional=True), m=vm(5, eligible=["c"], optional=True)))
        plan = dict(assign=dict(p="b", q="a", r="d", t="e", u="b", n="a", m="c"), retired=[])
        self.assertIsNone(order(s, plan))
        part = _reachable(Model(s), plan, dict(n=1, m=1), float("inf"))
        self.assertEqual(part["steps"], [go("t", "e"), go("r", "d"), go("m", "c"), go("n", "a")])
        self.assertEqual(check(s, part)["unplaced"], [])
        # A VM on an offline host has to leave, whether or not that helps a new VM.
        s["vms"]["w"] = vm(1, "f")
        s |= dict(hosts=s["hosts"] | hosts(f=9), offline=["f"])
        plan["assign"]["w"] = "e"
        part = _reachable(Model(s), plan, dict(n=1, m=1), float("inf"))
        self.assertIn(go("w", "e"), part["steps"])
        self.assertEqual(check(s, part)["unplaced"], [])

    def test_layout_search_leaves_time_to_order(self):
        """A layout search that runs to its limit must not cost every plan its order."""
        from isc_placement.solve import Search, propose
        from unittest.mock import patch
        from time import sleep
        s = dict(hosts=hosts(a=4, b=4), vms=dict(x=vm(3, "a"), n=vm(4, eligible=["a"], optional=True)))

        def slow(self, cuts, deadline, *args):
            sleep(max(0, deadline-monotonic()))
            return "FEASIBLE", dict(assign=dict(x="b", n="a"), retired=[]), {}
        with patch.object(Search, "run", slow):
            r = propose(s, 0.4, executable=True)
        self.assertEqual((r["receipt"]["unplaced"], r.get("order_timeouts")), ([], None))
        self.assertGreater(r["seconds"]["layouts"], r["seconds"]["ordering"])

    def test_fits_without_order(self):
        from isc_placement.solve import explain, propose
        s = dict(hosts=hosts(a=10, b=11), vms=dict(
            p=vm(7, "a"), q=vm(6, "b"), n=vm(4, eligible=["a"], optional=True)))
        r = propose(s, executable=True)      # n fits only once p and q have swapped.
        self.assertEqual(r["receipt"]["unplaced"], ["n"])
        self.assertEqual(r["fits_without_order"], dict(assign=dict(p="b", q="a", n="a"), retired=[], unplaced=[], steps=[], blocked=[
            dict(vm="p", to="b", why="ram capacity", short=dict(ram="2")), dict(vm="q", to="a", why="ram capacity", short=dict(ram="3"))]))
        s["vms"]["n"] = vm(4, eligible=["a"])
        r = explain(s)
        self.assertEqual((r["status"], r["raise_needed"], r["order"]), ("feasible", "no", "none"))

    def test_explain_with_a_plan(self):
        from isc_placement.solve import Search, explain
        from unittest.mock import patch
        s = dict(hosts=hosts(a=4, b=3), vms=dict(x=vm(3, "a"), n=vm(4, eligible=["a"])))
        plan = dict(assign=dict(x="b", n="a"), retired=[])
        with patch.object(Search, "build", side_effect=AssertionError("no search needed")):
            r = explain(s, plan=plan)
        self.assertEqual((r["raise_limits"], r["fewest"], r["order"]), ([], True, "found"))
        self.assertEqual(r["receipt"], check(s, r["plan"]))
        with self.assertRaisesRegex(ValueError, "capacity"):
            explain(s, plan=dict(assign=dict(x="a", n="a"), retired=[]))
        with patch.object(Search, "any_plan", return_value=("UNKNOWN", None)), \
                patch.object(Search, "build", side_effect=TimeoutError):
            r = explain(s)      # A raise that may not be needed says so.
        self.assertEqual((len(r["raise_limits"]), r["fewest"], r["raise_needed"]), (1, False, "unknown"))
        s["hosts"] = hosts(a=4, b=2)
        self.assertEqual(explain(s)["raise_needed"], "yes")

    def test_accept(self):
        from isc_placement.solve import propose
        s = dict(hosts=hosts(a=9, b=9, c=9), vms=dict(x=vm(1), y=vm(1)))
        seen = []

        def veto(plan, receipt):
            seen.append(plan["assign"])
            return plan["assign"]["x"] == "c" or dict(x=plan["assign"]["x"])
        r = propose(s, accept=veto)
        self.assertEqual((r["plan"]["assign"]["x"], r["rejected_by_accept"], len(seen)), ("c", 2, 3))
        r = propose(s, accept=lambda plan, receipt: False)
        self.assertEqual((r["status"], r["rejected_by_accept"]), ("infeasible_unverified", 9))
        self.assertEqual(r["reason"], "no plan passed every check")
        with self.assertRaisesRegex(ValueError, "part of the plan"):
            propose(s, accept=lambda plan, receipt: dict(x="nowhere"))

    def test_accept_can_depend_on_retirement(self):
        from isc_placement.solve import propose
        s = dict(hosts=hosts(a=1, b=1), retire=1, vms={})
        tried = []

        def different_host(plan, receipt):
            tried.append(plan["retired"])
            return tried[-1] != tried[0]

        r = propose(s, accept=different_host)
        self.assertEqual(len(tried), 2)
        self.assertEqual(r["plan"]["retired"], tried[1])
        self.assertEqual(r["receipt"], check(s, r["plan"]))

    def test_accept_can_depend_on_order(self):
        from isc_placement.solve import propose
        s = dict(hosts=hosts(a=1, b=1), vms=dict(x=vm(1, eligible=["a"]), y=vm(1, eligible=["b"])))
        seen = []

        def y_first(plan, receipt):
            self.assertEqual(receipt, check(s, plan))
            seen.append(plan["steps"][0]["vm"])
            plan["assign"].clear()     # The callback only owns its copy.
            return seen[-1] == "y"

        r = propose(s, accept=y_first)
        self.assertEqual(seen, ["x", "y"])
        self.assertEqual(r["plan"]["steps"], [go("y", "b"), go("x", "a")])
        self.assertEqual(r["receipt"], check(s, r["plan"]))
        for bad in ({"absent": None}, {}, "no", None):
            with self.assertRaisesRegex(ValueError, "accept must return"):
                propose(s, accept=lambda p, r: bad)

    def test_unfinished_veto_cannot_prove_impossibility(self):
        from isc_placement.solve import propose
        from unittest.mock import MagicMock, patch
        s = dict(hosts=hosts(a=2), vms=dict(x=vm(1), y=vm(1)))
        orders = MagicMock()
        orders.__next__.side_effect = TimeoutError
        with patch("isc_placement.solve._alternate_orders", return_value=orders):
            r = propose(s, accept=lambda p, r: False)
        self.assertEqual((r["status"], r["order_timeouts"]), ("unknown", 1))

    def test_avoid(self):
        from isc_placement.solve import propose
        s = dict(hosts=hosts(a=10, b=10), max_moves_by_service=dict(control=1), vms=dict(
            c1=vm(5, "a", service="control", move_cost=100), d1=vm(2, "a"), d2=vm(2, "a"), n=vm(4, eligible=["a"])))
        r = propose(s)
        self.assertEqual((r["plan"]["assign"]["c1"], r["receipt"]["moves"]), ("a", 2))
        s["vms"]["n"] = vm(6, eligible=["a"])
        self.assertEqual(propose(s)["receipt"]["cost"], 100)
        s["max_moves_by_service"]["control"] = 0
        self.assertEqual(propose(s)["status"], "infeasible")

    def test_gap(self):
        from isc_placement.solve import Search, propose
        from unittest.mock import patch
        s = dict(hosts=hosts(a=10, b=10), vms=dict(x=vm(6, "a"), y=vm(4, "a"), n=vm(4)))
        r = propose(s, peak_scale=10)
        self.assertEqual((r["solver_status"], r["proven_optimal"]), ("OPTIMAL", False))     # Rounded.
        self.assertEqual(r["objectives"][-1]["at_least"], "7/10")
        r = propose(s)
        self.assertTrue(r["proven_optimal"] and all(row["proven"] for row in r["objectives"]))
        self.assertEqual([row["name"] for row in r["objectives"]], ["cost", "peak"])
        plan = dict(assign=dict(x="b", y="a", n="a"), retired=[])
        with patch.object(Search, "run", return_value=("FEASIBLE", plan, dict(cost=0))):
            r = propose(s)
        self.assertFalse(r["proven_optimal"])
        self.assertEqual(r["objectives"], [dict(name="cost", value="1", at_least="0", proven=False),
                                           dict(name="peak", value="4/5", at_least=None, proven=False)])

    def test_stationary_fallback(self):
        from isc_placement.solve import propose, Search
        from unittest.mock import patch
        s = dict(hosts=hosts(a=2), vms=dict(x=vm(1, "a"), y=vm(2, optional=True)))
        with patch.object(Search, "build", side_effect=TimeoutError):
            r = propose(s, executable=True)
            self.assertEqual((r["status"], r["stopped"]), ("unknown", "time limit"))     # Not an answer.
            self.assertNotIn("plan", r)
            self.assertIn("ran out", r["reason"])
            self.assertEqual(r["unchanged"]["plan"], dict(assign=dict(x="a"), steps=[], retired=[]))
            self.assertEqual(r["unchanged"]["receipt"], check(s, r["unchanged"]["plan"]))
            self.assertNotIn("plan", propose(s, accept=lambda p, r: False))
            self.assertNotIn("plan", propose(s, _cuts=[dict(y=None)]))
            self.assertNotIn("plan", propose(s | dict(hosts=hosts(a=0))))

    def test_explain_before_solver(self):
        from isc_placement.solve import explain, Search
        from unittest.mock import patch
        s = dict(hosts=hosts(a=8, b=10), vms=dict(x=vm(8, "a"), y=vm(10, "b"), n=vm("1.5")))
        with patch.object(Search, "build", side_effect=TimeoutError):
            r = explain(s)
            self.assertFalse(r["fewest"] or r["relative_optimal"])
            self.assertEqual(r["raise_limits"], [dict(limit="capacity", host="b", resource="ram", increase="1.5")])
            self.assertEqual(r["receipt"], check(s | dict(hosts=hosts(a=8, b="11.5")), r["plan"]))
            r = explain(s | dict(apart=[["n", "y"]], service_caps=dict(s=1)))
            self.assertEqual(r["plan"]["assign"]["n"], "a")
            self.assertEqual(len(r["raise_limits"]), 2)
            protected = s | dict(hosts=hosts(a=7, b=9), existing_violations="no_worse")
            self.assertEqual(explain(protected)["status"], "unknown")
            self.assertEqual(explain(s | dict(forbidden_assignments=[dict(x="a")]))["status"], "unknown")

    def test_explain_without_proof(self):
        from isc_placement.solve import explain
        s = dict(hosts=hosts(**{f"h{i}": 10 for i in range(30)}),
                 vms={f"v{i}": vm(5, f"h{i%30}") for i in range(60)} | dict(n=vm(3)))
        r = explain(s, 10)
        self.assertEqual((r["status"], len(r["raise_limits"]), r["fewest"]), ("relaxed", 1, True))
        self.assertEqual((r["receipt"]["moves"], r["fewest_at_least"]), (0, 1))


if __name__ == "__main__":
    unittest.main()
