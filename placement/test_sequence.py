"""Arrival limits and the difference between final and executed moves."""
import unittest

from isc_placement import Model, check, check_sequence, order, run_steps


def fleet():
    return dict(hosts={h: {"cpu": 2} for h in "abc"},
                vms={v: dict(current="a", demand={"cpu": 1}, service="api") for v in "pq"},
                existing_violations="no_worse")


ROUND_TRIP = [dict(vm="p", to="b"), dict(vm="p", to="a")]
DRAIN_RETURN = [dict(vm="p", to="b"), dict(vm="q", to="c"), dict(vm="p", to="a")]


class Sequence(unittest.TestCase):
    def test_independent_exchange_groups(self):
        # Only the last pair lacks room to move either VM first.
        s, plan = dict(hosts={}, vms={}), dict(assign={}, retired=[])
        for i in range(15):
            a, b = f"{i:02}a", f"{i:02}b"
            for src, dst in ((a, b), (b, a)):
                s["hosts"][src] = dict(cpu=1 if i == 14 else 2)
                s["vms"][src] = dict(current=src, eligible=[dst], demand={"cpu": 1}, service="api")
                plan["assign"][src] = dst
        self.assertIsNone(order(s, plan, budget=15))
        s["hosts"]["14a"]["cpu"] = 2
        steps = order(s, plan, budget=15)
        self.assertEqual(check_sequence(s, steps)["sequence_moves"], 30)
        with self.assertRaises(TimeoutError):  # a single budget across all groups
            order(s, plan, budget=14)

    def test_groups_with_retained_load_and_optional_vms(self):
        s = dict(hosts={h: {"cpu": 3 if h == "a" else 2} for h in "abcd"},
                 vms={h: dict(current=h, demand={"cpu": 1}, service="api") for h in "abcd"},
                 departure_credit={"cpu": 0})
        for v in ("new", "omitted"):
            s["vms"][v] = dict(optional=True, demand={"cpu": 1}, service="api")
        plan = dict(assign=dict(a="b", b="a", c="d", d="c", new="a"), retired=[])
        steps = order(s, plan)
        self.assertEqual(steps[-1], dict(vm="new", to="a"))
        receipt = check_sequence(s, steps)
        self.assertEqual(receipt["unplaced"], ["omitted"])
        self.assertEqual(receipt["loads"]["a"]["cpu"], "3")
        self.assertEqual(receipt["sequence_moves"], 4)

    def test_retained_load_on_detour(self):
        s = fleet() | dict(departure_credit={"cpu": 0}, objective={"peak_over": "changed_hosts"})
        del s["vms"]["q"]
        r = check_sequence(s, ROUND_TRIP)
        self.assertEqual((r["loads"]["a"]["cpu"], r["loads"]["b"]["cpu"]), ("2", "1"))
        self.assertEqual((r["peak"], r["overall_peak"], r["sequence_moves"]), ("1", "1", 2))
        s["hosts"]["a"]["cpu"] = 1
        with self.assertRaisesRegex(ValueError, "step 2: .* cpu capacity"):
            check_sequence(s, ROUND_TRIP)

    def test_overloaded_resource(self):
        s = fleet()
        s["hosts"]["a"]["cpu"] = 1
        check_sequence(s, [])
        # Even after both residents leave, a new arrival cannot use this resource.
        with self.assertRaisesRegex(ValueError, "step 3: .* cpu capacity"):
            check_sequence(s, DRAIN_RETURN)

    def test_overfull_service(self):
        s = fleet() | dict(service_caps={"api": 1})
        check_sequence(s, [])
        with self.assertRaisesRegex(ValueError, "step 3: .* api cap"):
            check_sequence(s, DRAIN_RETURN)

    def test_apart_pair(self):
        s = fleet() | dict(apart=[["p", "q"]])
        check_sequence(s, [])
        check_sequence(s, DRAIN_RETURN)     # q stayed away
        with self.assertRaisesRegex(ValueError, "step 2: .* must be apart"):
            check_sequence(s, ROUND_TRIP)

    def test_round_trip_cost(self):
        s = fleet()
        s["vms"]["p"]["move_cost"] = 7
        end = run_steps(Model(s), ROUND_TRIP)
        self.assertEqual(end, dict(p="a", q="a"))
        receipt = check_sequence(s, ROUND_TRIP)
        self.assertEqual(receipt, check(s, dict(assign=end, retired=[], steps=ROUND_TRIP)))
        self.assertEqual((receipt["moves"], receipt["cost"]), (0, 0))
        self.assertEqual((receipt["sequence_moves"], receipt["sequence_cost"]), (2, 14))
        with self.assertRaisesRegex(ValueError, "too many moves"):
            check_sequence(s | dict(max_moves=1), ROUND_TRIP)

    def test_initial_placement_then_swap(self):
        s = fleet()
        s["vms"]["p"].update(current=None, move_cost=3)
        receipt = check_sequence(s, [dict(vm="p", to="b"), dict(swap=["p", "q"])])
        self.assertEqual((receipt["moves"], receipt["cost"]), (1, 1))
        self.assertEqual((receipt["sequence_moves"], receipt["sequence_cost"]), (2, 4))

    def test_retired(self):
        s = fleet() | dict(retire=1)
        check_sequence(s, [], ("c",))
        for bad in ("c", None, {"c": True}):
            with self.assertRaisesRegex(ValueError, "wrong retired hosts"):
                check_sequence(s, [], bad)
