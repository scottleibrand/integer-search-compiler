"""Arrival limits and the difference between final and executed moves."""
import unittest

from isc_placement import Model, check, check_sequence, run_steps


def fleet():
    return dict(hosts={h: {"cpu": 2} for h in "abc"},
                vms={v: dict(current="a", demand={"cpu": 1}, service="api") for v in "pq"},
                existing_violations="no_worse")


ROUND_TRIP = [dict(vm="p", to="b"), dict(vm="p", to="a")]
DRAIN_RETURN = [dict(vm="p", to="b"), dict(vm="q", to="c"), dict(vm="p", to="a")]


class Sequence(unittest.TestCase):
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
