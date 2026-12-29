"""Regression tests for exact integer bounds, rounded objectives and timeouts."""
from importlib.util import find_spec
from itertools import product
from math import ceil
from fractions import Fraction
from itertools import chain, repeat
from unittest import TestCase, skipUnless
from unittest.mock import patch

from isc_placement import Model
from isc_placement.solve import Search, propose


def vm(demand, **options):
    return dict(service="s", demand=dict(cpu=demand), **options)


def hosts(**values):
    return {h: dict(cpu=value) for h, value in values.items()}


@skipUnless(find_spec("ortools"), "install solve extra")
class Bounds(TestCase):
    def test_retained_load_rounds_each_resident_once(self):
        v = dict(x=vm(1, current="a", eligible=["b"]), y=vm(1, current="a", eligible=["a"]))
        s = dict(hosts=hosts(a=10, b=10), vms=v, departure_credit=dict(cpu=0),
                 objective=dict(peak_over="changed_hosts"))
        r = propose(s, peak_scale=1)
        self.assertEqual((r["solver_bounds"]["peak"], r["receipt"]["peak"]), (2, "1/5"))
        self.assertEqual(Search(Model(s), 1).rank(r["plan"]), (0, 1, 2))
        v["y"]["eligible"] = ["b"]
        s["retire"] = 1
        r = propose(s)
        self.assertEqual(r["plan"]["retired"], ["a"])
        self.assertEqual(r["receipt"]["loads"]["a"]["cpu"], "0")

    def test_large_integer_bounds(self):
        from ortools.sat.python import cp_model
        cost, cap = 2**53+3, 2**56-2
        s = dict(hosts=hosts(a=0, b=cap), vms=dict(x=vm(cap-1, current="a", move_cost=cost)))
        expected = dict(cost=cost, peak=cap-1)
        self.assertEqual(propose(s)["solver_bounds"], expected)
        # Exercise the partial-search bound path using the same real integer response.
        with patch.object(cp_model.CpSolver, "status_name", return_value="FEASIBLE"):
            self.assertEqual(propose(s)["solver_bounds"], dict(cost=cost))

    def test_cost_once_per_move(self):
        # Repeating this coefficient across three eligible hosts used to overflow.
        cost = 2**61-2
        s = dict(hosts=hosts(a=1, b=2, c=2, d=2), vms=dict(
            x=vm(1, current="a", move_cost=cost),
            y=vm(1, current="a", move_cost=0),
            new=vm(1, eligible=["a"])))
        self.assertTrue(propose(s | dict(max_moves=1))["status"].startswith("infeasible"))
        r = propose(s | dict(max_moves=2))
        self.assertEqual((r["receipt"]["moves"], r["solver_bounds"]["cost"]), (2, cost))

    def test_priority_before_count_and_free_removal(self):
        v = dict(x=vm(2, current="a", move_cost=2**53+3), y=vm(2, current="b"))
        for k in ("high", "low1", "low2"):
            high = k == "high"
            v[k] = dict(service="new", optional=True, priority=1 if high else 0,
                        eligible=["a"], demand=dict(cpu=4 if high else 2))
        s = dict(hosts=hosts(a=4, b=4), vms=v, pools=dict(s=dict(remove=1)), max_moves=0)
        r = propose(s)
        self.assertEqual(r["plan"]["removed"], ["x"])
        self.assertEqual(r["receipt"]["moves"], 0)
        self.assertEqual(r["receipt"]["unplaced"], ["low1", "low2"])
        self.assertEqual(r["solver_bounds"], dict(unplaced=2, cost=0, peak=r["peak_scale"]))

    def test_priority_integer_bound(self):
        v = {str(i): vm(1, optional=True, priority=i, eligible=[]) for i in range(54)}
        r = propose(dict(hosts=hosts(a=1), vms=v))
        self.assertEqual(r["solver_bounds"]["unplaced"], 2**54-1)

    def test_pool_precision_and_changed_hosts(self):
        # New pool size is integral, but the old overloaded limit is fractional.
        v = dict(x=vm("1.25", current="a"), y=vm("0.75", current="b"))
        s = dict(hosts=hosts(a=1, b=4), vms=v, pools=dict(s=dict(remove=1)), max_moves=0,
                 existing_violations="no_worse", objective=dict(peak_over="changed_hosts"))
        search = Search(Model(s))
        self.assertEqual(Fraction(search.limit["a"][0], search.unit["cpu"]), Fraction(5, 4))
        r = propose(s)
        self.assertEqual(r["plan"]["removed"], ["x"])
        self.assertEqual(r["receipt"]["peak"], "1/2")  # y's demand changed in place
        self.assertEqual(r["solver_bounds"]["peak"]*2, r["peak_scale"])

    def test_changed_source_and_selected_resource(self):
        h = {k: dict(cpu=n, disk=1) for k, n in zip("abc", [1, 4, 10])}
        v = dict(x=vm(1, current="a"), y=vm(3, current="b", eligible=["c"]),
                 z=vm(2, current="b"))
        for k, row in v.items():
            row["demand"]["disk"] = int(k == "z")
        s = dict(hosts=h, vms=v, objective=dict(peak_over="changed_hosts", peak_resources=["cpu"]))
        r = propose(s)
        self.assertEqual(r["receipt"]["overall_peak"], "1")
        self.assertEqual(r["receipt"]["peak"], "1/2")  # b lost a VM
        self.assertEqual(r["solver_bounds"]["peak"]*2, r["peak_scale"])

    def test_rounded_peak(self):
        # Two held jobs on h0 must round individually, just like variable jobs.
        h = hosts(h0=1009, h1=1013, h2=1019, h3=1021, h4=1031, h5=1033)
        v = dict(a=vm(1, eligible=["h0"]), b=vm(1, eligible=["h0"]),
                 c=vm(7), d=vm(9), e=vm(13))
        for scale in (1, 7, None):
            r = propose(dict(hosts=h, vms=v), peak_scale=scale)
            self.assertFalse(r["peak_exact"])
            unit = scale or 1_000_000

            def score(a):
                loads = dict.fromkeys(h, 0)
                for k, dest in a.items():
                    loads[dest] += ceil(Fraction(v[k]["demand"]["cpu"]*unit, h[dest]["cpu"]))
                return max(loads.values())

            expected = min(score(dict(zip(v, dests))) for dests in
                           product(*(row.get("eligible", h) for row in v.values())))
            self.assertEqual(r["solver_bounds"]["peak"], expected)
            self.assertEqual(score(r["plan"]["assign"]), expected)

    def test_keep_incumbent(self):
        s = dict(hosts=hosts(a=2, b=1, c=3), vms=dict(x=vm(1, current="a"), y=vm(1)))
        search = Search(Model(s))
        local = dict(assign=dict(x="a", y="b"), retired=[])
        cheaper_peak = dict(assign=dict(x="a", y="c"), retired=[])
        extra_move = dict(assign=dict(x="c", y="c"), retired=[])
        self.assertIs(search.better(local, None), local)
        self.assertIs(search.better(local, extra_move), local)
        self.assertIs(search.better(cheaper_peak, local), cheaper_peak)
        self.assertIs(search.better(local, cheaper_peak), cheaper_peak)
        # A rounded objective can order plans differently from their true peaks.
        s = dict(hosts=hosts(a=10, b=5), vms=dict(x=vm(1, current="a"), y=vm(2)))
        shared = dict(assign=dict(x="a", y="a"), retired=[])
        self.assertIs(Search(Model(s)).better(shared, local), shared)
        self.assertIs(Search(Model(s), 1).better(shared, local), local)

    def test_uncertain_order(self):
        s = dict(hosts=hosts(a=2, b=3), vms=dict(x=vm(1, current="a")))
        with patch("isc_placement.solve._order", side_effect=chain([TimeoutError()], repeat(([dict(vm="x", to="b")], None)))):
            r = propose(s, executable=True)
        self.assertEqual(r["solver_status"], "FEASIBLE")
        self.assertEqual(r["order_timeouts"], 1)
        self.assertEqual(r["receipt"]["moves"], 1)
        self.assertEqual(r["solver_bounds"], {})  # skipped a valid zero-move plan
        self.assertFalse(r["proven_optimal"] or any(row["proven"] for row in r["objectives"]))
        with patch("isc_placement.solve._order", side_effect=TimeoutError):
            r = propose(s, executable=True)
        self.assertEqual((r["status"], r["solver_status"], r["order_timeouts"]), ("unknown", "UNKNOWN", 2))
