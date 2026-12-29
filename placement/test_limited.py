"""The time limit holds even if CP-SAT ends long after its own."""
import importlib.util
import time
import unittest
from unittest.mock import patch

from isc_placement import check
from isc_placement.series import check_series, propose_series
from test_policies import hosts, vm

# n fits on b only after x leaves it.
FLEET = dict(hosts=hosts(a=10, b=10), vms=dict(x=vm(6, "b"), y=vm(4, "a"), n=vm(8, None, ["b"], optional=True)))


@unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
class Limited(unittest.TestCase):
    def late(self, tell):
        """Make every solver call end 4 seconds late. tell says whether it reports solutions as it finds them."""
        from ortools.sat.python import cp_model
        real = cp_model.CpSolver.solve

        def solve(solver, model, callback=None):
            status = real(solver, model, callback if tell else None)
            time.sleep(solver.parameters.max_time_in_seconds+4)
            return status
        return patch.object(cp_model.CpSolver, "solve", solve)

    def test_keeps_what_was_reported(self):
        from isc_placement.solve import propose
        with self.late(True):
            began = time.monotonic()
            r = propose(FLEET, 2, executable=True)
            took = time.monotonic()-began
        self.assertLess(took, 4)
        self.assertGreater(r["solver_overruns"], 0)
        self.assertEqual((r["status"], r["plan"]["assign"]["n"], r["proven_optimal"]), ("feasible", "b", False))
        self.assertEqual(r["receipt"], check(FLEET, r["plan"]))
        self.assertIn("time ran out", r["reason"])

    def test_nothing_reported(self):
        from isc_placement.solve import Search, propose
        with self.late(False), patch.object(Search, "squeeze", return_value=[]):
            began = time.monotonic()
            r = propose(FLEET, 2, executable=True)
            self.assertLess(time.monotonic()-began, 4)
        self.assertEqual((r["status"], r["stopped"]), ("unknown", "time limit"))
        self.assertGreater(r["solver_overruns"], 0)

    def test_series(self):
        s = FLEET | dict(vms={v: x | dict(demand=dict(ram=[x["demand"]["ram"]]*9)) for v, x in FLEET["vms"].items()})
        with self.late(True):
            began = time.monotonic()
            r = propose_series(s, 3, executable=True)
            self.assertLess(time.monotonic()-began, 5)
        self.assertEqual((r["status"], r["plan"]["assign"]["n"]), ("feasible", "b"))
        self.assertGreater(r["solver_overruns"], 0)
        check_series(s, r["plan"])

    def test_errors_and_normal_ends(self):
        from isc_placement.solve import propose
        from ortools.sat.python import cp_model
        r = propose(FLEET, 5, executable=True)
        self.assertTrue(r["proven_optimal"])
        self.assertNotIn("solver_overruns", r)
        with patch.object(cp_model.CpSolver, "solve", side_effect=RuntimeError("broken solver")):
            with self.assertRaisesRegex(RuntimeError, "broken solver"):
                propose(FLEET | dict(vms=FLEET["vms"] | dict(n=vm(8, None, ["b"]))), 5)


if __name__ == "__main__":
    unittest.main()
