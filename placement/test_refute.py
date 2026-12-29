"""Lean must accept real refutations of a whole snapshot and reject altered ones."""
from pathlib import Path
from random import Random
import importlib.util
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from isc_placement import check
from isc_placement.proof import array, numbers, refutation, replay, sample
from isc_placement.refute import script
from test_policies import hosts, vm

# One small snapshot per reason, with a change that makes it feasible.
CASES = dict(
    limit=(dict(hosts=hosts(a=5, b=5), vms=dict(x=vm(4, eligible=["a"]), y=vm(2, eligible=["a"]))),
           dict(hosts=hosts(a=6, b=5))),
    apart=(dict(hosts=hosts(a=9), vms=dict(x=vm(1), y=vm(1)), apart=[["x", "y"]]), dict(apart=[])),
    row=(dict(hosts=hosts(a=9), vms=dict(x=vm(1)), forbidden_assignments=[dict(x="a")]),
         dict(forbidden_assignments=[])),
    hosts=(dict(hosts=hosts(a=9, b=9), retire=1, vms=dict(x=vm(1, eligible=["a"]), y=vm(1, eligible=["b"]))),
           dict(retire=0)),
    moves=(dict(hosts=hosts(a=9, b=9), retire=1, max_moves=1, vms=dict(
        p=vm(1, "a"), q=vm(1, "a"), r=vm(1, "b"), s=vm(1, "b"))), dict(max_moves=2)),
    room=(dict(hosts=hosts(a=5, b=5, c=9), retire=1, vms={v: vm(3) for v in "tuvwx"}), dict(retire=0)),
    pool=(dict(hosts=hosts(a=9, b=1), pools=dict(web=dict(remove=1)), max_moves=0,
               vms=dict(x=vm(2, "a", ["b"], service="web"), y=vm(2, "a", ["b"], service="web"))),
          dict(hosts=hosts(a=9, b=4), max_moves=1)),
    closed=(dict(hosts=hosts(a=5, b=9), departure_credit=dict(ram=0), vms=dict(x=vm(6, "a", ["a", "b"]))),
            dict(hosts=hosts(a=6, b=9))),
)


def lean(source):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/"Refute.lean"
        path.write_text(source, encoding="utf-8")
        return subprocess.run(["lean", "-DwarningAsError=true", path], capture_output=True, text=True, timeout=100)


class Refutations(unittest.TestCase):
    def test_reasons(self):
        for kind, (snapshot, change) in CASES.items():
            with self.subTest(kind):
                items = script(numbers(snapshot))
                self.assertTrue(items)
                self.assertTrue(any(f"(.{kind} " in i for i in items), items)
                self.assertIsNone(script(numbers(snapshot | change)))

    def test_only_the_conflict_is_kept(self):
        s = dict(hosts=hosts(a=5, b=5, **{f"h{i}": 50 for i in range(40)}), vms=dict(
            x=vm(3, eligible=["a", "b"]), y=vm(3, eligible=["a", "b"]), z=vm(3, eligible=["a", "b"]),
            **{f"v{i}": vm(1, f"h{i%40}") for i in range(300)}))
        self.assertLess(len(script(numbers(s))), 12)

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_solver_agrees(self):
        from isc_placement.solve import Search, propose
        from test_options import sample as fleet
        rng, seen = Random(8), 0
        for _ in range(300):
            s = fleet(rng)
            found = script(numbers(s))
            # CP-SAT alone, so that the two answers are independent.
            with patch("isc_placement.solve.contradiction", return_value=None):
                r = propose(s, 10)
            self.assertEqual(bool(found), r["status"].startswith("infeasible"), s)
            seen += bool(found)
        self.assertGreater(seen, 100)
        # A deep split still counts as proof after a solver timeout.
        s = CASES["apart"][0]
        with patch.object(Search, "run", return_value=("UNKNOWN", None, {})):
            self.assertEqual(propose(s)["status"], "infeasible")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_kernel(self):
        first = refutation(CASES["limit"][0])
        head = first.split("-- snapshot")[0]
        parts = [head]
        for i, (kind, (snapshot, change)) in enumerate(CASES.items()):
            case, other = numbers(snapshot), numbers(snapshot | change)
            items = script(case)
            good = f"def script : List (Item Reason) := {array(items)}\n"
            parts.append(f"""namespace T{i}
{sample(case)}{good}theorem impossible : NoPlan sample := no_plan (script := script) (by decide +kernel)
example : refuted sample script.dropLast = false := by decide +kernel
example : refuted sample (script ++ [.stop (.hosts [])]) = false := by decide +kernel
end T{i}
namespace F{i}
{sample(other)}{good}example : refuted sample script = false := by decide +kernel
end F{i}
""")
        # The statement is not vacuous. The same case accepts a valid plan.
        s = CASES["limit"][0] | CASES["limit"][1]
        plan = dict(assign=dict(x="a", y="a"), retired=[])
        peak = check(s, plan)["peak"]
        self.assertEqual(peak, "1")
        parts.append(f"""namespace Real
{sample(numbers(s))}example : accept (sample.plan (fun _ => 1) []) 0 1 1 0 = true := by decide +kernel
example : ¬ NoPlan sample := fun h => by
  obtain ⟨s, e, ok, _⟩ := (accept_iff (sample.plan (fun _ => 1) []) 0 1 1 0).mp (by decide +kernel)
  cases e
  exact h _ _ ok
end Real
""")
        run = lean("".join(parts))
        self.assertEqual(run.returncode, 0, run.stdout+run.stderr)
        self.assertNotIn("sorryAx", run.stdout)
        # And a false certificate cannot be forced through the theorem.
        bad = first.replace("def script0 : List (Item Reason) :=\n  [", "def script0 : List (Item Reason) :=\n  [.stop (.hosts []),")
        self.assertNotEqual(bad, first)
        run = lean(bad)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("false", run.stdout+run.stderr)

    def test_replay_prefers_the_full_statement(self):
        self.assertIn("fleet.NoPlan", replay(CASES["room"][0]))
        with patch("isc_placement.proof.refutation", return_value=None):
            self.assertIn("impossibleDistribution", replay(CASES["limit"][0]))
        with self.assertRaisesRegex(ValueError, "no proof found"):
            replay(CASES["room"][0] | CASES["room"][1])


if __name__ == "__main__":
    unittest.main()
