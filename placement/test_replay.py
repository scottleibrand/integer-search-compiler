"""Ask the Lean kernel to distinguish correct receipts from altered inputs."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from isc_placement.proof import replay
from test_policies import CROSS, CROSSED, OVER, hosts, vm


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Replay(unittest.TestCase):
    def test_policies_and_order(self):
        cases = [
            (CROSS, dict(CROSSED, steps=[dict(swap=["p", "q"])]), """
-- The same destinations fail as two unswapped moves. The first host is full.
example : accept { sample with trace := some ⟨[.put 0 2, .put 1 1], 2, 2⟩ }
    2 1 1 2 = false := by decide +kernel
example : accept { sample with maxMoves := some 1 } 2 1 1 2 = false := by decide +kernel
example : accept { sample with forbidden := [[(0,2),(1,1)]] } 2 1 1 2 = false := by decide +kernel
example : accept sample 2 1 1 0 = false := by decide +kernel
"""),
            (dict(OVER, existing_violations="no_worse"),
             dict(assign=dict(old="a", new="b"), retired=[], steps=[dict(vm="new", to="b")]), """
example : accept { sample with noWorse := false } 0 6 5 0 = false := by decide +kernel
"""),
            (dict(hosts=hosts(a=2, b=2), vms=dict(x=vm(1, "a", move_cost=7)),
                  departure_credit={"ram": 0}, objective={"peak_over": "changed_hosts"}),
             dict(assign={"x":"a"}, retired=[], steps=[dict(vm="x", to="b"), dict(vm="x", to="a")]), """
-- The round trip incurs two moves and retains load despite the unchanged destination.
example : accept { sample with maxMoves := some 1 } 0 1 1 0 = false := by decide +kernel
example : accept { sample with trace := some ⟨[.put 0 2,.put 0 1],2,0⟩ }
    0 1 1 0 = false := by decide +kernel
example : accept sample 0 1 2 0 = false := by decide +kernel
"""),
            (dict(hosts=hosts(a=4, b=4), pools={"s": dict(remove=1)},
                  vms=dict(x=vm(1, "a"), y=vm(2, "b"), z=vm(8, optional=True, service="other"))),
             dict(assign={"x":"a"}, retired=[], removed=["y"]), """
example : accept { sample with pools := [⟨1,0,.equal⟩] } 0 3 4 0 = false := by decide +kernel
example : accept { sample with jobs := sample.jobs.map (fun j => { j with optional := false }) }
    0 3 4 0 = false := by decide +kernel
"""),
        ]
        chunks = []
        for i, (snapshot, plan, negative) in enumerate(cases):
            pre, sep, data = replay(snapshot, plan).partition("def sample : Case")
            self.assertTrue(sep)
            if not chunks:
                chunks.append(pre.split("-- snapshot")[0])
            chunks.append(f"namespace Test{i}\n{sep}{data}{negative}\nend Test{i}\n")
        with tempfile.TemporaryDirectory() as d:
            case = Path(d)/"Policies.lean"
            case.write_text("".join(chunks), encoding="utf-8")
            run = subprocess.run(["lean", "-DwarningAsError=true", case], capture_output=True,
                                 text=True, timeout=60)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertNotIn("sorryAx", run.stdout)


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class PolicyReplay(unittest.TestCase):
    def test_extended_policies(self):
        from isc_placement.proof import optimality
        from test_refute import lean
        from test_moves import Soft, go

        fleet = Soft().fleet(departure_credit=dict(ram="0.25"), hard_limits=dict(d=dict(ram=80)),
                             max_moves_by_service=dict(s=1))
        moved = dict(assign=dict(here="d", a="d", b="s", rest="s", c="t", other="t"),
                     retired=[], steps=[go("a", "d")])
        with self.assertRaisesRegex(ValueError, "explicit steps"):
            replay(fleet, dict(assign=moved["assign"], retired=[]))

        pool = dict(hosts=hosts(a=8, b=6, c=7), pools=dict(s=dict(remove=1, redistribute=["equal", "proportional"])),
                    vms=dict(x=vm(6, "a"), y=vm(3, "b"), z=vm(3, "c")))
        removed = dict(assign=dict(x="a", y="b"), retired=[], removed=["z"])
        # No VM moves, so the cost is least. Peaks are not compared across splits.
        self.assertEqual(optimality(pool, removed)[1:], (["unplaced", "cost"], False))

        # The changed rules keep the original assignment and score.
        # Lean must reject each one independently of the Python parser.
        cases = [
            (fleet, moved, """
def without (f : Limit → Limit) : Case := { sample with limits := sample.limits.map f }
example : accept { sample with moveCaps := [(1,0)] } 1 17 20 1 = false := by decide +kernel
example : accept (without fun l => { l with soft := l.soft.map fun (s,_) => (s,260) })
    1 17 20 1 = false := by decide +kernel
example : accept (without fun l => { l with stay := 4, free := 0 }) 1 9 10 1 = false := by decide +kernel
example : accept sample 1 4 5 1 = false := by decide +kernel
"""),
            (pool, removed, """
-- Lower the proportional load of x from 8 to 7. This would fit, but loses load.
example : accept { proportional with jobs := proportional.jobs.map fun x =>
    if x.dst = 1 then { x with quantities := [7] } else x } 0 1 1 0 = false := by decide +kernel
example : accept proportional 0 3 4 0 = false := by decide +kernel
"""),
            (dict(hosts=hosts(a=2, b=80), pools=dict(s=dict(remove=1, redistribute="proportional")),
                  vms=dict(x=vm(1, "a"), y=vm(9, "a"), z=vm(50, "b"))),
             dict(assign=dict(x="a", z="b"), removed=["y"], retired=[]), """
example : accept sample 0 1 1 0 = false := by decide +kernel
"""),
            (dict(hosts=hosts(a=4, b=5), departure_credit=dict(ram="0.5"), max_moves_by_service=dict(s=2),
                  vms=dict(x=vm(2, "a"), n=vm(1)), objective=dict(peak_over="changed_hosts")),
             dict(assign=dict(x="a", n="b"), retired=[], steps=[go("x", "b"), go("x", "a"), go("n", "b")]), """
-- Two moves count despite the return to the original host. A first placement is free.
example : accept { sample with moveCaps := [(1,1)] } 0 3 4 0 = false := by decide +kernel
"""),
        ]
        chunks = []
        for i, (snapshot, plan, negative) in enumerate(cases):
            pre, sep, data = replay(snapshot, plan).partition("def sample : Case")
            if not chunks:
                chunks.append(pre)
            chunks.append(f"namespace Test{i}\n{sep}{data}{negative}\nend Test{i}\n")
        run = lean("".join(chunks))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertNotIn("sorryAx", run.stdout)
