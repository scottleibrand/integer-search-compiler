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
example : accept { sample with pools := [⟨1,0⟩] } 0 3 4 0 = false := by decide +kernel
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
