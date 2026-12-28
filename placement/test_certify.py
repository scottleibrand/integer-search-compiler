import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from isc_placement.certify import bound_replay, certify, verify
from test_policies import hosts, vm


class Certificates(unittest.TestCase):
    def test_move_and_cost(self):
        s = dict(hosts=hosts(a=5, b=5, c=5), retire=1,
                 vms={h: vm(1, h, move_cost=i) for i, h in enumerate("abc", 2)})
        p = dict(assign=dict(a="b", b="b", c="c"), retired=["a"])
        c = certify(s, p)
        self.assertTrue(c["minimum_cost"] and c["minimum_moves"])
        self.assertEqual(c["cost"]["lower"], 2)
        self.assertTrue(verify(s, c, p))
        c["cost"]["lower"] += 1
        with self.assertRaisesRegex(ValueError, "mismatch"):
            verify(s, c, p)
        self.assertFalse(certify(s, dict(assign=dict(a="a", b="b", c="b"), retired=["c"]))["minimum_cost"])
        self.assertEqual(certify(s | dict(max_moves=0))["contradiction"]["kind"], "move_limit")

    def test_fixed_load_and_optional(self):
        s = dict(hosts=hosts(a=2, b=2), vms=dict(x=vm(2, eligible=["a"]), y=vm(2)))
        p = dict(assign=dict(x="a", y="b"), retired=[])
        self.assertTrue(certify(s, p)["optimal"])
        s["vms"]["z"] = vm(1, optional=True)
        self.assertFalse(certify(s, p)["optimal"])
        s["vms"]["z"] = vm(1)
        self.assertEqual(certify(s)["status"], "infeasible")
        s["vms"] = {v: vm(3) for v in "abc"}
        s["hosts"] = hosts(a=5, b=5)
        self.assertEqual(certify(s)["status"], "unknown")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_replay(self):
        s = dict(hosts=hosts(a=5, b=5), retire=1, max_moves=0,
                 vms=dict(x=vm(1, "a", move_cost=3), y=vm(1, "b", move_cost=2)))
        with tempfile.TemporaryDirectory() as d:
            case = Path(d)/"Bound.lean"
            case.write_text(bound_replay(s), encoding="utf-8")
            subprocess.run(["lean", "-DwarningAsError=true", case], check=True, timeout=30)
