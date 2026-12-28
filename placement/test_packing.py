import importlib.util
import random
import shutil
import subprocess
import tempfile
import unittest
from itertools import product
from pathlib import Path

from isc_placement.packing import weighted, replay, verify, suggest
from test_policies import vm, hosts


class Packing(unittest.TestCase):
    def setUp(self):
        self.s = dict(hosts=hosts(a=5, b=5, c=5), retire=1,
                      vms={i: vm("2.6") for i in "xyz"})
        self.w = dict.fromkeys("xyz", 1)

    def test_evidence(self):
        c = weighted(self.s, self.w)
        self.assertEqual((c["status"], c["minimum_hosts_lower"]), ("infeasible", 3))
        self.assertTrue(verify(self.s, c))
        c["slots"] += 1
        with self.assertRaises(ValueError):
            verify(self.s, c)
        with self.assertRaises(TimeoutError):
            weighted(self.s, self.w, budget=2)
        for w in (True, -1, 1.5):
            with self.assertRaises(ValueError):
                weighted(self.s, self.w | dict(x=w))
        self.s["vms"]["x"]["optional"] = True
        with self.assertRaises(ValueError):
            weighted(self.s, self.w)

    def test_restriction(self):
        self.s["hosts"]["c"]["ram"] = 9
        self.assertEqual(weighted(self.s, self.w)["status"], "unknown")
        for row in self.s["vms"].values():
            row["eligible"] = ["a", "b"]
        self.assertEqual(weighted(self.s, self.w)["status"], "infeasible")
        self.s["vms"]["x"]["demand"]["ram"] = 6
        c = weighted(self.s, {"x": 1})
        self.assertIsNone(c["minimum_hosts_lower"])
        self.assertEqual(c["status"], "infeasible")

    def test_exhaustive(self):
        rng = random.Random(73)
        for _ in range(100):
            caps = {i: rng.randint(2, 7) for i in "abc"}
            sizes = {i: rng.randint(1, 6) for i in "uvwxy"}
            s = dict(hosts=hosts(**caps), retire=rng.randrange(2),
                     vms={i: vm(v) for i, v in sizes.items()})
            c = weighted(s, {i: rng.randint(1, 5) for i in sizes})
            for p in product(caps, repeat=len(sizes)):
                if len(set(p)) > 3-s["retire"]:
                    continue
                if all(sum(v for b, v in zip(p, sizes.values()) if b == h) <= caps[h] for h in caps):
                    self.assertEqual(c["status"], "unknown")
                    self.assertLessEqual(c["minimum_hosts_lower"], len(set(p)))

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_lp(self):
        self.assertEqual(weighted(self.s, suggest(self.s))["status"], "infeasible")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"Test.lean"
            path.write_text(replay(self.s, weighted(self.s, self.w)))
            subprocess.run(["lean", path], check=True, timeout=30)
