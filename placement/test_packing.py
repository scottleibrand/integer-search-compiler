import importlib.util
import random
import shutil
import subprocess
import tempfile
import unittest
from itertools import product
from pathlib import Path

from isc_placement.packing import weighted, replay, verify, suggest, paired, paired_replay, suggest_pair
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

    def test_paired(self):
        first = dict(x=2, y=1, z=0)
        second = dict(x=1, y=1, z=2)
        for w in (first, second):
            self.assertEqual(weighted(self.s, w)["status"], "unknown")
        c = paired(self.s, first, second)
        self.assertEqual((c["status"], c["slack"], c["second_limit"]), ("infeasible", 1, 1))
        with self.assertRaises(ValueError):
            paired_replay(self.s, c | dict(slack=0))
        with self.assertRaises(TimeoutError):
            paired(self.s, first, second, budget=1)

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

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_auto_pair(self):
        # Two disjoint triangles of compatible pairs have fractional cover
        # number three. Each needs two whole bins.
        edges = [a+b for a in "abc" for b in "def"]
        cap = dict.fromkeys(edges, 1) | {"size": 2}
        jobs = {i: dict(service="s", demand={e: int(i in e) for e in edges} | {"size": 1})
                for i in "abcdef"}
        s = dict(hosts=dict.fromkeys("xyz", cap), vms=jobs)
        self.assertEqual(weighted(s, suggest(s))["status"], "unknown")
        c = suggest_pair(s)
        self.assertEqual(c["minimum_hosts_lower"], 4)
        self.assertTrue(paired_replay(s, c))
        s["hosts"]["extra"] = cap
        self.assertIsNone(suggest_pair(s))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"Test.lean"
            path.write_text(replay(self.s, weighted(self.s, self.w)))
            subprocess.run(["lean", path], check=True, timeout=30)
            c = paired(self.s, dict(x=2, y=1, z=0), dict(x=1, y=1, z=2))
            path.write_text(paired_replay(self.s, c))
            subprocess.run(["lean", path], check=True, timeout=30)
