from fractions import Fraction
from itertools import combinations, product
from random import Random
import importlib.util
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from isc_placement import Model, check, read
from isc_placement.solve import propose, shortage
from isc_placement.proof import replay


def brute(s):
    m = Model(s)
    scores = []
    for retired in combinations(m.hosts, m.retire):
        for targets in product(m.hosts, repeat=len(m.vms)):
            plan = dict(retired=list(retired), assign=dict(zip(m.vms, targets)))
            try:
                r = check(s, plan)
            except ValueError:
                continue
            scores.append((r["moves"], Fraction(r["peak"])))
    return min(scores, default=None)


@unittest.skipUnless(importlib.util.find_spec("ortools"), "install solve extra")
class Search(unittest.TestCase):
    def test_oracle(self):
        rng = Random(114)
        for _ in range(60):
            hosts = {str(i):dict(cpu=rng.randrange(5), disk=rng.randrange(9)) for i in range(3)}
            vms = {str(i):dict(service=str(i%2), current=str(rng.randrange(3)),
                               eligible=rng.sample(list(hosts),rng.randrange(1,4)),
                               demand=dict(cpu=rng.choice([0,1,"1.5"]), disk=rng.randrange(4)))
                   for i in range(rng.randrange(2,5))}
            s = dict(hosts=hosts, vms=vms, apart=[["0","1"]] if rng.randrange(2) else [],
                     service_caps={"0":rng.randrange(1,3)}, retire=rng.randrange(2))
            score = brute(s)
            r = propose(s)
            if score is None:
                self.assertTrue(r["status"] == "infeasible" or r.get("solver_status") == "INFEASIBLE")
            else:
                self.assertEqual(r["solver_status"], "OPTIMAL")
                a = check(s, r["plan"])
                self.assertEqual((a["moves"], Fraction(a["peak"])), score)

    def test_timeout_and_no_proof(self):
        s = read("examples/snapshot.json")
        self.assertEqual(propose(s, 0)["status"], "unknown")
        s["apart"] += [["api2","job"]]
        r = propose(s)
        self.assertEqual((r["status"], r["solver_status"]), ("infeasible", "INFEASIBLE"))
        self.assertEqual(r["certificate"]["contradiction"]["kind"], "case_split")

    def test_scale_in(self):
        hosts = {f"h{i}":{"cpu":2} for i in range(40)}
        vms = {h:dict(current=h, demand={"cpu":1}, service="a") for h in hosts}
        r = propose(dict(hosts=hosts, vms=vms, retire=5), 5)
        self.assertEqual(r["receipt"]["moves"], 5)


class Evidence(unittest.TestCase):
    def test_pool(self):
        s = read("examples/snapshot.json")
        s["vms"]["api1"]["eligible"] = ["west"]
        s["vms"]["api2"]["eligible"] = ["west"]
        self.assertEqual(shortage(s)["kind"], "service")
        s["service_caps"] = {}
        self.assertEqual(shortage(s)["kind"], "capacity")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_kernel(self):
        s, p = read("examples/snapshot.json"), read("examples/plan.json")
        a = replay(s, p)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"Case.lean"
            altered = a.replace("sample s 1 15 16", "sample s 0 15 16")
            self.assertNotEqual(a, altered)
            for source, valid in [(a, True), (altered, False),
                                  (replay(read("examples/shortage.json")), True)]:
                path.write_text(source, encoding="utf-8")
                r = subprocess.run(["lean", path], capture_output=True, text=True, timeout=30)
                self.assertEqual(r.returncode == 0, valid, r.stdout)
                if valid:
                    self.assertNotIn("sorryAx", r.stdout)
                else:
                    self.assertIn("is false", r.stdout)
