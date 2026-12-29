"""Claims that a plan is best, against enumeration, and Lean on good and altered proofs."""
from itertools import combinations, product
from random import Random
from unittest.mock import patch
import importlib.util
import shutil
import unittest

from isc_placement.optimal import Bounder
from isc_placement.proof import optimality
from test_options import judge, sample as fleet
from test_policies import hosts, vm
from test_refute import lean

HAS_SOLVER = importlib.util.find_spec("ortools")


def plans(s):
    """Every valid plan with its score, by the independent rules in test_options."""
    vms, pools = s["vms"], s["pools"]
    online = [h for h in s["hosts"] if h not in s["offline"]]
    choices = [list(s["hosts"])+[None]*("optional" in x or (x["service"] in pools and bool(x["current"])))
               for x in vms.values()]
    for retired in combinations(online, s["retire"]):
        for t in product(*choices):
            a = dict(zip(vms, t))
            verdict = judge(s, a, retired)
            if verdict and not verdict[1]:
                plan = dict(assign={v: h for v, h in a.items() if h}, retired=list(retired))
                if pools:
                    plan["removed"] = [v for v in vms if a[v] is None and "optional" not in vms[v]]
                yield verdict[0], plan


class Optimal(unittest.TestCase):
    def compare(self, seed, cases):
        rng, full, sources = Random(seed), 0, []
        for _ in range(cases):
            s = fleet(rng)
            good = list(plans(s))
            if not good:
                continue
            best = min(score for score, _ in good)
            for score, plan in (min(good, key=lambda x: x[0]), rng.choice(good)):
                source, proved, _ = optimality(s, plan, seconds=10)
                true = next((i for i in range(3) if score[i] != best[i]), 3)
                self.assertLessEqual(len(proved), true, (s, plan))
                if true == 3:
                    full += len(proved) == 3
                    sources.append(source)
        return full, sources

    def test_claims(self):
        with patch.object(Bounder, "program", return_value=None):
            full, sources = self.compare(5, 150)
        self.assertGreater(full, .9*len(sources))
        if HAS_SOLVER:
            full, sources = self.compare(6, 150)
            self.assertEqual(full, len(sources))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_kernel(self):
        s = dict(hosts=hosts(a=10, b=10, c=10), retire=1, vms=dict(
            p=vm(4, "a", move_cost=3), q=vm(4, "b", move_cost=2), r=vm(4, "c", move_cost=5),
            n=vm(2), o=vm(9, optional=True, priority=1)))
        plan = dict(assign=dict(p="a", q="a", r="c", n="c"), retired=["b"])
        source, proved, _ = optimality(s, plan)
        self.assertEqual(proved, ["unplaced", "cost", "peak"])
        run = lean(source)
        self.assertEqual(run.returncode, 0, run.stdout+run.stderr)
        self.assertNotIn("sorryAx", run.stdout)
        # A bound one step too strong must fail even with the same script.
        for old, new in ((" 1 2 false :=\n  cheapest", " 1 3 false :=\n  cheapest"),
                         (" 1 2 4 5 false :=", " 1 2 5 5 false :="),
                         ("Cheapest sample weights 1 2", "Cheapest sample weights 2 2")):
            self.assertEqual(source.count(old), 1, old)
            run = lean(source.replace(old, new))
            self.assertNotEqual(run.returncode, 0, new)

    def test_second_best(self):
        s = dict(hosts=hosts(a=10, b=10), vms=dict(p=vm(4, "a"), q=vm(4, "b")))
        source, proved, _ = optimality(s, dict(assign=dict(p="a", q="a"), retired=[]))
        self.assertEqual(proved, ["unplaced"])
        self.assertNotIn("leastCost", source)


if __name__ == "__main__":
    unittest.main()
