"""The most hosts that can be emptied, against every arrangement and order."""
import importlib.util
import itertools
import shutil
import unittest
from collections import Counter
from random import Random

from isc_placement import check, order
from isc_placement.series import at_steps, check_series
from test_balance import fleet
from test_policies import hosts, vm
from test_refute import lean


@unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
class Spare(unittest.TestCase):
    def test_every_arrangement(self):
        from isc_placement.spare import spare
        g, seen = Random(2), Counter()
        for i in range(250):
            s, timed = fleet(g), i % 5 == 0
            for k in ("retire", "objective"):
                s.pop(k, None)
            if timed:
                for x in s["vms"].values():
                    x["demand"]["cpu"] = [g.randint(0, 4) for _ in range(3)]
            full = at_steps(s) if timed else s
            bare, want = {k: x for k, x in full.items() if k != "host_failure"}, {}
            for to in itertools.product(*(x.get("eligible", list(s["hosts"]))+[None]*x.get("optional", False) for x in s["vms"].values())):
                assign = {v: h for v, h in zip(s["vms"], to) if h}
                for n in range(len(s["hosts"])):
                    for gone in itertools.combinations(sorted(s["hosts"].keys()-set(assign.values())), n):
                        plan = dict(assign=assign, retired=list(gone))
                        try:
                            r = check(full | dict(retire=n), plan)
                        except ValueError:
                            continue
                        key = len(r.get("unplaced", [])), r.get("cost", r["moves"])
                        if (n not in want or key < want[n]) and order(bare | dict(retire=n), plan) is not None:
                            want[n] = key
            r = spare(s, 20)
            if not want:
                self.assertEqual(r["status"], "infeasible", (s, r))
                seen["none"] += 1
                continue
            n = max(want)
            got = len(r["receipt"].get("unplaced", [])), r["receipt"].get("cost", r["moves"])
            self.assertEqual((r["hosts"], r["at_most"], r["proven"], got), (n, n, True, want[n]), (s, r))
            self.assertEqual(len(r["retired"]), n)
            (check_series if timed else check)(s | dict(retire=n), r["plan"])
            seen[n] += 1
        self.assertGreater(min(seen[k] for k in (0, 1, 2)), 5, seen)

    def test_time_and_reason(self):
        from isc_placement.spare import spare
        s = dict(hosts=hosts(a=10, b=10, c=10, d=10), vms={f"v{i}": vm(4, h) for i, h in enumerate("abcd")})
        r = spare(s, 10)
        self.assertEqual((r["hosts"], r["moves"], r["proven"], r["certified"]), (2, 2, True, True))
        r = spare(s, 0)
        self.assertEqual((r["status"], r["at_most"], r["proven"]), ("unknown", 2, False))
        with self.assertRaisesRegex(ValueError, "leave out retire"):
            spare(s | dict(retire=1))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        from isc_placement.spare import sources, spare
        s = dict(hosts=hosts(a=10, b=10, c=10, d=10), vms={f"v{i}": vm(4, h) for i, h in enumerate("abcd")})
        files = sources(s, spare(s, 10))
        self.assertEqual(len(files), 2)     # The plan, and that three hosts are too many.
        for f in files:
            r = lean(f)
            self.assertEqual(r.returncode, 0, r.stdout)
            self.assertNotIn("sorryAx", r.stdout)


if __name__ == "__main__":
    unittest.main()
