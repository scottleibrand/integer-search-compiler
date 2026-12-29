"""End limits: hosts may run hotter on the way, but not once the plan is done."""
import importlib.util
import re
import shutil
import unittest

from isc_placement import Model, blocked, check, order
from isc_placement.detours import detour
from isc_placement.nights import check_nights, nightly
from isc_placement.proof import detour_replay, explanation, nights_replay, optimality, replay, unordered
from test_moves import go
from test_policies import hosts, vm
from test_refute import lean

# a has to take the small VM before the big one can leave, because the big one needs the room on b.
# So a rises from 80 to 81 on the way and ends at 71.
SWAP = dict(hosts=hosts(a=81, b=70), end_limits=dict(a=dict(ram=80)), vms=dict(
    big=vm(10, "a", ["b"]), rest=vm(70, "a", ["a"]), small=vm(1, "b", ["a"]), other=vm(60, "b", ["b"])))
DONE = dict(assign=dict(big="b", rest="a", small="a", other="b"), retired=[])
SPEC = dict(minutes=16, window=16)


class Ends(unittest.TestCase):
    def test_on_the_way(self):
        steps = order(SWAP, DONE)
        self.assertEqual([s["vm"] for s in steps][:2], ["small", "big"])
        r = check(SWAP, DONE | dict(steps=steps))
        self.assertEqual(r["loads"]["a"]["ram"], "71")
        self.assertIsNone(order(SWAP | dict(hosts=hosts(a=80, b=70)), DONE))

    def test_final_state(self):
        with self.assertRaisesRegex(ValueError, "a: ram end limit"):
            check(SWAP | dict(end_limits=dict(a=dict(ram="70.5"))), DONE)
        check(SWAP | dict(end_limits=dict(a=dict(ram=71))), DONE)
        # A host that starts above its limit has to get below it, whatever happens to other limits.
        s = dict(hosts=hosts(a=5, b=9), end_limits=dict(a=dict(ram=6)), vms=dict(x=vm(4, "a"), y=vm(3, "a")))
        stay = dict(assign=dict(x="a", y="a"), retired=[])
        with self.assertRaisesRegex(ValueError, "end limit"):
            check(s | dict(existing_violations="no_worse"), stay)
        check(s | dict(existing_violations="no_worse", end_limits=dict(a=dict(ram=7))), stay)
        for bad in (dict(z=dict(ram=1)), dict(a=dict(cpu=1)), dict(a=1), []):
            with self.assertRaisesRegex(ValueError, "end_limits"):
                Model(SWAP | dict(end_limits=bad))

    def test_left_behind(self):
        """What a temporary stop leaves behind counts at the end."""
        s = dict(hosts=hosts(a=10, b=10, c=6), departure_credit=dict(ram="0.5"), vms=dict(x=vm(6, "a", ["b", "c"]), y=vm(2, "b", ["a", "b"])))
        plan = dict(assign=dict(x="b", y="b"), retired=[], steps=[go("x", "c"), go("x", "b")])
        check(s | dict(end_limits=dict(c=dict(ram=3))), plan)
        with self.assertRaisesRegex(ValueError, "c: ram end limit"):
            check(s | dict(end_limits=dict(c=dict(ram=2))), plan)

    def test_blocked(self):
        s = SWAP | dict(vms=SWAP["vms"] | dict(extra=vm(10, None, ["a"], optional=True)))
        self.assertEqual(blocked(s, DONE), dict(extra=dict(a="ram end limit")))

    def test_nights(self):
        """A night does not end the plan while a host is above its end limit and its start."""
        r = nightly(SWAP, DONE, SPEC)
        self.assertEqual((r["fewest"], [x["stop"] for x in r["nights"]]), (True, [False, True]))
        loose = {k: x for k, x in SWAP.items() if k != "end_limits"}
        self.assertEqual([x["stop"] for x in nightly(loose, DONE, SPEC)["nights"]], [True, True])
        nights = [dict(steps=x["steps"], stop=True) for x in r["nights"]]
        check_nights(loose, DONE, SPEC, nights)
        with self.assertRaisesRegex(ValueError, "night 1: (end limit|no better)"):
            check_nights(SWAP, DONE, SPEC, nights)

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_solver(self):
        from isc_placement.solve import explain, propose, raised
        r = propose(SWAP, 5, executable=True)
        self.assertEqual(r["plan"]["assign"], DONE["assign"])
        self.assertTrue(r["proven_optimal"])
        s = SWAP | dict(end_limits=dict(a=dict(ram="70.5")))
        self.assertTrue(propose(s, 5)["status"].startswith("infeasible"))
        x = explain(s, 5)
        self.assertEqual(x["raise_limits"], [dict(limit="end_limit", host="a", resource="ram", increase="0.5")])
        self.assertTrue(x["fewest"])
        check(raised(s, x["raise_limits"]), x["plan"])
        self.assertEqual(s["end_limits"], dict(a=dict(ram="70.5")))


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Kernel(unittest.TestCase):
    def verdict(self, source):
        run = lean(source)
        if run.returncode == 0:
            self.assertNotIn("sorry", run.stdout)
        return run.returncode == 0

    def test_plan(self):
        source = replay(SWAP, DONE | dict(steps=order(SWAP, DONE)))
        self.assertTrue(self.verdict(source))
        # Lower the limit in both statements of it: in the snapshot and in whole units.
        old = "[(1,0,⟨80,1⟩)]"
        self.assertEqual(source.count(old), 1)
        row = re.search(r"⟨1,0,80,true,false,0,1,none,true⟩", source)[0]
        for most, good in ((71, True), (70, False)):
            forged = source.replace(old, f"[(1,0,⟨{most},1⟩)]").replace(row, row.replace("80", str(most)))
            self.assertEqual(self.verdict(forged), good, most)
        self.assertFalse(self.verdict(source.replace(row, row.replace("80", "90"))))    # no longer the snapshot

    def test_impossible(self):
        s = SWAP | dict(end_limits=dict(a=dict(ram="70.5")))
        source = replay(s)
        self.assertIn("NoPlan", source)
        self.assertTrue(self.verdict(source))

    def test_nights(self):
        r = nightly(SWAP, DONE, SPEC)
        source, _ = nights_replay(SWAP, r, SPEC)
        self.assertTrue(self.verdict(source))
        early = r | dict(nights=[x | dict(stop=True) for x in r["nights"]])
        self.assertFalse(self.verdict(nights_replay(SWAP, early, SPEC)[0]))

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_searches(self):
        from isc_placement.solve import explain, propose
        source, proved, _ = optimality(SWAP, propose(SWAP, 5, executable=True)["plan"])
        self.assertEqual(proved, ["unplaced", "cost", "peak"])
        self.assertTrue(self.verdict(source))
        s = SWAP | dict(end_limits=dict(a=dict(ram="70.5")))
        source, fewest = explanation(s, explain(s, 5))
        self.assertTrue(fewest and self.verdict(source))
        self.assertIn(".ending 1 0", source)

    def test_order(self):
        """Proofs about the order of moves ignore end limits, as moves do."""
        s = dict(hosts=hosts(a=10, b=10, c=6), end_limits=dict(c=dict(ram=0)),
                 vms=dict(x=vm(6, "a", ["b", "c"]), y=vm(5, "b", ["a"]), z=vm(4, "a", ["a"])))
        plan = dict(assign=dict(x="b", y="a", z="a"), retired=[])
        r = detour(s, plan, 1)
        self.assertEqual(r["extra_moves"], 1)
        source, proved = detour_replay(s, plan | dict(steps=r["steps"]))
        self.assertTrue(proved and self.verdict(source))
        self.assertTrue(self.verdict(unordered(s)))


if __name__ == "__main__":
    unittest.main()
