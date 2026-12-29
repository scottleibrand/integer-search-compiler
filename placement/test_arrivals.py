"""Arrival limits: room that a host keeps free right after a VM moves to it."""
import importlib.util
import shutil
import unittest
from random import Random

from isc_placement import Model, check, order
from isc_placement.detours import detour
from isc_placement.proof import detour_replay, optimality, refutation, replay
from test_moves import go
from test_policies import hosts, vm
from test_refute import lean

# b starts full, above its limit. x may come only after y has left, and must leave 2 free.
MOVE = dict(hosts=hosts(a=20, b=20), arrival_limits=dict(b=dict(ram=18)), vms=dict(
    x=vm(4, "a", ["b"]), y=vm(6, "b", ["a"]), z=vm(14, "b", ["b"])))
DONE = dict(assign=dict(x="b", y="a", z="b"), retired=[])


def limit(ram, **more):
    return MOVE | dict(arrival_limits=dict(b=dict(ram=ram))) | more


class Arrivals(unittest.TestCase):
    def test_after_the_move(self):
        steps = order(MOVE, DONE)
        self.assertEqual([s["vm"] for s in steps], ["y", "x"])
        self.assertTrue(check(MOVE, DONE | dict(steps=steps))["arrival_limits_checked"])
        self.assertFalse(check(MOVE, DONE)["arrival_limits_checked"])
        with self.assertRaisesRegex(ValueError, "ram arrival limit"):
            check(limit("17.5"), DONE | dict(steps=steps))
        self.assertIsNone(order(limit("17.5"), DONE))
        for bad in (dict(q=dict(ram=1)), dict(b=dict(cpu=1)), []):
            with self.assertRaisesRegex(ValueError, "arrival_limits"):
                Model(MOVE | dict(arrival_limits=bad))

    def test_new_vms_fill_the_host(self):
        s = MOVE | dict(vms=MOVE["vms"] | dict(new=vm(2, None, ["b"])))
        done = dict(assign=DONE["assign"] | dict(new="b"), retired=[])
        steps = order(s, done)
        self.assertEqual(steps[-1]["vm"], "new")
        self.assertEqual(check(s, done | dict(steps=steps))["loads"]["b"]["ram"], "20")
        with self.assertRaisesRegex(ValueError, "arrival limit"):
            check(s, done | dict(steps=[go("y", "a"), go("new", "b"), go("x", "b")]))

    def test_exchange_and_other_resources(self):
        plan = DONE | dict(steps=[dict(swap=["x", "y"])])
        check(MOVE, plan)
        with self.assertRaisesRegex(ValueError, "arrival limit"):
            check(limit(17), plan)
        free = dict(MOVE["vms"], x=dict(MOVE["vms"]["x"], demand=dict(ram=0)))
        check(limit(0, vms=free), DONE | dict(steps=[go("x", "b"), go("y", "a")]))

    def test_vm_that_needs_one_of_the_resources(self):
        """x needs no cpu, but its ram counts all the same."""
        room = dict(cpu=9, ram=9)
        s = dict(hosts=dict(a=room, b=room), arrival_limits=dict(b=dict(cpu=5, ram=2)), vms=dict(
            x=dict(service="x", demand=dict(cpu=0, ram=1), current="a"), y=dict(service="y", demand=dict(cpu=1, ram=2), current="a")))
        done = dict(assign=dict(x="b", y="b"), retired=[])
        self.assertIsNone(order(s, done))
        self.assertIsNotNone(order(s | dict(arrival_limits=dict(b=dict(cpu=5, ram=3))), done))

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_solver(self):
        from isc_placement.solve import propose
        r = propose(MOVE, 5)
        self.assertEqual((r["plan"]["steps"][0]["vm"], r["proven_optimal"]), ("y", True))
        self.assertTrue(r["receipt"]["arrival_limits_checked"])
        self.assertTrue(propose(limit(17), 5)["status"].startswith("infeasible"))
        with self.assertRaisesRegex(ValueError, "pools"):
            propose(limit(18, pools=dict(s=dict(remove=1))), 1)

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_fuller_layouts_leave_time(self):
        """More VMs can be placed by a layout with an order than the fullest one, which has none."""
        from isc_placement.solve import propose
        g = Random(13)      # Busy hosts, most with less free memory than one more VM needs.
        s = dict(hosts={}, vms={}, end_limits={})
        for h in range(14):
            rows = [(g.choice([8, 16, 16, 24, 32]), g.randint(1, 14)) for _ in range(7)]
            for i, (ram, cpu) in enumerate(rows):
                s["vms"][f"v{h}-{i}"] = dict(demand=dict(ram=ram, cpu=cpu), current=f"h{h}", service=f"{h}-{i}")
            ram, cpu = map(sum, zip(*rows))
            s["hosts"][f"h{h}"] = dict(ram=ram+g.choice([0, 0, 2, 4, 8]), cpu=max(cpu+1, 45))
            s["end_limits"][f"h{h}"] = dict(cpu=max(cpu, 40))
        for h in g.sample(range(14), 9):
            s["vms"][f"new{h}"] = dict(demand=dict(ram=g.choice([8, 16]), cpu=0), service=f"n{h}", eligible=[f"h{h}"], optional=True)
        r = propose(s, 10, executable=True)
        self.assertLess(len(r["receipt"]["unplaced"]), 9)
        self.assertGreater(r["receipt"]["moves"], 0)


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Kernel(unittest.TestCase):
    def verdict(self, source):
        run = lean(source)
        if run.returncode == 0:
            self.assertNotIn("sorry", run.stdout)
        return run.returncode == 0

    def test_replay(self):
        good = replay(MOVE, DONE | dict(steps=order(MOVE, DONE)))
        self.assertTrue(self.verdict(good))
        with self.assertRaisesRegex(ValueError, "explicit steps"):
            replay(MOVE, DONE)
        # The same plan with a limit just below what it reaches, in the snapshot and in both.
        tight = good.replace("(2,0,⟨18,1⟩)", "(2,0,⟨17,1⟩)")
        self.assertNotEqual(tight, good)
        self.assertFalse(self.verdict(tight))
        self.assertFalse(self.verdict(tight.replace("⟨2,0,18,", "⟨2,0,17,")))

    def test_other_proofs(self):
        """Proofs about every plan leave arrival limits out, and stay valid."""
        full = MOVE | dict(vms=dict(MOVE["vms"], extra=vm(20, None, ["a", "b"])))
        self.assertTrue(self.verdict(refutation(full)))
        plan = DONE | dict(steps=order(MOVE, DONE))
        source, proved, _ = optimality(MOVE, plan)
        self.assertTrue(self.verdict(source))
        self.assertIn("cost", str(proved))

    def test_stop_and_refusal(self):
        """A stop frees the room that a direct order cannot, unless the limit stands in its way too."""
        s = dict(hosts=hosts(a=10, b=10, c=6), arrival_limits=dict(a=dict(ram=9), b=dict(ram=9), c=dict(ram=5)),
                 vms=dict(x=vm(5, "a", ["b", "c"]), y=vm(4, "b", ["a"]), p=vm(4, "a", ["a"]), q=vm(4, "b", ["b"])))
        plan = dict(assign=dict(x="b", y="a", p="a", q="b"), retired=[])
        self.assertIsNone(order(s, plan))
        found = detour(s, plan, 1)
        self.assertEqual(found["extra_moves"], 1)
        self.assertTrue(self.verdict(detour_replay(s, plan | dict(steps=found["steps"]))[0]))
        self.assertIsNone(detour(s | dict(arrival_limits=s["arrival_limits"] | dict(c=dict(ram=4))), plan, 1))


if __name__ == "__main__":
    unittest.main()
