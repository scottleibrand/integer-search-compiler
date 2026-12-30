"""The balance goal: scores, the search against every layout, time series, and proofs."""
import importlib.util
import itertools
import math
import re
import shutil
import unittest
from collections import Counter
from fractions import Fraction
from random import Random

from isc_placement import Model, check
from isc_placement.proof import optimality, replay
from isc_placement.series import at_steps, check_series, propose_series, replays, whole
from test_policies import hosts, vm
from test_refute import lean

HAS_SOLVER = importlib.util.find_spec("ortools")
CPU = dict(cpu=dict(weight=1))


def goal(gain="0.01", **aims):
    return dict(balance=aims or CPU, min_gain=gain)


def score(s, a, moves):
    """The value of a layout, restated from the README apart from the package. Any retired host is empty."""
    load = {(h, r): Fraction(0) for h in s["hosts"] for r in s["hosts"][h]}
    for v, h in a.items():
        for r, x in s["vms"][v]["demand"].items():
            load[h, r] += Fraction(x)
    credit = s.get("departure_credit", {})
    for v, x in s["vms"].items():
        if x.get("current") not in (None, a.get(v)):
            for r, d in x["demand"].items():
                load[x["current"], r] += Fraction(d)*(1-Fraction(credit.get(r, 1)))
    total = Fraction(s["objective"]["min_gain"])*moves
    for k, aim in s["objective"]["balance"].items():
        if "guest" in aim:
            def fit(h, used):
                room = [min(Fraction(s["hosts"][h][r]), Fraction(s.get("end_limits", {}).get(h, {}).get(r, 10**6)))-used*load[h, r] for r in aim["guest"]]
                return max(0, min(math.floor(x/Fraction(g)) for x, g in zip(room, aim["guest"].values())))
            total += Fraction(aim.get("weight", 1))*sum(fit(h, 0)-fit(h, 1) for h in s["hosts"])
            total += Fraction(aim.get("keep_weight", 0))*max(0, aim.get("keep", 0)-sum(fit(h, 1) for h in s["hosts"]))
            continue
        tops = [max((load[h, r]/Fraction(row[r]) for r in aim.get("of", [k]) if Fraction(row[r])), default=0) for h, row in s["hosts"].items()]
        total += Fraction(aim.get("weight", 1))*(max(tops)+(sum(max(0, t-Fraction(aim["target"])) for t in tops) if "target" in aim else 0))
    return total


def fleet(g):
    hs = "abcd"[:g.randint(2, 4)]
    s = dict(hosts={h: dict(cpu=g.choice([8, 10, 12, 16]), ram=g.randint(8, 14)) for h in hs}, vms={})
    for i in range(g.randint(2, 5)):
        x = s["vms"][f"v{i}"] = dict(service=g.choice("pq"), demand=dict(cpu=g.randint(0, 5), ram=g.randint(0, 5)))
        if g.random() < .85:
            x["current"] = g.choice(hs)
        elif g.random() < .5:
            x["optional"] = True
        if g.random() < .2:
            x["eligible"] = sorted(g.sample(hs, g.randint(1, len(hs))))
        if g.random() < .2:
            x["move_cost"] = g.randint(0, 3)
    aims = {}
    for r in g.sample(["cpu", "ram"], g.randint(1, 2)):
        aims[r] = dict(weight=g.choice([1, 2, "0.5"]))
        if g.random() < .5:
            aims[r]["target"] = g.choice(["0.2", "0.4", "0.5", 0])
    if g.random() < .1:
        aims["both"] = dict(of=["cpu", "ram"])
    s["objective"] = dict(balance=aims, min_gain=g.choice([0, "0.01", "0.1", "0.3"]))
    if g.random() < .2:
        s["departure_credit"] = dict(cpu=g.choice([0, "0.5"]))
    if g.random() < .2:
        s["existing_violations"] = "no_worse"
    if g.random() < .2:
        s["max_moves"] = g.randint(0, 2)
    if g.random() < .2:
        s["service_caps"] = dict(p=g.randint(1, 2))
    if g.random() < .15:
        s["retire"] = 1
    if g.random() < .4 and "retire" not in s:
        aims["room"] = dict(guest=dict(cpu=g.choice([1, 2, "2.5", 3]), ram=g.choice([1, 2, "0.7"])), weight=g.choice([1, "0.1", "0.05"]))
        if g.random() < .5:
            aims["room"].update(keep=g.randint(1, 9), keep_weight=g.choice([1, "0.3"]))
        if g.random() < .3:
            s["end_limits"] = {h: dict(cpu=g.randint(5, 9)) for h in hs if g.random() < .5}
            s["end_limits"] = {h: x for h, x in s["end_limits"].items() if x["cpu"] < s["hosts"][h]["cpu"]}
        if g.random() < .3:
            s["objective"]["balance"] = dict(room=aims["room"])
    if g.random() < .15:
        s["host_failure"] = dict(others=g.choice(["down", "restart"]))
    return s


def every(s):
    """The best (weight unplaced, value) over every layout that passes check()."""
    best = None
    for gone in itertools.combinations(s["hosts"], s.get("retire", 0)):
        for to in itertools.product(*(x.get("eligible", list(s["hosts"]))+[None]*x.get("optional", False) for x in s["vms"].values())):
            plan = dict(assign={v: h for v, h in zip(s["vms"], to) if h}, retired=list(gone))
            try:
                r = check(s, plan)
            except ValueError as e:
                if "found no room" in str(e):
                    raise
                continue
            row = len(r.get("unplaced", [])), Fraction(r["balance"]["value"])
            if not gone:
                assert row[1] == score(s, plan["assign"], r.get("cost", r["moves"])), (s, plan)
            best = min(best or row, row)
    return best


class Balance(unittest.TestCase):
    def test_score(self):
        s = dict(hosts=dict(a=dict(cpu=10, ram=10), b=dict(cpu=20, ram=10), c=dict(cpu=10, ram=10)), vms=dict(
            x=dict(service="x", demand=dict(cpu=6, ram=1), current="a"), y=dict(service="y", demand=dict(cpu=3, ram=1), current="a"),
            z=dict(service="z", demand=dict(cpu=6, ram=1), current="c")),
            objective=goal(cpu=dict(weight=2, target="0.5"), ram=dict()))
        r = check(s, dict(assign=dict(x="a", y="b", z="c"), retired=[]))["balance"]
        # cpu 0.9, 0, 0.6 becomes 0.6, 0.15, 0.6. ram 0.2 becomes 0.1.
        self.assertEqual((r["start"], r["end"], r["price"], r["value"]), ("3", "17/10", "1/100", "171/100"))
        self.assertEqual(r["resources"]["cpu"]["start"], dict(peak="9/10", host="a", above_target="1/2", hosts_above=["a", "c"]))
        self.assertEqual(r["resources"]["ram"]["end"], dict(peak="1/10", host="a"))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_room_for_guests(self):
        """Host a is full on memory with CPU free, and b the other way around. An exchange makes room on both."""
        from isc_placement.solve import propose
        x = lambda cpu, ram, h: dict(service=f"{h}{cpu}{ram}", demand=dict(cpu=cpu, ram=ram), current=h)
        s = dict(hosts=dict(a=dict(cpu=10, ram=10), b=dict(cpu=10, ram=10)),
                 vms=dict(p=x(1, 5, "a"), q=x(1, 4, "a"), r=x(5, 1, "b"), s=x(4, 1, "b")),
                 objective=goal("0.5", room=dict(guest=dict(cpu=2, ram=2))))
        r = propose(s, 5)
        self.assertTrue(r["proven_optimal"])
        room = r["receipt"]["balance"]["resources"]["room"]
        self.assertEqual((room["start"], room["end"], r["receipt"]["moves"]), (
            dict(guests=0, by_host=dict(a=0, b=0)), dict(guests=4, by_host=dict(a=2, b=2)), 2))
        self.assertEqual(propose(s | dict(retire=0), 5)["receipt"]["moves"], 2)
        with self.assertRaisesRegex(ValueError, "retire"):
            Model(s | dict(retire=1))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_keep_the_last_large_slot(self):
        from isc_placement.fit import fit
        from isc_placement.solve import propose
        # A small VM on a would leave the lower peak, but b has the only room for a large one.
        s = dict(hosts=dict(a=dict(ram=10), b=dict(ram=20)), vms=dict(x=vm(4, "a"), y=vm(8, "b")),
                 objective=goal(large=dict(guest=dict(ram=12), weight="0.01", keep=1, keep_weight=1)))
        small = dict(service="s", demand=dict(ram=2))
        self.assertEqual(fit({k: x for k, x in s.items() if k != "objective"}, small)["hosts"], ["b", "a"])
        r = fit(s, small, direct=True)
        self.assertEqual((r["hosts"], r["receipt"]["balance"]["resources"]["large"]["end"]),
                         (["a", "b"], dict(guests=1, by_host=dict(a=0, b=1), short=0)))
        self.assertEqual(fit(s, dict(service="s", demand=dict(ram=13)), direct=True)["verdict"], "not_now")
        s["vms"]["z"] = vm(2, "b")      # Now it is worth a move to get the slot back.
        r = propose(s, 5)
        self.assertEqual((r["proven_optimal"], r["plan"]["assign"]["z"], r["receipt"]["moves"]), (True, "a", 1))

    def test_invalid(self):
        s = dict(hosts=hosts(a=5), vms=dict(x=vm(1, "a")))
        for objective in (dict(balance=dict(ram={})), dict(min_gain=1), goal(cpu={}), goal(ram=dict(weight=0)), goal(ram=dict(of=[])),
                          goal(ram=dict(peak=1)), goal(a=dict(guest={})), goal(a=dict(guest=dict(ram=0))), goal(a=dict(guest=dict(cpu=1))),
                          goal(a=dict(guest=dict(ram=1), of=["ram"])),
                          goal(a=dict(guest=dict(ram=1), keep=1)), goal(a=dict(guest=dict(ram=1), keep=0, keep_weight=1)), goal(ram=dict(keep=1, keep_weight=1)), goal(-1, ram={}), goal(ram={}) | dict(peak_over="changed_hosts"), dict(balance={}, min_gain=0)):
            with self.assertRaises(ValueError, msg=objective):
                Model(s | dict(objective=objective))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_every_layout(self):
        from isc_placement.solve import propose
        g, seen = Random(4), Counter()
        for _ in range(400):
            s = fleet(g)
            want = every(s)
            r = propose(s, 10)
            if want is None:
                self.assertTrue(r["status"].startswith("infeasible"), (s, r))
                seen["none"] += 1
                continue
            got = len(r["receipt"].get("unplaced", [])), Fraction(r["receipt"]["balance"]["value"])
            self.assertTrue(r["proven_optimal"], (s, r))
            self.assertEqual(got, want, (s, r))
            self.assertTrue(all(row["proven"] for row in r["objectives"]))
            seen["moves"] += r["receipt"]["moves"] > 0
            seen["stays"] += r["receipt"]["moves"] == 0
        self.assertGreater(min(seen.values()), 20, seen)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_each_move_has_to_pay(self):
        from isc_placement.solve import propose
        s = dict(hosts=hosts(a=100, b=100), vms={f"v{i}": vm(10, "a") for i in range(6)})
        for gain, moves in ((0, 3), ("0.09", 3), ("0.11", 0)):     # Each move takes 0.1 off the peak.
            r = propose(s | dict(objective=goal(gain, ram={})), 5)
            self.assertEqual((r["receipt"]["moves"], r["proven_optimal"], [x["name"] for x in r["objectives"]]), (moves, True, ["balance", "cost"]))
        # A host that cannot cool hides the others, unless there is a target.
        s = dict(hosts=hosts(a=10, b=10, c=10), vms=dict(big=vm(9, "a", ["a"]), x=vm(4, "b"), y=vm(4, "b")))
        self.assertEqual(propose(s | dict(objective=goal(ram={})), 5)["receipt"]["moves"], 0)
        r = propose(s | dict(objective=goal(ram=dict(target="0.5"))), 5)
        self.assertEqual((r["receipt"]["moves"], r["receipt"]["balance"]["resources"]["ram"]["end"]["hosts_above"]), (1, ["a"]))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_no_time(self):
        """Changing nothing is an answer only if it is known to be the best one."""
        from unittest.mock import patch
        from isc_placement.solve import Search, propose
        s = dict(hosts=hosts(a=100, b=100), vms={f"v{i}": vm(10, "a") for i in range(6)}, objective=goal(ram={}))
        with patch.object(Search, "build", side_effect=TimeoutError):
            r = propose(s, 1, executable=True)      # The direct moves need no solver.
            self.assertEqual((r["status"], r["receipt"]["moves"], r["stopped"]), ("feasible", 3, "time limit"))
            self.assertIn("ran out", r["reason"])
            with patch("isc_placement.solve.Descent.run"), patch("isc_placement.solve.quick", return_value=[]):
                r = propose(s, 1, executable=True)
        self.assertEqual((r["status"], r["receipt"]["moves"], r["proven_optimal"]), ("feasible", 0, False))
        self.assertIn("change nothing", r["reason"])

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_with_order_and_failures(self):
        """Steps, extra moves and host failures: at best as good as without them, and check() agrees."""
        from isc_placement.solve import propose
        g, moved = Random(9), 0
        for _ in range(120):
            s = fleet(g)
            want, r = every(s), propose(s, 5, executable=True, extra_moves=g.choice([0, 0, 1]))
            if "plan" not in r:
                continue
            self.assertEqual(r["receipt"], check(s, r["plan"]))
            got = len(r["receipt"].get("unplaced", [])), Fraction(r["receipt"]["balance"]["value"])
            self.assertGreaterEqual(got, want, (s, r))
            moved += r["receipt"]["moves"] > 0
            if not r.get("rejected_without_order") and r["proven_optimal"]:
                self.assertEqual(got, want, (s, r))
        self.assertGreater(moved, 30)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_series(self):
        g, seen = Random(6), Counter()
        for _ in range(100):
            s = fleet(g)
            s.pop("retire", None)
            for x in s["vms"].values():
                x["demand"]["cpu"] = [g.randint(0, 5) for _ in range(5)]
            if g.random() < .4:
                s["host_load"] = {"a": dict(cpu=[g.randint(0, 8) for _ in range(5)])}
            try:
                Model(at_steps(s))
            except ValueError:
                continue
            want, r = every_step(s), propose_series(s, 10)
            if want is None:
                self.assertNotIn("plan", r)
                continue
            got = len(r["receipt"].get("unplaced", [])), Fraction(r["receipt"]["balance"]["value"])
            self.assertEqual((got, r["proven_optimal"]), (want, True), (s, r))
            slow = check(at_steps(s), whole(s, r["plan"]))["balance"]
            fast = check_series(s, r["plan"])["balance"]
            for row in fast["resources"].values():
                for side in row.values():
                    seen["steps"] += side.pop("time_step", None) is not None
            self.assertEqual(slow, fast, (s, r))
            seen["moves"] += r["receipt"]["moves"] > 0
        self.assertGreater(min(seen["moves"], seen["steps"]), 20, seen)


def every_step(s):
    best, names = None, [v for v in s["vms"]]
    for to in itertools.product(*(x.get("eligible", list(s["hosts"]))+[None]*x.get("optional", False) for x in s["vms"].values())):
        try:
            r = check(at_steps(s), whole(s, dict(assign={v: h for v, h in zip(names, to) if h}, retired=[])))
        except ValueError:
            continue
        row = len(r.get("unplaced", [])), Fraction(r["balance"]["value"])
        best = min(best or row, row)
    return best


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Kernel(unittest.TestCase):
    S = dict(hosts=dict(a=dict(cpu=10, ram=10), b=dict(cpu=20, ram=10), c=dict(cpu=10, ram=10)), vms=dict(
        x=dict(service="x", demand=dict(cpu=6, ram=1), current="a"), y=dict(service="y", demand=dict(cpu=3, ram=1), current="a"),
        z=dict(service="z", demand=dict(cpu=6, ram=1), current="c")), objective=goal(cpu=dict(weight=2, target="0.5"), ram=dict(weight="0.3"), room=dict(guest=dict(cpu=2, ram="1.5"), weight="0.1", keep=12, keep_weight="0.2")),
        end_limits=dict(b=dict(cpu=12)), departure_credit=dict(cpu="0.5"), host_failure=dict(others="down"))
    PLAN = dict(assign=dict(x="a", y="b", z="c"), retired=[], steps=[dict(vm="y", to="b")])

    def judge(self, source, *changes):
        r = lean(source)
        self.assertEqual(r.returncode, 0, r.stdout)
        self.assertNotIn("sorryAx", r.stdout)
        for old, new in changes:
            self.assertIn(old, source)
            self.assertNotEqual(lean(source.replace(old, new, 1)).returncode, 0, (old, new))

    def test_replay(self):
        source = replay(self.S, self.PLAN)
        self.assertIn("theorem pays", source)
        self.judge(source, ("def last : List (List Rat) := [[mkRat 3 4", "def last : List (List Rat) := [[mkRat 5 8"),
                   ("def first : List (List Rat) := [[mkRat 9 10", "def first : List (List Rat) := [[mkRat 1 1"), ("lastScore : score aims last = mkRat ", "lastScore : score aims last = mkRat 1"))
        line = re.search(r"^def last : .*$", source, re.M)[0]
        head, guests = line.rsplit("[", 1)      # They come last, with the number for empty hosts at the end.
        last = guests.rindex("mkRat ")
        self.judge(source, (line, head+"["+guests[:last]+"mkRat 9"+guests[last+6:]), ("],12,⟨", "],13,⟨"))
        self.judge(source, (line, head+"["+guests.replace("mkRat ", "mkRat 1", 1)))
        with self.assertRaisesRegex(ValueError, "best balance"):
            optimality(self.S, self.PLAN)

    def test_series(self):
        s = self.S | dict(vms={v: x | dict(demand=dict(cpu=[x["demand"]["cpu"], 1, 2+(v == "z")], ram=1)) for v, x in self.S["vms"].items()})
        sources = list(replays(s, self.PLAN, 2))
        self.assertEqual(len(sources), 2)
        for source in sources:
            self.judge(source, ("def lastOfAll : List (List Rat) := [[mkRat 3 4", "def lastOfAll : List (List Rat) := [[mkRat 0 1"))


if __name__ == "__main__":
    unittest.main()
