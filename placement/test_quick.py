"""The quick start of balance searches: its own scores, and that no search ends worse than one best move at a time."""
import importlib.util
import unittest
from collections import Counter
from fractions import Fraction
from random import Random
from time import monotonic
from unittest.mock import patch

from isc_placement import Model, check
from isc_placement.series import check_series, timed

HAS_SOLVER = importlib.util.find_spec("ortools")


def fleet(g, series, big=False):
    hs = [f"h{i}" for i in range(g.randint(4, 6) if big else g.randint(2, 4))]
    s = dict(hosts={h: dict(cpu=g.choice([80, 100]), ram=100) for h in hs}, vms={}, existing_violations="no_worse")
    for i in range(g.randint(15, 25) if big else g.randint(3, 8)):
        cpu, at = g.randint(1, 12 if big else 25), g.choice(hs[:3])
        s["vms"][f"v{i}"] = dict(service=f"s{i % 5}", current=at, demand=dict(ram=g.randint(1, 10 if big else 25),
                                 cpu=[g.randint(0, cpu) for _ in range(4)] if series else cpu)) | (
            dict(eligible=sorted({at, g.choice(hs)})) if g.random() < .2 else {}) | (dict(move_cost=g.randint(1, 3)) if g.random() < .3 else {})
    aims = dict(cpu=dict(weight=g.randint(1, 3)) | (dict(target="0.5") if g.random() < .5 else {}))
    if g.random() < .5:
        aims["ram"] = dict(weight=1)
    if g.random() < .4:
        aims["room"] = dict(guest=dict(ram=20, cpu=15), weight="0.1") | (dict(keep=2, keep_weight="0.5") if g.random() < .5 else {})
    s["objective"] = dict(balance=aims, min_gain=g.choice([0, "0.01", "0.05"]))
    if g.random() < .3:
        s["service_caps"] = dict(s0=g.randint(1, 2), s1=2)
    if g.random() < .3:
        s["apart"] = [["v0", "v1"]]
    if g.random() < .3:
        s["max_moves"] = g.randint(1, 4)
    if g.random() < .2:
        s["departure_credit"] = dict(ram="0.5")
    if g.random() < .2:
        s["end_limits"] = {h: dict(cpu=75) for h in hs}
    if g.random() < .2:
        s["arrival_limits"] = {h: dict(cpu=70) for h in hs}
    if series and g.random() < .3:
        s["host_load"] = {hs[0]: dict(cpu=[g.randint(20, 60) for _ in range(4)])}
    return s


def value(judge, s, plan):
    return Fraction(judge(s, plan)["balance"]["value"])


def one_at_a_time(judge, s, most=99):
    """The best single move by the package's judge, again and again, or None if the start breaks a rule."""
    plan = dict(assign={v: x["current"] for v, x in s["vms"].items()}, retired=[], steps=[])
    try:
        best = value(judge, s, plan)
    except ValueError:
        return None
    for _ in range(most):
        found = None
        for v, h in plan["assign"].items():
            if h != s["vms"][v]["current"]:
                continue
            for to in s["hosts"]:
                if to == h:
                    continue
                new = dict(assign=plan["assign"] | {v: to}, retired=[], steps=plan["steps"]+[dict(vm=v, to=to)])
                try:
                    x = value(judge, s, new)
                except ValueError:
                    continue
                if x < best and (found is None or x < found[0]):
                    found = x, new
        if not found:
            return best
        best, plan = found
    return best


@unittest.skipUnless(HAS_SOLVER, "requires solve extra")
class Quick(unittest.TestCase):
    def test_scores(self):
        """Every quick plan passes the judge, with the score that the quick search gave it."""
        from isc_placement.quick import quick
        from isc_placement.tape import Tape
        g, seen = Random(1), Counter()
        for i in range(500):
            s = fleet(g, i % 2)
            tape = Tape(s) if timed(s) else None
            m = tape.m if tape else Model(s)
            judge = check_series if tape else check
            if one_at_a_time(judge, s, 0) is None:
                continue        # It takes more than one move to follow the rules.
            for x, plan in quick(m, monotonic()+60, tape, width=5):
                got = value(judge, s, plan)
                self.assertAlmostEqual(float(got), x, 8)
                seen[bool(tape), len(plan["steps"])] += 1
        for k in (False, True):
            self.assertGreater(sum(n for (t, _), n in seen.items() if t == k), 500, seen)

    def test_never_worse_than_one_at_a_time(self):
        from isc_placement.curve import propose_curve
        from isc_placement.series import propose_series
        from isc_placement.solve import propose
        g, better, ran = Random(2), 0, 0
        for i in range(32):
            s = fleet(g, i % 2, big=True)
            judge, run = (check_series, propose_series) if timed(s) else (check, propose)
            simple = one_at_a_time(judge, s)
            if simple is None:
                continue
            r = run(s, 1, executable=True)
            self.assertEqual(r["status"], "feasible")
            got = value(judge, s, r["plan"])
            self.assertLessEqual(got, simple)
            better, ran = better+(got < simple), ran+1
            if i % 4 < 2:
                c = propose_curve(s, 1, 6, executable=True)
                for row in c["curve"]:
                    judge(s, row["plan"])
                    self.assertTrue("steps" in row["plan"] or not row["moves"])
        self.assertGreater(ran, 20)
        self.assertGreater(better, 3)

    def test_solver_finds_nothing(self):
        """The plan to begin with comes back whole, with its steps. It used to lose them."""
        from isc_placement.curve import propose_curve
        from isc_placement.series import propose_series
        g, moved = Random(3), 0
        for i in range(12):
            s = fleet(g, True, big=True)
            if one_at_a_time(check_series, s, 0) is None:
                continue
            with patch("isc_placement.solve.propose", return_value=dict(status="unknown")):
                r, c = propose_series(s, 1, executable=True), propose_curve(s, 1, 4, executable=True)
            if r["status"] == "unknown":
                self.assertEqual(r["unchanged"]["receipt"]["moves"], 0)     # Nothing better was found in time.
            else:
                self.assertFalse(r["proven_optimal"])
                check_series(s, r["plan"])
                moved += r["receipt"]["moves"] > 0
            for row in c["curve"]:
                check_series(s, row["plan"])
        self.assertGreater(moved, 4)

    def test_worse_plan_does_not_replace_the_start(self):
        """A plan that looks good at the time steps searched can be worse over all of them."""
        from isc_placement.series import propose_series
        s = dict(hosts=dict(a=dict(cpu=100), b=dict(cpu=100)), objective=dict(balance=dict(cpu=dict(weight=1)), min_gain=0), vms={
            v: dict(service=v, current="a", demand=dict(cpu=xs)) for v, xs in dict(x=[40, 10], y=[30, 10], z=[1, 1]).items()})
        stay = dict(assign=dict(x="a", y="a", z="b"), retired=[], steps=[dict(vm="z", to="b")])
        with patch("isc_placement.solve.propose", side_effect=lambda t, *a, **k: dict(
                status="feasible", proven_optimal=False, plan=stay, receipt=check_series(s, stay))):
            r = propose_series(s, .5, executable=True)
        self.assertEqual(r["receipt"]["balance"]["value"], "2/5")

    def test_other_load(self):
        """The stand-in for load that no VM explains is in no plan, also if time runs out with nothing changed. That used to fail."""
        from isc_placement.curve import propose_curve
        from isc_placement.quick import Quick
        from isc_placement.series import propose_series
        g, seen = Random(8), Counter()
        for i in range(12):
            s = fleet(g, True, big=True)
            s["host_load"] = {h: dict(cpu=[g.randint(20, 60) for _ in range(4)]) for h in s["hosts"]}
            if one_at_a_time(check_series, s, 0) is None:
                continue
            for idle in (False, True):
                with patch("isc_placement.solve.Search.build", side_effect=TimeoutError), patch(
                        "isc_placement.solve.Descent.run" if idle else "isc_placement.solve.BIG", **({} if idle else dict(new=2**61))), patch(
                        "isc_placement.quick.Quick.run", **(dict(return_value=[]) if idle else dict(new=Quick.run))):
                    c, r = propose_curve(s, .6, 3, executable=True), propose_series(s, .3, executable=True)
                self.assertTrue(c["curve"])
                for plan in [x["plan"] for x in c["curve"]]+[r["plan"] if "plan" in r else r["unchanged"]["plan"]]:
                    self.assertEqual(plan["assign"].keys(), s["vms"].keys())
                seen[r["status"]] += 1
        self.assertTrue(seen["unknown"] and seen["feasible"], seen)

    def test_accept(self):
        """Every plan that comes back was accepted, the quick ones and shortened ones too, and quick ones are still used."""
        from isc_placement.curve import propose_curve
        from isc_placement.series import propose_series
        from isc_placement.solve import propose
        g, seen = Random(9), Counter()
        for i in range(12):
            s, asked = fleet(g, i % 2, big=True), set()
            judge, run = (check_series, propose_series) if timed(s) else (check, propose)
            if one_at_a_time(judge, s, 0) is None:
                continue
            still = min(s["vms"], key=lambda v: -sum(x if type(x) is int else max(x) for x in s["vms"][v]["demand"].values()))

            def accept(plan, receipt):
                self.assertIn("steps", plan)
                good = plan["assign"][still] == s["vms"][still]["current"]
                if good:
                    asked.add(tuple((x.get("vm"), x.get("to")) for x in plan["steps"]))
                return good
            with patch("isc_placement.solve.Search.build", side_effect=TimeoutError):       # The solver is no help here.
                r, c = run(s, .6, executable=True, accept=accept), propose_curve(s, .6, 3, executable=True, accept=accept)
            for plan in [x["plan"] for x in c["curve"]]+[r["plan"]]*("plan" in r):
                if plan.get("steps"):
                    self.assertIn(tuple((x.get("vm"), x.get("to")) for x in plan["steps"]), asked)
                    seen["moves"] += 1
        self.assertGreater(seen["moves"], 10)

    def test_large_numbers(self):
        """Many VMs, uneven capacities and fine weights. This used to be refused as too fine for the solver."""
        from isc_placement.solve import propose
        g = Random(1)
        s = dict(hosts={f"h{i}": dict(ram=1031+2*i, cpu=997+6*i) for i in range(12)}, vms={
            f"v{i}": dict(service=f"s{i}", current=f"h{i % 5}", demand=dict(ram=g.randint(1, 40), cpu=g.randint(1, 40))) for i in range(180)},
            existing_violations="no_worse")
        for weight, scale in ("8.1234567891", 1_000_000), ("32.1234567891", 10_000):
            r = propose(s | dict(objective=dict(balance=dict(cpu=dict(weight=weight, target="0.543"), ram=dict(weight="0.77")), min_gain="0.000123")), 4)
            self.assertEqual(r["status"], "feasible")
            self.assertEqual((r["peak_exact"], r["peak_scale"]), (False, scale))

    def test_start_is_over(self):
        from isc_placement.curve import propose_curve
        from isc_placement.series import propose_series
        from isc_placement.solve import propose
        vm = lambda cpu, h: dict(service="s", current=h, demand=dict(cpu=cpu), eligible=[h])
        goal = dict(objective=dict(balance=dict(cpu=dict(weight=1)), min_gain=0))
        s = dict(hosts=dict(a=dict(cpu=10), b=dict(cpu=10)), vms=dict(x=vm(7, "a"), y=vm(5, "a"), z=vm(1, "b"))) | goal
        r = propose(s, 2)
        self.assertEqual(r["starts_over"], [dict(host="a", resource="cpu", kind="capacity", load="12", limit="10")])
        self.assertIn("a: cpu 12 of 10", r["reason"])
        s["vms"] = dict(x=vm([2, 7, 6], "a"), y=vm([1, 5, 5], "a"), z=vm([1, 1, 1], "b"))
        for r in (propose_series(s, 2), propose_curve(s, 2, 3)):
            self.assertEqual(r["starts_over"], [dict(host="a", resource="cpu", kind="capacity", load="12", limit="10", time_step=1)])
            self.assertEqual(r["reason"].count("a: cpu 12 of 10 at time step 1"), 1, r["reason"])
        r = propose_series(s | dict(existing_violations="no_worse", end_limits=dict(a=dict(cpu=11))), 2)
        self.assertEqual([(x["kind"], x["limit"]) for x in r["starts_over"]], [("end_limits", "11")])



if __name__ == "__main__":
    unittest.main()
