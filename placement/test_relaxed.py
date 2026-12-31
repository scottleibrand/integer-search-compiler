"""The bound on a balance from prices: against every layout, and its proof in Lean."""
import importlib.util
import itertools
import json
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from fractions import Fraction
from pathlib import Path
from random import Random
from unittest.mock import patch

from isc_placement import Model, check
from isc_placement.proof import library
from isc_placement.series import bare, check_series, propose_series
from isc_placement.tape import Tape
from test_full import site

LEAN = shutil.which("lean")


def small(g):
    hs, steps = ["a", "b", "c"], g.choice([0, 2])

    def amount():
        return [g.randint(1, 9) for _ in range(steps)] if steps else g.randint(1, 9)
    vms = {f"v{k}": dict(service=f"v{k}", demand=dict(cpu=amount(), ram=g.randint(1, 5)), current=g.choice(hs[:2])) for k in range(5)}
    for x in vms.values():
        if g.random() < .2:
            x["eligible"] = [x["current"]]
        if g.random() < .2:
            x["move_cost"] = 3
    goal = dict(cpu=dict(target=g.choice(["0.3", "0.5", "0.7"]), weight=g.choice([1, 2, "0.3"])))
    if g.random() < .5:
        goal["ram"] = {}
    for k in range(g.choice([0, 0, 1, 2])):      # Room for whole guests.
        need = dict(cpu=g.choice([3, "4.5", 7])) | (dict(ram=g.choice([2, "2.5"])) if g.random() < .5 else {})
        goal[f"guest{k}"] = dict(guest=need, weight=g.choice(["0.1", "0.35"])) | (dict(keep=g.randint(1, 9), keep_weight=g.choice(["0.2", 1])) if g.random() < .5 else {})
    if len(goal) > 2 and g.random() < .5:
        del goal["cpu"]
    s = dict(hosts={h: dict(cpu=g.choice([20, 30, "40.5"]), ram=g.choice([10, 15, 25])) for h in hs}, vms=vms, existing_violations="no_worse",
             objective=dict(balance=goal, min_gain=g.choice(["0", "0.01", "0.1"])))
    if g.random() < .4:
        s["end_limits"] = {h: dict(cpu=g.choice([12, 18])) for h in hs}
    if g.random() < .7:
        s["max_moves"] = g.randint(0, 3)
    return s, steps


@unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
class Relaxed(unittest.TestCase):
    def test_repeated_jumps_come_last(self):
        """A job at the same time each day is real. Bad data on one day comes first, with the steps beside it, and once for two resources."""
        from math import sin
        from isc_placement.series import jumps
        g, hs = Random(8), [f"h{i}" for i in range(6)]
        rows = {h: [round(30+15*sin(t/144*6.283)+g.random()+30*(t % 144 == 20)+(t in (400, 401, 402))*(40 if t == 401 else 18)*(h != "h5"), 2) for t in range(144*6)] for h in hs}
        s = dict(hosts={h: dict(cpu=100, busy=100) for h in hs}, objective=dict(balance=dict(cpu={}), min_gain=0),
                 vms={"v"+h: dict(service=h, demand=dict(cpu=list(map(str, xs)), busy=list(map(str, xs))), current=h) for h, xs in rows.items()})
        first, *rest = jumps(Tape(s))
        self.assertEqual(first, dict(time_step=401, first=400, last=402, hosts=5, resources=["busy", "cpu"], days=5, same_on=0))
        self.assertEqual({(x["time_step"], x["hosts"], x["same_on"]) for x in rest}, {(20+144*k, 6, 5) for k in range(6)})

    def test_bound_with_and_without_cost(self):
        """The bound with the cost of moves is never below the one without, also if time runs out during the first."""
        from isc_placement import relaxed as r
        real, calls = r.relaxed, []

        def late(m, until, tape=None, goal=None):
            calls.append(m.min_gain)
            return None if m.min_gain else real(m, until, tape, goal)
        g = Random(11)
        for i in range(6):
            s = site(g, hosts=6, each=4) | dict(max_moves=4)
            with patch("isc_placement.relaxed.relaxed", late if i % 2 else real):
                out, prices = r.lower(s, 10)
            self.assertGreaterEqual(Fraction(out["at_least"]), Fraction(out["without_move_cost"]))
            self.assertLessEqual(prices.bound(), Fraction(out["at_least"]))
        self.assertTrue(any(calls) and not all(calls))

    def test_every_layout(self):
        """No layout of small sites is below the bound, also for prices that make no sense."""
        from isc_placement.relaxed import FINE, relaxed
        g, seen = Random(1), Counter()
        for _ in range(150):
            s, steps = small(g)
            tape = Tape(s) if steps else None
            low, prices = relaxed(tape.m if tape else Model(s), float("inf"), tape)
            self.assertEqual(low, prices.bound())
            seen["guests"] += bool(prices.cut)
            seen["keep"] += any(prices.extra.values())
            for row in prices.share, prices.limit, prices.cut:
                for k in row:
                    row[k] = g.choice([row[k], g.randrange(FINE//10)])
            wild = prices.trimmed().bound()
            best = None
            for to in itertools.product(*(x.get("eligible", s["hosts"]) for x in s["vms"].values())):
                try:
                    x = Fraction((check_series if steps else check)(s, dict(assign=dict(zip(s["vms"], to)), retired=[]))["balance"]["value"])
                except ValueError:
                    continue
                best = x if best is None else min(best, x)
            if best is not None:
                self.assertLessEqual(low, best)
                self.assertLessEqual(wild, best)
                seen["tight"] += best-low < Fraction(1, 10**6)
                seen["all"] += 1
        self.assertGreater(seen["tight"], seen["all"]/5, seen)
        self.assertGreater(min(seen["guests"], seen["keep"]), 15, seen)

    def test_bounds_for_every_number_of_moves(self):
        """One model gives a bound for each number of moves. None is above the best layout with as many, and few are looser than on their own."""
        g, seen = Random(12), Counter()
        for _ in range(60):
            s, steps = small(g)
            tape = Tape(s) if steps else None
            m = tape.m if tape else Model(s)
            top = min(4, len(s["vms"]))
            if tape:
                tape = tape.like(s | dict(max_moves=top))
            m = tape.m if tape else Model(s | dict(max_moves=top))
            from isc_placement.relaxed import relaxed
            found = relaxed(m, float("inf"), tape, sizes=range(1, top+1))
            for n, low in (found or {}).items():
                part = s | dict(max_moves=n)
                judge = check_series if steps else check
                for hs in itertools.product(s["hosts"], repeat=len(s["vms"])):
                    try:
                        r = judge(part, dict(assign=dict(zip(s["vms"], hs)), retired=[]))
                    except ValueError:
                        continue
                    self.assertLessEqual(low, Fraction(r["balance"]["value"]), (part, hs))
                    seen["layouts"] += 1
                own = relaxed(Tape(part).m if steps else Model(part), float("inf"), Tape(part) if steps else None)
                seen["same"] += own is None or low >= own[0]-Fraction(1, 10**5)
                seen["all"] += 1
        self.assertGreater(seen["layouts"], 500)
        self.assertGreater(seen["same"], .95*seen["all"], seen)

    def test_curve_reads_once(self):
        """A curve reads the loads once, and every row has a bound that its score does not beat, whatever the time per row."""
        from isc_placement.curve import propose_curve
        s, reads = site(Random(13), hosts=6, each=4), []
        s["hosts"] = {h: row | dict(ram=99) for h, row in s["hosts"].items()}      # Room to move.
        real = Tape.read
        with patch.object(Tape, "read", lambda self, x: reads.append(1) or real(self, x)):
            r = propose_curve(s, 5, 4, executable=True)
        self.assertEqual(len(reads), 1)
        self.assertGreater(len(r["curve"]), 1)
        for row in r["curve"]:
            self.assertLessEqual(Fraction(row["at_least"]), Fraction(row["score"]))
            self.assertEqual({k: x for k, x in check_series(s, row["plan"]).items() if k != "seconds"}, row["receipt"])

    def test_warning(self):
        """Steps at which most hosts jump at once are named. One host alone, or a load that rises everywhere for long, is not."""
        from isc_placement.series import jumps
        g = Random(6)
        s = dict(hosts={f"h{i}": dict(cpu=100) for i in range(6)}, vms={f"v{i}": dict(service=f"v{i}", demand=dict(cpu=[20+g.randint(0, 3)+10*(t > 60) for t in range(120)]), current=f"h{i}") for i in range(6)},
                 objective=dict(balance=dict(cpu=dict(target="0.7")), min_gain=0))
        self.assertEqual(jumps(Tape(s)), [])
        s["vms"]["v0"]["demand"]["cpu"][30] = 90
        self.assertEqual(jumps(Tape(s)), [])
        for i in range(4):
            s["vms"][f"v{i}"]["demand"]["cpu"][40] = 80
        self.assertEqual([(x["time_step"], x["first"], x["last"], x["hosts"], x.get("same_on", 0)) for x in jumps(Tape(s))], [(40, 40, 40, 4, 0)])
        r = propose_series(s, 1)
        self.assertEqual((r["many_hosts_jump"]["of"], r["many_hosts_jump"]["steps"][0]["time_step"]), (6, 40))

    def test_tighter_for_many_moves(self):
        from isc_placement.balance import least
        from isc_placement.relaxed import relaxed
        g = Random(2)
        for _ in range(5):
            t = Tape(site(g, hosts=8, each=5) | dict(max_moves=16))
            self.assertGreater(relaxed(t.m, float("inf"), t)[0], least(t.m, t))

    def test_accept_sees_no_bad_plan(self):
        """accept() is not asked about plans that fail at some time step."""
        from isc_placement.curve import propose_curve
        g, asked = Random(3), Counter()
        for _ in range(8):
            s = site(g, hosts=5, each=4, steps=30, room=(1, 3))
            for x in s["hosts"].values():
                x["cpu"] += 5       # Room for more than one plan, but some time steps are close.

            def accept(plan, receipt):
                check_series(s, bare(s, plan))
                asked["good"] += 1
                return g.random() < .7
            r = propose_series(s, 1, executable=True, accept=accept)
            self.assertEqual(r["status"], "feasible")
            for row in propose_curve(s, 1, 3, executable=True, accept=accept)["curve"]:
                if "at_least" in row:
                    asked["bound"] += 1
                    self.assertLessEqual(Fraction(row["at_least"]), Fraction(row["score"]))
        self.assertGreater(min(asked["good"], asked["bound"]), 10, asked)

    @unittest.skipUnless(LEAN, "requires Lean")
    def test_lean(self):
        """The proofs hold, and altered ones do not."""
        from isc_placement.relaxed import relaxed
        g, texts, kinds = Random(4), [], Counter()
        head = library("Relaxed")
        for i in range(20):
            while True:
                if i % 3:
                    s, steps = small(g)
                else:
                    s, steps = site(g, hosts=5, each=3) | dict(max_moves=g.choice([2, 6])), 1
                tape = Tape(s) if steps else None
                _, prices = relaxed(tape.m if tape else Model(s), float("inf"), tape)
                if i % 3 != 1 or any(prices.extra.values()):
                    break
            text = prices.source()
            kinds.update(guests=bool(prices.cut), keep=any(prices.extra.values()))
            self.assertTrue(text.startswith(head))
            texts.append(text[len(head):].replace("Site", f"Site{i}"))

        def lean(text):
            with tempfile.TemporaryDirectory() as d:
                path = Path(d)/"x.lean"
                path.write_text(text)
                return subprocess.run([LEAN, "-DwarningAsError=true", str(path)], capture_output=True, text=True)
        r = lean(head+"".join(texts))
        self.assertEqual(r.returncode, 0, r.stdout[:800])
        self.assertNotIn("sorry", r.stdout)
        self.assertGreater(min(kinds["guests"], kinds["keep"]), 3, kinds)
        first = texts[0]
        value = re.search(r"Plan problem a\) : (\d+) ≤", first)[1]
        most = re.search(r"  most := (\d+)", first)[1]
        roomy = next(t for t in texts if re.search(r"⟨\d+, \d+, \d+, get [^⟩]*, [1-9]\d*⟩", t) and not re.search(r"≤ 0", t))
        low = re.search(r"Plan problem a\) : (-?\d+) ≤", roomy)[1]
        for bad in roomy.replace(low, str(int(low)+1)), re.sub(r"(⟨\d+), \d+(, \d+, get)", r"\1, 0\2", roomy, count=1), first.replace(value, str(int(value)+1)), first.replace(f"most := {most}", f"most := {int(most)+1}"), re.sub(r"scale := \d+", "scale := 1", first):
            self.assertNotEqual(bad, first)
            r = lean(head+bad)
            self.assertTrue(r.returncode and "decide" in r.stdout, r.stdout[:400])

    def test_command(self):
        s = site(Random(5), hosts=4, each=3) | dict(max_moves=4)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"s.json"
            path.write_text(json.dumps(s))
            r = subprocess.run([sys.executable, "-m", "isc_placement", str(path), "--bound", "--lean", str(Path(d)/"x.lean")], capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            out = json.loads(r.stdout)
            self.assertLessEqual(Fraction(out["proved"]), Fraction(out["at_least"]))
            self.assertLessEqual(Fraction(out["without_move_cost"]), Fraction(out["at_least"]))
            self.assertIn("theorem no_better", (Path(d)/"x.lean").read_text())
        with patch("isc_placement.relaxed.monotonic", return_value=float("inf")):
            from isc_placement.relaxed import relaxed
            t = Tape(s)
            self.assertIsNone(relaxed(t.m, 0, t))


if __name__ == "__main__":
    unittest.main()
