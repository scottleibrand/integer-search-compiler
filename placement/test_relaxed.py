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
    s = dict(hosts={h: dict(cpu=g.choice([20, 30, "40.5"]), ram=g.choice([10, 15, 25])) for h in hs}, vms=vms, existing_violations="no_worse",
             objective=dict(balance=goal, min_gain=g.choice(["0", "0.01", "0.1"])))
    if g.random() < .4:
        s["end_limits"] = {h: dict(cpu=g.choice([12, 18])) for h in hs}
    if g.random() < .7:
        s["max_moves"] = g.randint(0, 3)
    return s, steps


@unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
class Relaxed(unittest.TestCase):
    def test_every_layout(self):
        """No layout of small sites is below the bound, also for prices that make no sense."""
        from isc_placement.relaxed import FINE, relaxed
        g, seen = Random(1), Counter()
        for _ in range(150):
            s, steps = small(g)
            tape = Tape(s) if steps else None
            low, prices = relaxed(tape.m if tape else Model(s), float("inf"), tape)
            self.assertEqual(low, prices.bound())
            for row in prices.share, prices.limit:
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
        g, texts = Random(4), []
        head = library("Relaxed")
        for i in range(14):
            if i % 3:
                s, steps = small(g)
            else:
                s, steps = site(g, hosts=5, each=3) | dict(max_moves=g.choice([2, 6])), 1
            tape = Tape(s) if steps else None
            _, prices = relaxed(tape.m if tape else Model(s), float("inf"), tape)
            text = prices.source()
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
        first = texts[0]
        value = re.search(r"Plan problem a\) : (\d+) ≤", first)[1]
        most = re.search(r"  most := (\d+)", first)[1]
        for bad in first.replace(value, str(int(value)+1)), first.replace(f"most := {most}", f"most := {int(most)+1}"), re.sub(r"scale := \d+", "scale := 1", first):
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
            self.assertIn("theorem no_better", (Path(d)/"x.lean").read_text())
        with patch("isc_placement.relaxed.monotonic", return_value=float("inf")):
            from isc_placement.relaxed import relaxed
            t = Tape(s)
            self.assertIsNone(relaxed(t.m, 0, t))


if __name__ == "__main__":
    unittest.main()
