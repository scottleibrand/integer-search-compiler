"""Whether one more VM fits, against every arrangement and every order."""
import importlib.util
import itertools
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from random import Random

from isc_placement import check, order
from isc_placement.series import at_steps, check_series
from test_balance import fleet
from test_refute import lean

HAS_SOLVER = importlib.util.find_spec("ortools")


def site(g, timed=False):
    s = fleet(g)
    for k in ("retire", "objective", "host_failure" if timed else "retire"):
        s.pop(k, None)
    for x in s["vms"].values():
        x.pop("optional", None)
        x.setdefault("current", g.choice([*s["hosts"]]))
        if timed:
            x["demand"]["cpu"] = [g.randint(0, 5) for _ in range(3)]
    vm = dict(service=g.choice("pq"), demand=dict(cpu=g.randint(3, 9), ram=g.randint(3, 9)))
    return s, vm


def as_it_is(s, h):
    try:
        check(s, dict(assign={v: x.get("current", h) for v, x in s["vms"].items()}, retired=[]))
        return True
    except ValueError:
        return False


@unittest.skipUnless(HAS_SOLVER, "requires solve extra")
class Fit(unittest.TestCase):
    def test_every_arrangement(self):
        from isc_placement.fit import asked, fit
        g, seen = Random(5), Counter()
        for i in range(500):
            timed = i % 4 == 0
            s, vm = site(g, timed)
            judge = check_series if timed else check
            try:
                judge(s, dict(assign={v: x["current"] for v, x in s["vms"].items()}, retired=[]))
            except ValueError:
                with self.assertRaisesRegex(ValueError, "breaks a rule already"):
                    fit(s, vm, 5)
                continue
            part, name = asked(s, vm)
            full, fits, ordered = at_steps(part) if timed else part, None, None
            bare = {k: x for k, x in full.items() if k != "host_failure"}
            for to in itertools.product(*(x.get("eligible", list(s["hosts"])) for x in part["vms"].values())):
                plan = dict(assign=dict(zip(part["vms"], to)), retired=[])
                try:
                    r = check(full, plan)
                    n = r.get("cost", r["moves"])
                except ValueError:
                    continue
                fits = n if fits is None else min(n, fits)
                if (ordered is None or n < ordered) and order(bare, plan) is not None:
                    ordered = n
            r = fit(s, vm, 10)
            want = "full" if fits is None else "no_order" if ordered is None else "fits_now" if any(
                as_it_is(full, h) for h in s["hosts"]) else "fits_after_moves"
            self.assertEqual(r["verdict"], want, (s, vm, r))
            seen[want] += 1
            if ordered is not None:
                self.assertEqual((r["cost"], r["lowest_cost"]), (ordered, True), (s, vm, r))
                self.assertEqual(judge(part, r["plan"])["moves"], r["moves"])
            else:
                self.assertTrue(r["reason"])
        self.assertGreater(min(seen[k] for k in ("full", "fits_now", "fits_after_moves")), 20, seen)

    def test_no_order(self):
        """x and y have to trade places to make room for the request, and neither host can take a third VM meanwhile."""
        from isc_placement.fit import fit
        row = lambda cpu, ram, h: dict(service=f"{cpu}-{ram}", demand=dict(cpu=cpu, ram=ram), current=h)
        s = dict(hosts=dict(a=dict(cpu=10, ram=10), b=dict(cpu=10, ram=10)), vms=dict(x=row(7, 3, "a"), y=row(4, 6, "b")))
        s["hosts"] = dict(a=dict(cpu=8, ram=9), b=dict(cpu=8, ram=6))
        r = fit(s, dict(service="n", demand=dict(cpu=4, ram=3)), 5)
        self.assertEqual((r["verdict"], sorted(x["vm"] for x in r["fits_without_order"]["blocked"])), ("no_order", ["x", "y"]), r)

    def test_invalid(self):
        from isc_placement.fit import fit, fit_many
        s = dict(hosts=dict(a=dict(ram=9)), vms=dict(x=dict(service="x", demand=dict(ram=1), current="a")))
        for bad in (dict(service="y", demand=dict(ram=1), optional=True), dict(service="y", demand=dict(ram=1), current="a"), [], dict(service="y")):
            with self.assertRaises(ValueError):
                fit(s, bad, 1)
        with self.assertRaisesRegex(ValueError, "current host"):
            fit(s | dict(vms=dict(x=dict(service="x", demand=dict(ram=1)))), dict(service="y", demand=dict(ram=1)), 1)
        with self.assertRaises(ValueError):
            fit_many(s, {})

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_command_and_lean(self):
        s = dict(hosts=dict(a=dict(ram=10), b=dict(ram=10)), vms={
            v: dict(service=v, demand=dict(ram=n), current=h) for v, n, h in (("x", 3, "a"), ("y", 3, "a"), ("z", 3, "b"))})
        requests = {k: dict(service="n", demand=dict(ram=n)) for k, n in (("small", 4), ("medium", 7), ("large", 11), ("wide", 8))}
        for timed in (False, True):
            if timed:
                s = s | dict(vms={v: x | dict(demand=dict(ram=[1, x["demand"]["ram"]])) for v, x in s["vms"].items()})
            with tempfile.TemporaryDirectory() as d:
                (Path(d)/"s.json").write_text(json.dumps(s))
                (Path(d)/"r.json").write_text(json.dumps(requests))
                out = subprocess.run([sys.executable, "-m", "isc_placement", f"{d}/s.json", "--fit", f"{d}/r.json", "--lean", f"{d}/p.lean"],
                                     capture_output=True, text=True)
                self.assertEqual(out.returncode, 0, out.stderr)
                r = json.loads(out.stdout)["requests"]
                self.assertEqual({k: x["verdict"] for k, x in r.items()},
                                 dict(small="fits_now", medium="fits_now", large="full", wide="fits_after_moves"))
                self.assertEqual(r["wide"]["moves"], 1)
                for x in r.values():
                    self.assertTrue(x["lean_files"], x)
                    for path in x["lean_files"]:
                        done = lean(Path(path).read_text())
                        self.assertEqual(done.returncode, 0, done.stdout)


if __name__ == "__main__":
    unittest.main()
