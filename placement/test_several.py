"""How many VMs fit and how many hosts to add, against every arrangement and every order."""
import importlib.util
import itertools
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from random import Random

from isc_placement import check, order
from isc_placement.series import at_steps, check_series
from test_fit import site
from test_refute import lean

HAS_SOLVER = importlib.util.find_spec("ortools")


def fewest(s, timed, still=False):
    """The lowest move cost of any arrangement of all VMs that has an order, by trying each. With still, VMs with a host stay there."""
    full = at_steps(s) if timed else s
    bare, best = {k: x for k, x in full.items() if k != "host_failure"}, None
    for to in itertools.product(*([x["current"]] if still and "current" in x else x.get("eligible", list(s["hosts"])) for x in s["vms"].values())):
        plan = dict(assign=dict(zip(s["vms"], to)), retired=[])
        try:
            r = check(full, plan)
        except ValueError:
            continue
        n = r.get("cost", r["moves"])
        if (best is None or n < best) and order(bare, plan) is not None:
            best = n
    return best


def small(g, timed, vms):
    s, vm = site(g, timed)
    s["vms"] = dict(list(s["vms"].items())[:vms])
    for k in ("apart", "forbidden_assignments"):
        s.pop(k, None)
    judge = check_series if timed else check
    try:
        judge(s, dict(assign={v: x["current"] for v, x in s["vms"].items()}, retired=[]))
    except ValueError:
        return None
    return s, vm


@unittest.skipUnless(HAS_SOLVER, "requires solve extra")
class Several(unittest.TestCase):
    def test_how_many(self):
        from isc_placement.several import copies, how_many
        g, seen = Random(1), Counter()
        for i in range(160):
            timed = i % 4 == 0
            made = small(g, timed, 3)
            if not made or made[1]["service"] in made[0].get("host_failure", {}).get("takeover", {}):
                continue
            s, vm = made
            big = g.random() < .5
            vm["demand"] = {k: (x+1)//2 if big else x+3 for k, x in vm["demand"].items()}
            want = [fewest(copies(s, vm, n), timed) for n in range(1, 4)]
            r = how_many(s, vm, 3, 20)
            most = next((n for n, x in enumerate(want) if x is None), 3)
            now = next((n for n in range(3) if fewest(copies(s, vm, n+1), timed, True) is None), 3)
            self.assertEqual((r["now"], r["now_proven"], r["most"], r["at_most"], r["proven"]), (now, True, most, most, True), (s, vm, want, r))
            self.assertEqual({x["count"]: x["cost"] for x in r["rows"]}, {n: want[n-1] for n in range(max(now, 1), most+1)})
            for x in r["rows"]:
                (check_series if timed else check)(copies(s, vm, x["count"]), x["plan"])
            self.assertTrue(most == 3 or r["reason"])
            seen[r["verdict"]] += 1
        self.assertGreater(min(seen[k] for k in ("fits_now", "fits_after_moves", "some_fit", "full")), 4, seen)

    def test_new_hosts(self):
        from isc_placement.several import grown, new_hosts
        g, seen = Random(2), Counter()
        for i in range(70):
            timed = i % 4 == 0
            made = small(g, timed, 3)
            if not made or len(made[0]["hosts"]) > 3 or "soft_limits" in made[0]:
                continue
            s, vm = made
            host = dict(capacity=dict(cpu=g.randint(6, 12), ram=g.randint(6, 12)), domains={k: "z" for k in s.get("domains", {})},
                        end_limits={}, arrival_limits={})
            requests = dict(x=vm | dict(count=2), y=dict(service="own", demand=dict(cpu=2, ram=g.randint(1, 6))) | (dict(eligible=["new"]) if g.random() < .3 else {}))
            want = [fewest(grown(s, requests, host, n), timed) for n in range(3)]
            n = next((n for n, x in enumerate(want) if x is not None), None)
            r = new_hosts(s, requests, host, 2, 20)
            if n is None:
                self.assertEqual((r["status"], r["at_least"]), ("infeasible", 3), (s, r))
            else:
                self.assertEqual((r["hosts"], r["at_least"], r["proven"], r["cost"]), (n, n, True, want[n]), (s, requests, host, r))
                (check_series if timed else check)(grown(s, requests, host, n), r["plan"])
            seen[n] += 1
        self.assertGreater(min(seen[k] for k in (0, 1, 2)), 2, seen)

    def test_invalid(self):
        from isc_placement.several import how_many, new_hosts
        s = dict(hosts=dict(a=dict(ram=9)), vms=dict(x=dict(service="x", demand=dict(ram=1), current="a")))
        vm = dict(service="y", demand=dict(ram=4))
        for run in (lambda: how_many(s, vm, 0), lambda: how_many(s, vm | dict(current="a"), 2), lambda: how_many(s | dict(retire=0, host_failure=dict(takeover=dict(y=["ram"]))), vm, 2),
                    lambda: new_hosts(s, {}, dict(capacity=dict(ram=9))), lambda: new_hosts(s, dict(x=vm), dict(capacity=dict(ram=9))),
                    lambda: new_hosts(s, dict(y=vm), dict(ram=9)), lambda: new_hosts(s | dict(end_limits=dict(a=dict(ram=8))), dict(y=vm), dict(capacity=dict(ram=9))),
                    lambda: new_hosts(s, dict(y=vm | dict(count=0)), dict(capacity=dict(ram=9)))):
            with self.assertRaises(ValueError):
                run()
        r = how_many(s, vm, 3, 0)
        self.assertEqual((r["verdict"], r["now_proven"], r["at_most"]), ("undecided", False, 2))
        self.assertEqual(new_hosts(s, dict(y=vm | dict(count=5)), dict(capacity=dict(ram=9)), seconds=0)["status"], "unknown")

    def test_command_and_lean(self):
        s = dict(hosts=dict(a=dict(ram=10), b=dict(ram=10)), vms={
            v: dict(service=v, demand=dict(ram=n), current=h) for v, n, h in (("x", 3, "a"), ("y", 3, "a"), ("z", 3, "b"))})
        for timed in (False, True):
            if timed:
                s = s | dict(vms={v: x | dict(demand=dict(ram=[1, x["demand"]["ram"]])) for v, x in s["vms"].items()})
            with tempfile.TemporaryDirectory() as d:
                d = Path(d)
                (d/"s.json").write_text(json.dumps(s))
                (d/"fit.json").write_text(json.dumps(dict(many=dict(service="n", demand=dict(ram=4), count=5), one=dict(service="n", demand=dict(ram=4)))))
                (d/"new.json").write_text(json.dumps(dict(host=dict(capacity=dict(ram=10)), requests=dict(n=dict(service="n", demand=dict(ram=6), count=3)))))
                run = lambda *a: json.loads(subprocess.run([sys.executable, "-m", "isc_placement", str(d/"s.json"), "--seconds", "10", *a],
                                                           capture_output=True, text=True, check=True).stdout)
                r = run("--fit", str(d/"fit.json"), "--lean", str(d/"Fit.lean"))["requests"]
                self.assertEqual((r["many"]["verdict"], r["many"]["now"], r["many"]["most"], r["one"]["verdict"]), ("some_fit", 2, 2, "fits_now"))
                h = run("--new-hosts", str(d/"new.json"), "--lean", str(d/"New.lean"))
                self.assertEqual((h["hosts"], h["proven"], h["moves"]), (1, True, 1))      # Two without the move.
                files = r["many"]["lean_files"]+h["lean_files"]
                self.assertEqual(len(files), 4)
                if shutil.which("lean"):
                    with ThreadPoolExecutor(2) as pool:
                        self.assertEqual([r.returncode for r in pool.map(lambda f: lean(Path(f).read_text()), files)], [0]*4)


if __name__ == "__main__":
    unittest.main()
