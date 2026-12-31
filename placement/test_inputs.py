"""Warnings about input that looks wrong: each kind of mistake is planted in a clean site and has to give its own warning and no other."""
from copy import deepcopy
import importlib.util
import json
from math import sin
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile
import unittest

from isc_placement.inputs import NOTES, inspect

HAS_SOLVER = importlib.util.find_spec("ortools") and importlib.util.find_spec("numpy")
DAYS, T = 5, 5*96


def site(seed, hosts=5, vms=6):
    """A clean site: measured load of hosts is that of their VMs and a little more."""
    g, s = Random(seed), dict(hosts={}, vms={}, host_load={}, end_limits={}, end_percentiles={}, targets=["h0"],
                              existing_violations="no_worse", existing_end_violations="no_worse")
    for h in range(hosts):
        total = [0]*T
        for k in range(vms):
            size, late = g.randint(300, 900), g.random()*6
            xs = [int(size*(1+.4*sin(t/96*6.28+late))+g.gauss(0, size/20)) for t in range(T)]
            total = [x+y for x, y in zip(total, xs)]
            s["vms"][f"v{h}_{k}"] = dict(service=f"v{h}_{k}", current=f"h{h}", demand=dict(cpu=xs, ram=g.choice([4, 8, 16])))
        s["hosts"][f"h{h}"] = dict(cpu=8000, ram=128)
        s["host_load"][f"h{h}"] = dict(cpu=[x+g.randint(150, 250) for x in total])
        s["end_limits"][f"h{h}"] = dict(cpu=7000)
        s["end_percentiles"][f"h{h}"] = dict(cpu=[dict(limit=6500, percentile=95, interpolate=True, steps=list(range(d*96+36, d*96+72))) for d in range(DAYS)])
    return s


def kinds(s):
    r = inspect(s)
    assert r["valid"], r
    return {(x["kind"], x["resource"]): x for x in r["warnings"]}


@unittest.skipUnless(HAS_SOLVER, "requires solve extra")
class Inputs(unittest.TestCase):
    def only(self, s, kind, resource="cpu", also=(), **place):
        found = kinds(s)
        self.assertEqual(set(found)-set(also), {(kind, resource)}, found)
        row = found[kind, resource]
        self.assertEqual(place, {k: row["places"][0].get(k) for k in place}, row)
        self.assertEqual(row["note"], NOTES[kind])
        self.seen.add(kind)

    def test_each_mistake(self):
        self.seen = set()
        clean = site(1)
        self.assertEqual(kinds(clean), {})

        def plant(change):
            s = deepcopy(clean)
            change(s)
            return s
        for table in "end_limits", "arrival_limits":
            self.only(plant(lambda s: s.setdefault(table, {}).update(h2=dict(cpu=0))), "zero_limit", host="h2", limit=table)
        self.only(plant(lambda s: s["end_percentiles"]["h2"]["cpu"][3].update(limit=0)), "zero_limit", host="h2", limit="end_percentiles (3)")
        self.only(plant(lambda s: (s["hosts"]["h2"].update(cpu=0), s["end_limits"].pop("h2"), s["end_percentiles"].pop("h2"))), "zero_limit", host="h2", limit="capacity")
        self.only(plant(lambda s: s["hosts"]["h1"].update(ram=128*1024)), "capacity_differs", "ram", host="h1", usual=128)
        self.only(plant(lambda s: s["vms"]["v1_1"]["demand"].update(ram=8192)), "never_fits", "ram", [("far_over_capacity", "ram")], vm="v1_1", demand=8192)
        self.only(plant(lambda s: (s["hosts"]["h3"].update(cpu=1500), s["end_limits"].pop("h3"), s["end_percentiles"].pop("h3"))), "far_over_capacity", host="h3", capacity=1500)
        self.only(plant(lambda s: s["end_limits"]["h3"].update(cpu=90000)), "limit_above_capacity", host="h3", limit="end_limits", value=90000)

        def gap(s, where, name, value, a=100, b=110):
            row = s[where][name]
            xs = (row["demand"] if where == "vms" else row)["cpu"]
            xs[a:b] = [value]*(b-a)
        self.only(plant(lambda s: gap(s, "host_load", "h4", 0)), "zero_samples", host="h4", steps=10, first=100, last=109)
        self.only(plant(lambda s: gap(s, "vms", "v2_2", 0, 7, 8)), "zero_samples", vm="v2_2", steps=1, first=7, last=7)
        self.only(plant(lambda s: gap(s, "vms", "v2_2", 512)), "stuck", vm="v2_2", steps=10, first=100, last=109, value=512)
        self.only(plant(lambda s: gap(s, "vms", "v2_2", 0, 0, T)), "no_load", vm="v2_2")
        self.only(plant(lambda s: gap(s, "vms", "v2_2", 300, 0, T)), "flat", vm="v2_2", value=300)
        self.only(plant(lambda s: gap(s, "host_load", "h4", 60000, 50, 51)), "spike", also=[("far_over_capacity", "cpu")], host="h4", time_step=50, value=60000)
        self.only(plant(lambda s: s["vms"]["v0_1"]["demand"].update(cpu=list(s["vms"]["v3_1"]["demand"]["cpu"]))), "same_series", also=[("overcounted", "cpu")], vms=["v0_1", "v3_1"])
        self.only(plant(lambda s: s["host_load"]["h1"].update(cpu=[x-900 for x in s["host_load"]["h1"]["cpu"]])), "overcounted", host="h1", share_of_time=1)
        self.only(plant(lambda s: [s["vms"].pop(f"v1_{k}") for k in range(4)]), "unexplained", host="h1")
        self.only(plant(lambda s: s["host_load"].pop("h1")), "no_host_load", host="h1")
        self.only(plant(lambda s: s["end_percentiles"]["h1"]["cpu"][2].update(steps=list(range(230, 240)))), "few_steps", host="h1", steps=10, usual=36)
        self.assertEqual(self.seen, set(NOTES))

    def test_what_is_fine(self):
        """Loads that are 0 at times, that keep to a few values, or that have peaks, are not mistakes."""
        for seed in range(5):
            s, g = site(seed+2), Random(seed)
            s["host_load"] = {}
            own = s["vms"]
            own["v0_0"]["demand"]["cpu"] = [g.randint(400, 900) if t % 96 > 70 else 0 for t in range(T)]     # A nightly job.
            own["v0_1"]["demand"]["cpu"] = [g.choice([0, 0, 0, 1, 2]) for _ in range(T)]                      # Next to nothing.
            own["v1_1"]["demand"]["cpu"] = [g.choice([500, 510, 520]) for _ in range(T)]                      # Coarse readings.
            own["v2_1"]["demand"]["cpu"] = [x*(4 if g.random() < .02 else 1) for x in own["v2_1"]["demand"]["cpu"]]
            for x in own.values():
                x["demand"]["ram"] = [x["demand"]["ram"]]*T         # Memory is often constant.
            own["new"] = dict(service="new", demand=dict(cpu=300, ram=4))
            self.assertEqual(kinds(s), {})

    def test_results_and_command(self):
        """Searches carry the warnings, and nothing if there are none. The command tells an invalid snapshot from an odd one."""
        from isc_placement.curve import propose_curve
        from isc_placement.series import propose_series
        clean = site(1)
        odd, bad = deepcopy(clean), deepcopy(clean)
        odd["end_limits"]["h2"]["cpu"] = 0
        bad["host_load"]["h2"]["cpu"][17] = -1
        self.assertNotIn("input_warnings", propose_series(clean, 2))
        self.assertEqual([x["kind"] for x in propose_series(odd, 2)["input_warnings"]], ["zero_limit"])
        even = {k: x for k, x in odd.items() if k not in ("targets", "end_percentiles")} | dict(objective=dict(balance=dict(cpu={}), min_gain="0.01"))
        self.assertEqual([x["kind"] for x in propose_curve(even, 3, 1)["input_warnings"]], ["zero_limit"])
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"s.json"
            for s, code, want in (clean, 0, []), (odd, 0, ["zero_limit"]), (bad, 1, []), ({}, 1, []), ([], 1, []):
                path.write_text(json.dumps(s))
                r = subprocess.run([sys.executable, "-m", "isc_placement", str(path), "--check-input"], capture_output=True, text=True)
                self.assertEqual(r.returncode, code, r.stderr)
                out = json.loads(r.stdout)
                self.assertEqual((out["valid"], [x["kind"] for x in out["warnings"]]), (not code, want))
                if s is bad:
                    self.assertIn("host_load: h2: cpu: time step 17", out["error"])

    def test_without_series(self):
        s = dict(hosts={h: dict(cpu=10, ram=20) for h in "abcd"}, vms=dict(x=dict(service="x", current="a", demand=dict(cpu=2, ram=3))), end_limits=dict(a=dict(cpu=5)))
        self.assertEqual(kinds(s), {})
        s["end_limits"]["a"]["cpu"], s["hosts"]["b"]["ram"] = 0, 20000
        self.assertEqual(set(kinds(s)), {("zero_limit", "cpu"), ("capacity_differs", "ram")})


if __name__ == "__main__":
    unittest.main()
