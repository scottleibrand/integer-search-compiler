"""Loads that vary over time, against a restatement of the rules and against the solver with all steps."""
from collections import Counter
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
from random import Random
import shutil
import subprocess
import sys
import tempfile
import unittest

from isc_placement import Model, check
from isc_placement.proof import replay
from isc_placement.series import at_steps, broken, check_series, nightly_series, other, overcounted, replays, timed, whole
from test_moves import go
from test_refute import lean

HAS_SOLVER = importlib.util.find_spec("ortools")


def on(h, cpu, **more):
    return dict(service=h, current=h, demand=dict(cpu=cpu)) | more


# The scanner peaks while a is quiet. At a's busiest time it frees 1, so in, which needs 2, takes a to 81.
SCAN = dict(hosts=dict(a=dict(cpu="80.5"), b=dict(cpu=70)), host_load=dict(a=dict(cpu=[62, 80, 71])), vms=dict(
    scan=on("a", [9, 1, 2]), new=dict(service="n", eligible=["a"], demand=dict(cpu=2))))
PLAN = dict(assign=dict(scan="b", new="a"), retired=[], steps=[go("scan", "b"), go("new", "a")])


def fleet(rng):
    n, names = rng.randint(2, 5), "abc"
    vms = {}
    for i in range(rng.randint(2, 4)):
        vms[f"v{i}"] = dict(service=rng.choice("st"), current=rng.choice(names), move_cost=rng.randint(0, 2),
                            demand=dict(cpu=[rng.choice([0, 1, 2, "2.5", 5]) for _ in range(n)], ram=rng.randint(0, 3)))
    if rng.random() < .5:
        vms["new"] = dict(service="n", demand=dict(cpu=rng.randint(1, 3), ram=1))
    s = dict(hosts={h: dict(cpu=rng.randint(5, 11), ram=rng.randint(3, 8)) for h in names}, vms=vms,
             objective=dict(peak_resources=rng.choice([["cpu"], ["cpu", "ram"]]), peak_over=rng.choice(["all_hosts", "changed_hosts"])))
    if rng.random() < .6:
        s["host_load"] = {h: dict(cpu=[rng.randint(0, 8) for _ in range(n)]) for h in names if rng.random() < .7}
        if not s["host_load"]:
            del s["host_load"]
    if rng.random() < .4:
        s["end_limits"] = {h: dict(cpu=rng.randint(4, 9)) for h in names if rng.random() < .6}
    if rng.random() < .3:
        s["departure_credit"] = dict(cpu="0.5")
    if rng.random() < .2:
        s["offline"] = ["c"]
    return s


def allowed(s, plan):
    """The rules for loads restated: at every time step, on every arrival and at the end."""
    n = len(next(vm["demand"]["cpu"] for vm in s["vms"].values() if type(vm["demand"]["cpu"]) is list))
    free = Fraction(s.get("departure_credit", {}).get("cpu", 1))
    up = [h for h in s["hosts"] if h not in s.get("offline", [])]
    use = {v: [Fraction(vm["demand"]["cpu"][t] if type(vm["demand"]["cpu"]) is list else vm["demand"]["cpu"])
               for t in range(n)] for v, vm in s["vms"].items()}
    for t in range(n):
        at = {v: vm.get("current") for v, vm in s["vms"].items()}
        cpu = {h: max(sum(use[v][t] for v in at if at[v] == h),
                      s.get("host_load", {}).get(h, dict(cpu=[0]*n))["cpu"][t]) for h in up}
        ram = {h: sum(s["vms"][v]["demand"]["ram"] for v in at if at[v] == h) for h in up}
        for step in plan["steps"]:
            v, h = step["vm"], step["to"]
            if h not in up:
                return False
            cpu[h] += use[v][t]
            ram[h] += s["vms"][v]["demand"]["ram"]
            if use[v][t] and cpu[h] > s["hosts"][h]["cpu"] or s["vms"][v]["demand"]["ram"] and ram[h] > s["hosts"][h]["ram"]:
                return False
            if at[v] in up:
                cpu[at[v]] -= use[v][t]*free
                ram[at[v]] -= s["vms"][v]["demand"]["ram"]
            at[v] = h
        if any(h not in up for h in at.values()) or any(
                cpu[h] > min(s["hosts"][h]["cpu"], s.get("end_limits", {}).get(h, {}).get("cpu", 99)) or
                ram[h] > s["hosts"][h]["ram"] for h in up):
            return False
    return True


class Series(unittest.TestCase):
    def refuse(self, why, f, *args):
        with self.assertRaisesRegex(ValueError, why):
            f(*args)

    def test_relief(self):
        """Peaks alone accept a move that the series refuses."""
        flat = dict(hosts=SCAN["hosts"], vms=dict(scan=on("a", 9), rest=on("a", 71, eligible=["a"]), new=SCAN["vms"]["new"]))
        check(flat, PLAN | dict(assign=PLAN["assign"] | dict(rest="a")))
        self.refuse("time step 1: .*cpu@1 capacity", check_series, SCAN, PLAN)
        self.assertEqual(list(broken(SCAN, PLAN)), [1])
        r = check_series(SCAN | dict(hosts=dict(a=dict(cpu=81), b=dict(cpu=70))), PLAN)
        self.assertEqual(r["peaks"]["a"]["cpu"], dict(
            start=dict(load=80, time_step=1), during=dict(load=81, time_step=1), end=dict(load=81, time_step=1)))
        self.assertEqual(r["peaks"]["b"]["cpu"]["end"], dict(load=9, time_step=0))

    def test_input(self):
        self.assertEqual(timed(dict(vms=dict(x=on("a", 3)))), {})
        vms = SCAN["vms"]
        self.refuse("needs a time series", at_steps, SCAN | dict(vms=vms | dict(x=on("a", 3))))
        self.refuse("same number", at_steps, SCAN | dict(vms=vms | dict(x=on("a", [3, 4]))))
        self.refuse("retire", at_steps, SCAN | dict(retire=1))
        self.refuse("known host", at_steps, SCAN | dict(host_load=dict(z=dict(cpu=[1, 2, 3]))))
        self.refuse("needs time series", timed, dict(vms=dict(x=on("a", 3)), host_load=dict(a=dict(cpu=3))))
        low = SCAN | dict(host_load=dict(a=dict(cpu=[62, "0.5", 71])))
        self.assertEqual(overcounted(low), dict(a=dict(cpu="0.5")))
        self.assertEqual(at_steps(low, [1])["vms"][other("a")]["demand"], {"cpu@1": 0})
        self.assertEqual(at_steps(SCAN, [0])["vms"][other("a")]["demand"], {"cpu@0": 53})

    def test_random_plans(self):
        rng, seen = Random(61), Counter()
        for _ in range(4000):
            s = fleet(rng)
            steps = [go(v, h) for v, vm in rng.sample(sorted(s["vms"].items()), len(s["vms"]))
                     if (h := rng.choice("abc")) != vm.get("current") and (rng.random() < .5 or not vm.get("current"))]
            assign = {v: vm.get("current") for v, vm in s["vms"].items()} | {x["vm"]: x["to"] for x in steps}
            plan = dict(assign=assign, retired=[], steps=steps)
            try:
                r = check_series(s, plan)
            except ValueError:
                r = None
            self.assertEqual(r is not None, allowed(s, plan), (s, plan))
            seen[r is not None] += 1
            if r:
                full = check(at_steps(s), whole(s, plan))
                self.assertEqual(r["peak"], full["peak"])
        self.assertTrue(min(seen.values()) > 200, seen)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_search(self):
        """The same score as a search that sees every time step at once."""
        from isc_placement.series import propose_series
        from isc_placement.solve import propose
        rng, seen = Random(62), Counter()
        for _ in range(250):
            s = fleet(rng)
            r, full = propose_series(s, 20, executable=True), propose(at_steps(s), 20, executable=True)
            self.assertEqual(r["status"] == "feasible", full["status"] == "feasible", (s, r, full))
            seen[r["status"]] += 1
            if r["status"] == "feasible":
                self.assertTrue(allowed(s, r["plan"]))
                self.assertEqual([r["receipt"][k] for k in ("cost", "peak")] if "cost" in r["receipt"] else r["receipt"]["peak"],
                                 [full["receipt"][k] for k in ("cost", "peak")] if "cost" in r["receipt"] else full["receipt"]["peak"], s)
                self.assertEqual(r["proven_optimal"], full["proven_optimal"], s)
                seen["fewer steps"] += len(r["time_steps_used"]) < r["time_steps"]
        self.assertTrue(seen["feasible"] > 50 and seen["fewer steps"] > 30, seen)

    def test_nights(self):
        s = SCAN | dict(hosts=dict(a=dict(cpu=81), b=dict(cpu=70)))
        r = nightly_series(s, PLAN, dict(minutes=16, window=16))
        self.assertEqual((r["status"], len(r["nights"])), ("feasible", 1))      # Placing a new VM takes no time.

    def test_bad_values_are_named(self):
        """A refused value comes with its host or VM, resource and time step, wherever the snapshot is read first."""
        from isc_placement.curve import propose_curve
        from isc_placement.tape import Tape
        goal = dict(objective=dict(balance=dict(cpu={}), min_gain=0))
        s = SCAN | goal | dict(host_load=dict(a=dict(cpu=[62, 80, -61])), vms=dict(scan=on("a", [9, 1.5, 2])))
        reads = [Tape, at_steps, lambda s: check_series(s, dict(assign=dict(scan="a"), retired=[]))]
        if HAS_SOLVER:
            reads.append(lambda s: propose_curve(s, 1, 1))
        for read in reads:
            with self.assertRaises(ValueError) as e:
                read(s)
            self.assertIn("host_load: a: cpu: time step 2 of 3: -61", str(e.exception))
        with self.assertRaises(ValueError) as e:
            Tape(s)
        self.assertIn("bad values: 2.", str(e.exception))
        self.assertIn("vms: scan: cpu: time step 1 of 3: 1.5", str(e.exception))
        with self.assertRaisesRegex(ValueError, "and 5 more"):
            Tape(s | dict(host_load={}, vms=dict(scan=on("a", ["-0.1"]*15))))
        with self.assertRaisesRegex(ValueError, "objective: min_gain: -1 is not allowed"):       # The series are fine.
            Tape(SCAN | dict(objective=dict(balance=dict(cpu={}), min_gain=-1)))
        plain = dict(hosts=dict(a=dict(cpu=5)), vms=dict(v=on("a", 1)))
        for change, why in ((dict(hosts=dict(a=dict(cpu=-5))), "hosts: a: cpu: -5"), (dict(vms=dict(v=on("a", "x"))), "vms: v: demand: cpu: 'x'"),
                            (dict(vms=dict(v=on("b", 1))), "vms: v: invalid current host"), (dict(hosts=dict(a=dict(cpu=5), b={})), "hosts: b: expected"),
                            (dict(end_limits=dict(a=dict(cpu=None))), "end_limits: a: cpu: None")):
            with self.assertRaisesRegex(ValueError, why):
                Model(plain | change)


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Kernel(unittest.TestCase):
    def test_replay(self):
        s = SCAN | dict(hosts=dict(a=dict(cpu=81), b=dict(cpu=70)))
        sources = list(replays(s, PLAN, size=2))
        self.assertEqual(len(sources), 2)
        for source in sources:
            self.assertEqual(lean(source).returncode, 0)
        self.assertEqual(sources[0].count("⟨81,1⟩"), 2)     # The same plan with less room, at the busy time.
        self.assertNotEqual(lean(sources[0].replace("⟨81,1⟩", "⟨80,1⟩")).returncode, 0)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_cli(self):
        with tempfile.TemporaryDirectory() as d:
            path, out = Path(d)/"s.json", Path(d)/"p.lean"
            path.write_text(json.dumps(SCAN | dict(vms=SCAN["vms"] | dict(scan=on("a", [9, 1, 2], eligible=["b"])))))
            run = subprocess.run([sys.executable, "-m", "isc_placement", str(path), "--executable", "--lean", str(out)],
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            r = json.loads(run.stdout)
            self.assertEqual((r["status"], r["lean_files"]), ("infeasible", [str(out)]))
            self.assertEqual(lean(out.read_text()).returncode, 0)


if __name__ == "__main__":
    unittest.main()
