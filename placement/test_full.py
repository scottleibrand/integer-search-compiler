"""Sites where nearly every host is over its limit: exchanges, the proof that nothing can move, and how much has to go."""
import importlib.util
import itertools
import json
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from fractions import Fraction
from pathlib import Path
from random import Random
from unittest.mock import patch

from isc_placement import Model, State, check
from isc_placement.series import at_steps, check_series, propose_series
from isc_placement.tape import Tape


def site(g, hosts=4, each=4, steps=3, room=(0, 1, 3)):
    """Every host may rise by 1 on the way and has to end no higher than now."""
    names, vms, out, ends = [f"h{i}" for i in range(hosts)], {}, {}, {}
    for h in names:
        for k in range(each):
            vms[f"{h}-{k}"] = dict(service=f"{h}-{k}", demand=dict(cpu=[g.randint(1, 9) for _ in range(steps)], ram=g.choice([4, 8])), current=h)
        rows = [x["demand"] for x in vms.values() if x["current"] == h]
        top = max(map(sum, zip(*(x["cpu"] for x in rows))))
        out[h], ends[h] = dict(cpu=top+1, ram=sum(x["ram"] for x in rows)+4*g.choice(room)), dict(cpu=top)
    return dict(hosts=out, vms=vms, end_limits=ends, objective=dict(balance=dict(cpu=dict(target="0.7")), min_gain="0.001"))


@unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
class Full(unittest.TestCase):
    def test_quick_plans(self):
        """All pass the full check with the value they claim, and the best is at least as good as every exchange of two VMs."""
        from isc_placement.quick import quick
        g, exchanges = Random(1), 0
        for _ in range(60):
            s = site(g)
            t = Tape(s)
            plans = quick(t.m, float("inf"), t)
            for value, plan in plans:
                self.assertAlmostEqual(value, float(Fraction(check_series(s, plan)["balance"]["value"])), places=9)
            best = float("inf")
            at = {v: x["current"] for v, x in s["vms"].items()}
            for v, u in itertools.permutations(at, 2):
                if at[v] != at[u]:
                    try:
                        r = check_series(s, dict(assign=at | {v: at[u], u: at[v]}, retired=[], steps=[dict(vm=v, to=at[u]), dict(vm=u, to=at[v])]))
                    except ValueError:
                        continue
                    best = min(best, float(Fraction(r["balance"]["value"])))
            if best < float(Fraction(check_series(s, dict(assign=at, retired=[]))["balance"]["value"])):
                exchanges += 1
                self.assertLessEqual(min(x for x, _ in plans), best+1e-9)
        self.assertGreater(exchanges, 20)

    def test_nothing_can_move(self):
        """Against every single move at every time step."""
        from isc_placement.curve import propose_curve
        g, seen = Random(2), Counter()
        for i in range(120):
            s = site(g, each=3, room=(0, 0, 1))
            if i % 3 == 0:
                s["arrival_limits"] = {h: dict(ram=row["ram"]-g.choice([0, 2])) for h, row in s["hosts"].items()}
            if i % 4 == 0:
                s["apart"] = [["h0-0", "h1-0"], ["h0-1", "h2-0"]]
            free = {k: x for k, x in s.items() if k != "end_limits"}
            pairs = set()
            for v, x in s["vms"].items():
                for h in s["hosts"]:
                    if h != x["current"] and all(State(Model(at_steps(free, {t}))).problem(v, h) is None for t in range(3)):
                        pairs.add((v, h))
            run = propose_curve(s, .3 if pairs else 20, 2, executable=True) if i % 2 else propose_series(s, .3 if pairs else 20, executable=True)
            self.assertEqual(run["takers"], dict(hosts=len({h for _, h in pairs}), of=4, vms=len({v for v, _ in pairs})))
            seen[bool(pairs)] += 1
            if not pairs:
                self.assertIn("no VM can move", run["reason"])
                self.assertEqual((run["status"], (run["curve"][0]["moves"], run["curve"][0]["proven_optimal"]) if i % 2 else (run["receipt"]["moves"], run["proven_optimal"])), ("feasible", (0, True)))
                if "fits_without_order" in run:
                    seen["layout"] += 1
                    self.assertTrue(run["fits_without_order"]["blocked"] and not run["fits_without_order"]["steps"])
                self.assertLess(run["seconds"] if i % 2 else run["seconds"]["total"], 5)
        self.assertGreater(min(seen[True], seen[False]), 20, seen)
        self.assertGreater(seen["layout"], 5, seen)

    def test_headroom(self):
        from isc_placement.several import headroom
        g, seen = Random(3), Counter()
        for i in range(25):
            s = site(g, hosts=3, each=3, room=(3,))
            limit = g.choice([10, 12, 14])
            r = headroom(s, dict(cpu=limit), dict(capacity=dict(cpu=20, ram=64), limits=dict(cpu=limit)), most=4, seconds=20)
            load = [sum(x["demand"]["cpu"][t] for x in s["vms"].values()) for t in range(3)]
            row = r["resources"]["cpu"]
            self.assertEqual((row["load"], row["must_leave"], load[row["time_step"]]), (str(max(load)), str(max(0, max(load)-3*limit)), max(load)))
            self.assertLessEqual(Fraction(row["must_leave"]), Fraction(row["if_nothing_moves"]))
            seen[r["status"]] += 1
            self.assertGreaterEqual(r["at_least"], r["at_least_by_total"])
            if r["status"] == "feasible":
                seen[r["new_hosts"]] += 1
                end = {}
                for v, h in r["plan"]["assign"].items():
                    end.setdefault(h, []).append(s["vms"][v]["demand"]["cpu"])
                self.assertTrue(all(max(map(sum, zip(*xs))) <= limit for xs in end.values()))
                self.assertLessEqual(len(end.keys()-s["hosts"].keys()), r["new_hosts"])
        self.assertGreater(seen["feasible"], 15, seen)
        self.assertGreater(len(seen), 2, seen)
        by_target = headroom(s)["resources"]["cpu"]
        self.assertEqual(Fraction(by_target["limit"]), Fraction(7, 10)*sum(x["cpu"] for x in s["hosts"].values()))

    def test_hosts_that_cannot_reach_it(self):
        """VMs that may not leave can be over the limit alone. That is reported, and the rest is sized around it. All against the figures themselves."""
        from isc_placement.several import headroom
        g, seen = Random(7), Counter()
        for i in range(25):
            s = site(g, hosts=3, each=3, room=(3,))
            hot = g.choice(sorted(s["hosts"]))
            for v, x in s["vms"].items():
                if x["current"] == hot and g.random() < .7:
                    x["eligible"] = [hot]
            limit = g.choice([8, 10, 12])
            # With idle set, the search finds nothing in time, so only the quick try is left.
            idle = i % 2
            with patch("isc_placement.series.propose_series", **(dict(return_value=dict(status="unknown")) if idle else dict(new=propose_series))):
                r = headroom(s, dict(cpu=limit), dict(capacity=dict(cpu=20, ram=64), limits=dict(cpu=limit)), most=5, seconds=10)
            stays = {h: max(sum(x["demand"]["cpu"][t] for x in s["vms"].values() if x["current"] == h and len(x.get("eligible", s["hosts"])) == 1) for t in range(3)) for h in s["hosts"]}
            want = {h: x-limit for h, x in stays.items() if x > limit}
            self.assertEqual({h: Fraction(x["cpu"]["over"]) for h, x in r.get("cannot_reach", {}).items()}, want)
            seen["held"] += bool(want)
            tops = {h: max(limit, x) for h, x in stays.items()}
            total = max(sum(x["demand"]["cpu"][t] for x in s["vms"].values()) for t in range(3))
            self.assertEqual(Fraction(r["resources"]["cpu"]["must_leave"]), max(0, total-sum(tops.values())))
            seen[idle, r["status"]] += 1
            if r["status"] == "feasible":
                self.assertLessEqual(r["at_least"], r["new_hosts"])
                seen["open"] += not r["proven"]
                for h in {*r["plan"]["assign"].values()}:
                    top = max(sum(s["vms"][v]["demand"]["cpu"][t] for v, x in r["plan"]["assign"].items() if x == h) for t in range(3))
                    self.assertLessEqual(top, tops.get(h, limit))
        self.assertGreater(min(seen["held"], seen[0, "feasible"], seen[1, "feasible"]), 5, seen)

    def test_staying_with_a_bound(self):
        """If nothing better is found in time, staying is the plan, with a bound that no plan beats."""
        g, seen = Random(9), Counter()
        for i in range(10):
            s = site(g, hosts=4, each=4, room=(1, 2, 4))
            with patch("isc_placement.series.quick", return_value=[], create=True), patch("isc_placement.quick.quick", return_value=[]):
                runs = [propose_series(s, x, executable=True) for x in (.15, .5)]
            best = propose_series(s, 4, executable=True)
            for r in runs:
                self.assertIn("plan", r)
                check_series(s, r["plan"])
                row = next(iter(r.get("objectives", ())), None)
                if row and row["at_least"] is not None:
                    seen["bound"] += 1
                    self.assertLessEqual(Fraction(row["at_least"]), Fraction(best["receipt"]["balance"]["value"]))
                    self.assertEqual(row["value"], r["receipt"]["balance"]["value"])
                seen["stay"] += not r["receipt"]["moves"] and not r["proven_optimal"]
        self.assertGreater(seen["bound"], 5, seen)

    def test_no_layout_beats_the_bound(self):
        """Every layout of small sites, with up to so many moves, capacities that differ, other resources and pinned VMs."""
        from isc_placement.balance import least
        g, seen = Random(4), Counter()
        for i in range(120):
            hs, steps = ["a", "b", "c"], g.choice([0, 2])
            amount = lambda: [g.randint(1, 9) for _ in range(steps)] if steps else g.randint(1, 9)
            vms = {f"v{k}": dict(service=f"v{k}", demand=dict(cpu=amount(), ram=g.randint(1, 5)), current=g.choice(hs[:2])) for k in range(5)}
            for x in vms.values():
                if g.random() < .2:
                    x["eligible"] = [x["current"]]
                if g.random() < .2:
                    x["move_cost"] = 3
            goal = dict(cpu=dict(target=g.choice(["0.3", "0.5", "0.7"]), weight=g.choice([1, 2])))
            if g.random() < .5:
                goal["ram"] = {}
            s = dict(hosts={h: dict(cpu=g.choice([20, 30, 40]), ram=g.choice([15, 25])) for h in hs}, vms=vms, existing_violations="no_worse",
                     objective=dict(balance=goal, min_gain=g.choice(["0", "0.01", "0.1"])))
            if g.random() < .7:
                s["max_moves"] = g.randint(0, 3)
            tape = Tape(s) if steps else None
            low, best = least(tape.m if tape else Model(s), tape), None
            for to in itertools.product(*(x.get("eligible", hs) for x in vms.values())):
                try:
                    x = Fraction((check_series if steps else check)(s, dict(assign=dict(zip(vms, to)), retired=[]))["balance"]["value"])
                except ValueError:
                    continue
                best = x if best is None else min(best, x)
            if best is not None:
                self.assertLessEqual(low, best)
                seen["equal" if low == best else "close" if low > best*Fraction(4, 5) else "far"] += 1
        self.assertGreater(seen["equal"], 10, seen)

    def test_command(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d)/"s.json").write_text(json.dumps(site(Random(4), hosts=3, each=2, room=(3,))))
            (Path(d)/"h.json").write_text(json.dumps(dict(limits=dict(cpu=12), host=dict(capacity=dict(cpu=20, ram=64), limits=dict(cpu=12)))))
            r = subprocess.run([sys.executable, "-m", "isc_placement", d+"/s.json", "--headroom", d+"/h.json", "--seconds", "10"], capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("at_least", json.loads(r.stdout))


if __name__ == "__main__":
    unittest.main()
