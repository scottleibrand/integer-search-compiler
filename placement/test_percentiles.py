"""End limits by percentile, targets that are met if possible, and hosts that may stay over an end limit, against a restatement of the rules over every layout."""
from collections import Counter
from fractions import Fraction
import importlib.util
from itertools import product
from math import ceil, floor
from random import Random
from time import monotonic
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

from isc_placement import check
from isc_placement.series import check_series, nightly_series, replays
from test_refute import lean

HAS_SOLVER = importlib.util.find_spec("ortools") and importlib.util.find_spec("numpy")


def case(g, plain=False):
    """A small random snapshot. Loads are whole, limits can have decimals."""
    n, hs = 1 if plain else g.randint(3, 9), "abc"[:g.choice([2, 3, 3])]
    vms = {}
    for i in range(g.randint(2, 5)):
        base = g.randint(1, 9)
        xs = [max(0, base+g.randint(-2, 5)) for _ in range(n)]
        vms[f"v{i}"] = dict(service=f"v{i}", current=g.choice(hs), demand=dict(cpu=xs[0] if plain else xs, ram=g.randint(1, 3)))
        if g.random() < .15:
            vms[f"v{i}"]["eligible"] = [vms[f"v{i}"]["current"], g.choice(hs)][:1+(g.random() < .5)]
            vms[f"v{i}"]["eligible"] = sorted(set(vms[f"v{i}"]["eligible"]))
    s = dict(hosts={h: dict(cpu=g.randint(18, 40), ram=g.choice([5, 8, 20])) for h in hs}, vms=vms)
    load = {h: [sum(x["demand"]["cpu"] if plain else x["demand"]["cpu"][t] for x in vms.values() if x["current"] == h) for t in range(n)] for h in hs}
    if not plain and g.random() < .4:
        s["host_load"] = {h: dict(cpu=[x+g.randint(0, 4) for x in load[h]]) for h in hs if g.random() < .7}
    if plain or g.random() < .4:
        s["end_limits"] = {h: dict(cpu=g.choice([12, "15.5", 20])) for h in hs if g.random() < .7}
    if not plain:
        s["end_percentiles"] = {}
        for h in hs:
            if g.random() < .8:
                steps = sorted(g.sample(range(n), g.randint(2, n)))
                def rule(steps):
                    return dict(limit=g.choice([8, "10.5", 14]), steps=steps) | g.choice([
                        dict(percentile=g.choice([50, 75, "90"])), dict(percentile=g.choice([50, 75, "92.5"]), interpolate=True), dict(may_exceed=g.randint(0, len(steps)-1))])
                cut = g.randint(1, len(steps)-1)
                s["end_percentiles"][h] = dict(cpu=rule(steps) if g.random() < .6 else [rule(steps[:cut]), rule(steps[cut:])])
    if g.random() < .6:
        s["targets"] = [h for h in hs if g.random() < .7]
    if g.random() < .4:
        s["existing_end_violations"] = "no_worse"
    if g.random() < .3:
        s["existing_violations"] = "no_worse"
    if g.random() < .3:
        s["max_moves"] = g.randint(1, 3)
    return s


def judge(s, a):
    """(whether the layout keeps every rule, targets that are missed), by the text of the README alone."""
    vms, ok, missed = s["vms"], True, set()
    n = max(len(x) if type(x := v["demand"]["cpu"]) is list else 1 for v in vms.values())

    def series(v, r):
        x = vms[v]["demand"][r]
        return x if type(x) is list else [x]*n
    if sum(h != vms[v]["current"] for v, h in a.items()) > s.get("max_moves", 99):
        ok = False
    for h, cap in s["hosts"].items():
        soft = h in s.get("targets", ()) or s.get("existing_end_violations") == "no_worse"
        for r in ("cpu", "ram"):
            def total(where):
                return [sum(series(v, r)[t] for v in vms if where[v] == h) for t in range(n)]
            old, new = total({v: x["current"] for v, x in vms.items()}), total(a)
            if r in s.get("host_load", {}).get(h, {}):
                rest = [max(0, x-y) for x, y in zip(s["host_load"][h][r], old)]
                old, new = [x+y for x, y in zip(old, rest)], [x+y for x, y in zip(new, rest)]
            for t in range(n):
                over = old[t] > cap[r]
                if new[t] > (old[t] if over and s.get("existing_violations") == "no_worse" else cap[r]):
                    ok = False
                if s.get("existing_violations") == "no_worse" and over and any(a[v] == h != vms[v]["current"] and series(v, r)[t] for v in vms):
                    ok = False
            if r in s.get("end_limits", {}).get(h, {}):
                top = Fraction(s["end_limits"][h][r])
                if any(y > (max(x, top) if soft else top) for x, y in zip(old, new)):
                    ok = False
                if max(new) > top:
                    missed.add(h)
            rules = s.get("end_percentiles", {}).get(h, {}).get(r, [])
            for rule in rules if type(rules) is list else [rules]:
                def nth(xs):        # The percentile by nearest rank, from the lowest, or between two.
                    xs = sorted(xs[t] for t in rule["steps"])
                    if rule.get("interpolate"):
                        at = Fraction(rule["percentile"])*(len(xs)-1)/100
                        i = floor(at)
                        return xs[i]+(at-i)*(xs[min(i+1, len(xs)-1)]-xs[i])
                    return xs[(ceil(Fraction(rule["percentile"])*len(xs)/100) if "percentile" in rule else len(xs)-rule["may_exceed"])-1]
                top = Fraction(rule["limit"])
                if nth(new) > (max(top, nth(old)) if soft else top):
                    ok = False
                if nth(new) > top:
                    missed.add(h)
    return ok, missed & set(s.get("targets", ()))


def layouts(s):
    for hs in product(*(x.get("eligible", list(s["hosts"])) for x in s["vms"].values())):
        yield dict(zip(s["vms"], hs))


class Percentiles(unittest.TestCase):
    def test_every_layout(self):
        """The checker agrees with the restatement on every layout."""
        g, seen = Random(1), Counter()
        for i in range(300):
            s = case(g, i % 4 == 0)
            for a in layouts(s):
                ok, missed = judge(s, a)
                seen[ok] += 1
                try:
                    receipt = (check if i % 4 == 0 else check_series)(s, dict(assign=a, retired=[]))
                except ValueError as e:
                    self.assertFalse(ok, (s, a, e))
                    continue
                self.assertTrue(ok, (s, a))
                if s.get("targets"):
                    self.assertEqual(set(receipt["targets"]["unmet"]), missed)
                    seen["missed"] += bool(missed)
        self.assertGreater(min(seen[True], seen[False], seen["missed"]), 300, seen)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_best(self):
        """The search meets the most targets, then moves the fewest VMs, and says there is no plan only if there is none."""
        from isc_placement.series import propose_series
        from isc_placement.solve import propose
        g, seen = Random(2), Counter()
        for i in range(400):
            s = case(g, i % 4 == 0)
            goods = [(len(missed), sum(h != s["vms"][v]["current"] for v, h in a.items())) for a in layouts(s) for ok, missed in [judge(s, a)] if ok]
            r = (propose if i % 4 == 0 else propose_series)(s, 20)
            if not goods:
                self.assertTrue(r["status"].startswith("infeasible"), (s, r))
                seen["none"] += 1
                continue
            self.assertEqual(r["status"], "feasible", (s, r))
            ok, missed = judge(s, r["plan"]["assign"])
            self.assertTrue(ok)
            self.assertEqual((len(missed), r["receipt"]["moves"]), min(goods), (s, r))
            seen["some"] += bool(missed)
            seen["moved"] += bool(r["receipt"]["moves"])
            for row in r["objectives"]:
                self.assertTrue(row["name"] == "peak" or row["proven"], (s, r["objectives"]))
                if row["at_least"] is not None and row["name"] in ("targets", "cost"):
                    self.assertLessEqual(int(row["at_least"]), min(goods)[row["name"] == "cost"])
            if i % 4 and i % 8 < 4:     # Cut short, the bounds still hold.
                r = propose_series(s, g.choice([.01, .03, .06]))
                rows = {x["name"]: x for x in r.get("objectives", ())}
                if s.get("targets") and rows:
                    self.assertIsNotNone(rows["targets"]["at_least"])
                    self.assertLessEqual(int(rows["targets"]["at_least"]), min(goods)[0], (s, r))
                    seen["short"] += not r["proven_optimal"]
                if rows and rows["cost"]["at_least"] is not None:
                    self.assertLessEqual(int(rows["cost"]["at_least"]), min(c for k, c in goods if k == len(r["receipt"].get("targets", {}).get("unmet", ()))), (s, r))
        self.assertGreater(min(seen[k] for k in ("none", "some", "moved", "short")), 10, seen)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_what_has_to_leave(self):
        """No layout meets a target with fewer or cheaper VMs leaving it than leaving() says, also if that stops early."""
        from isc_placement.percentiles import leaving
        from isc_placement.tape import Tape
        g, seen = Random(9), Counter()
        for _ in range(250):
            s = case(g)
            s.pop("max_moves", None)
            s["targets"] = sorted(s["hosts"])
            for x in s["vms"].values():
                x["move_cost"] = g.choice([1, 1, 2, 4])
            tape = Tape(s)
            for h in s["targets"]:
                own = [v for v, x in s["vms"].items() if x["current"] == h]
                gone = [[v for v in own if a[v] != h] for a in layouts(s) if h not in judge(s, a)[1]]
                best = [min(map(len, gone)), min(sum(s["vms"][v]["move_cost"] for v in vs) for vs in gone)] if gone else None
                for budget in (300_000, 3, 0):
                    low = leaving(tape, h, budget)
                    if low is None:
                        self.assertIsNone(best, (s, h))
                        seen["never"] += 1
                    elif best:
                        self.assertLessEqual(low[0], best[0], (s, h, budget))
                        self.assertLessEqual(low[1], best[1], (s, h, budget))
                        seen["same"] += budget > 3 and best[0] > 0 and list(low) == best
        self.assertGreater(min(seen["never"], seen["same"]), 50, seen)

    def cases(self, g, count):
        """Snapshots with every host a target, and for each number of targets met the lowest cost over every layout."""
        for i in range(count):
            s = case(g, i % 4 == 0)
            s["targets"] = sorted(s["hosts"])
            for x in s["vms"].values():
                x["move_cost"] = g.choice([0, 1, 1, 2, 4])
            best, most = {}, s.get("max_moves", 99)
            for a in layouts(s):
                gone = [v for v, h in a.items() if h != s["vms"][v]["current"]]
                n = len(s["targets"])-len(judge(s, a)[1])
                if len(gone) <= most:
                    cost = sum(s["vms"][v]["move_cost"] for v in gone)
                    for k in range(n+1):
                        best[k] = min(cost, best.get(k, cost))
            yield s, best

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_bounds_to_prove(self):
        """No layout gets below the bounds that go to Lean, and they are as good as those of the search."""
        from isc_placement.leaving import Bounds
        from isc_placement.percentiles import leaving
        from isc_placement.tape import Tape
        seen = Counter()
        for i, (s, best) in enumerate(self.cases(Random(11), 250)):
            b = Bounds(s, 30)
            r = b.report()["targets"]
            self.assertLessEqual(max(best), len(s["targets"])-r["missed_at_least"], s)
            for k, low in best.items():
                if k:
                    self.assertLessEqual(r["cost_at_least"][str(k)], low, s)
                    seen["same"] += low > 0 and r["cost_at_least"][str(k)] == low
            seen["missed"] += r["missed_at_least"] > 0
            if i % 4:
                tape = Tape(s)
                for h, x in r["leaving"].items():
                    self.assertEqual(x and (x["moves_at_least"], x["cost_at_least"]), leaving(tape, h), (s, h))
        self.assertGreater(min(seen["same"], 3*seen["missed"]), 50, seen)

    @unittest.skipUnless(shutil.which("lean") and HAS_SOLVER, "requires Lean and solve extra")
    def test_lean_bounds(self):
        from isc_placement.leaving import Bounds
        library = None
        parts, kinds, bad = [], Counter(), []
        for i, (s, _) in enumerate(self.cases(Random(12), 150)):
            text = Bounds(s, 30).source()
            library, own = text.split("\nnamespace Site\n")
            parts.append(f"\nnamespace Site{i}\n"+own.replace("end Site\n", f"end Site{i}\n"))
            kinds.update(k for k in ("never", "host0_cost", "cost_of_2", "most_met ", "most_met_by_moves") if f"theorem {k}" in own)
            # Each claim one higher, a limit that is looser, and a VM that frees more.
            m = re.search(r"at least ([1-9]\d*)\. -/\ntheorem (cost_of_\d+) .*\n.*", own)
            if m and len(bad) < 9:
                low = int(m[1])
                bad.append(own.replace(m[0], m[0].replace(f": {low} ≤ total", f": {low+1} ≤ total").replace(f" {low} hosts costs", f" {low+1} hosts costs")))
                bad.append(re.sub(r"(  ⟨\d+, \d+, \d+, )-?\d+", r"\g<1>1000000", own))
                bad.append(re.sub(r"⟨(\d+), \[\d+((?:, \d+)*)\]⟩", r"⟨\1, [1000000\2]⟩", own))
        self.assertEqual(len(kinds), 5, kinds)
        r = lean(library+"".join(parts))
        self.assertEqual(r.returncode, 0, (r.stdout+r.stderr)[:2000])
        self.assertNotIn("sorry", library)
        self.assertEqual(len(bad), 9)
        for own in bad:
            r = lean(library+"\nnamespace Site\n"+own)
            self.assertNotEqual(r.returncode, 0, own)
            self.assertIn("decide", r.stdout+r.stderr)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_bound_command(self):
        s = dict(hosts=dict(a=dict(cpu=20), b=dict(cpu=20)), end_limits=dict(a=dict(cpu="7.5")), targets=["a"],
                 vms={f"v{i}": dict(service=f"v{i}", current="a", demand=dict(cpu=3), move_cost=i+1) for i in range(4)})
        with tempfile.TemporaryDirectory() as d:
            for extra, name in ({}, "x.lean"), (dict(objective=dict(balance=dict(cpu={}), min_gain="0.01")), "y-targets.lean"):
                path = Path(d)/"s.json"
                path.write_text(json.dumps(s | extra))
                r = subprocess.run([sys.executable, "-m", "isc_placement", str(path), "--bound", "--seconds", "4", "--lean", str(Path(d)/(name[0]+".lean"))], capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertEqual(json.loads(r.stdout)["targets"], dict(missed_at_least=0, cost_at_least={"1": 3}, leaving=dict(a=dict(cost_at_least=3, moves_at_least=2))))
                self.assertIn("theorem cost_of_1", (Path(d)/name).read_text())

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_chains_on_full_sites(self):
        """Where hosts are full, targets need chains of moves. Every plan from chase() passes with its steps and meets as many as it says, and no result is worse."""
        from isc_placement.quick import Quick
        from isc_placement.series import propose_series
        from isc_placement.tape import Tape
        g, seen = Random(8), Counter()
        for n in range(12):
            s = dict(hosts={}, vms={}, existing_end_violations="no_worse", end_percentiles={}, targets=["h0", "h1", "h2"])
            for h in range(8):
                here = {f"v{h}-{k}": dict(service=f"v{h}-{k}", demand=dict(cpu=[g.randint(1, 9) for _ in range(12)], ram=g.choice([4, 8])), current=f"h{h}") for k in range(6)}
                load = [sum(x) for x in zip(*(x["demand"]["cpu"] for x in here.values()))]
                s["vms"] |= here
                s["hosts"][f"h{h}"] = dict(cpu=max(load)+4, ram=sum(x["demand"]["ram"] for x in here.values())+(4 if h > 5 else 0))
                if h < 3:
                    s["end_percentiles"][f"h{h}"] = dict(cpu=dict(limit=sorted(load)[-3]-4, may_exceed=2))
            tape = Tape(s)
            q = Quick(tape.m, tape)
            single = q.relieve()
            before = len(check_series(s, single)["targets"]["met"]) if single["steps"] else 0
            most = before
            for plan in q.chase(monotonic()+1, single["steps"]):
                r = check_series(s, plan)
                self.assertEqual(len(r["targets"]["met"]), q.met)
                most = max(most, q.met)
                seen["plans"] += 1
            seen["more"] += most > before
            if n % 3 == 0:
                r = propose_series(s, 4, executable=True)
                self.assertGreaterEqual(len(r["receipt"]["targets"]["met"]), most, s)
                self.assertEqual(len(r["receipt"]["targets"]["met"]), 3-int(r["objectives"][0]["value"]))
                # Plans for one target each, one that is no plan and one that breaks a limit.
                own = [x["plan"] for h in s["targets"] for x in [propose_series(s | dict(targets=[h]), 1, executable=True)] if x["receipt"]["moves"]]
                every = dict(assign={v: "h7" for v in s["vms"]}, retired=[], steps=[dict(vm=v, to="h7") for v in s["vms"] if s["vms"][v]["current"] != "h7"])
                r = propose_series(s, 1, executable=True, start=[*own, {}, every])
                self.assertEqual([("met" in x, "error" in x) for x in r["start"]], [(True, False)]*len(own)+[(False, True)]*2, r["start"])
                for x in r["start"][:len(own)]:
                    self.assertGreaterEqual(len(r["receipt"]["targets"]["met"]), len(x["met"]))
                    seen["own"] += 1
            few = s | dict(max_moves=2)
            tape = Tape(few)
            for plan in Quick(tape.m, tape).relieved(monotonic()+.3):
                if len(plan["steps"]) <= 2:
                    check_series(few, plan)
        self.assertGreater(min(seen["plans"], 5*seen["more"], 5*seen["own"]), 20, seen)
        with self.assertRaisesRegex(ValueError, "start needs targets"):
            propose_series({k: x for k, x in s.items() if k != "targets"}, 1, start=[every])

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_balance_and_steps(self):
        """With a balance goal and an order of moves, plans keep the rules, and no layout that meets as many targets has a lower score."""
        from isc_placement.curve import propose_curve
        from isc_placement.series import propose_series
        g, seen = Random(3), Counter()
        for i in range(40):
            s = case(g) | dict(objective=dict(balance=dict(cpu=dict(target="0.5")), min_gain="0.01"))
            scores = []
            for a in layouts(s):
                if judge(s, a)[0]:
                    r = check_series(s, dict(assign=a, retired=[]))
                    scores.append((len(judge(s, a)[1]), Fraction(r["balance"]["value"])))
            for more in ({}, dict(executable=True)):
                r = propose_series(s, 10, **more)
                if "plan" not in r:
                    self.assertTrue(more or not scores, (s, r))
                    continue
                self.assertEqual(r["plan"]["assign"].keys(), s["vms"].keys())      # No internal entries.
                now = len(judge(s, r["plan"]["assign"])[1]), Fraction(r["receipt"]["balance"]["value"])
                self.assertTrue(judge(s, r["plan"]["assign"])[0])
                self.assertGreaterEqual(now, min(scores))
                if not more:
                    self.assertEqual(now, min(scores), (s, r))
                seen["plans"] += 1
            if i % 4 == 0:
                for row in propose_curve(s, 4, 3)["curve"]:
                    ok, missed = judge(s, row["plan"]["assign"])
                    self.assertTrue(ok)
                    if s.get("targets"):
                        self.assertEqual(len(row["targets"]["unmet"]), len(missed))
                    seen["rows"] += 1
        self.assertGreater(min(seen["plans"], seen["rows"]), 5, seen)

    def test_percentile_counts(self):
        """95% of 20 steps leaves one over. The receipt says what the percentile is."""
        s = dict(hosts=dict(a=dict(cpu=10), b=dict(cpu=10)), end_percentiles=dict(a=dict(cpu=dict(limit=5, percentile=95))),
                 vms=dict(v=dict(service="v", current="a", demand=dict(cpu=[5]*19+[9]))))
        r = check_series(s, dict(assign=dict(v="a"), retired=[]))
        self.assertEqual(r["end_percentiles"]["a"]["cpu"], dict(limit=5, start=5, end=5, steps_over=1, may_exceed=1, of=20))
        s["vms"]["v"]["demand"]["cpu"][0] = 6
        with self.assertRaisesRegex(ValueError, "a: cpu end percentile: 2 time steps over the limit, 1 may be"):
            check_series(s, dict(assign=dict(v="a"), retired=[]))
        r = nightly_series(s, dict(assign=dict(v="b"), retired=[], steps=[dict(vm="v", to="b")]), dict(minutes=1, window=5))
        self.assertEqual(r["status"], "feasible")

    def test_days(self):
        """One percentile a day, between two ranks, on days with different numbers of steps. The highest of them counts."""
        days = [list(range(97)), list(range(97, 190))]
        load = [t % 97 for t in days[0]]+[(2*t) % 93 for t in range(93)]
        s = dict(hosts=dict(a=dict(cpu=100), b=dict(cpu=100)), vms=dict(v=dict(service="v", current="a", demand=dict(cpu=load))))
        stay = dict(assign=dict(v="a"), retired=[])

        def rules(limit):
            return dict(end_percentiles=dict(a=dict(cpu=[dict(limit=limit, percentile=95, interpolate=True, steps=x) for x in days])))
        r = check_series(s | rules("91.2"), stay)["end_percentiles"]["a"]["cpu"]
        self.assertEqual([(x["end"], x["may_exceed"], x["of"]) for x in r], [("91.2", 5, 97), ("87.4", 5, 93)])
        with self.assertRaisesRegex(ValueError, "a: cpu end percentile: 91.2 is over 91.19"):
            check_series(s | rules("91.19"), stay)

    def test_refusals(self):
        s = dict(hosts=dict(a=dict(cpu=10, ram=5)), vms=dict(v=dict(service="v", current="a", demand=dict(cpu=[5, 6], ram=1))))
        stay = dict(assign=dict(v="a"), retired=[])
        for rule, why in ((dict(limit=5), "percentile or may_exceed"), (dict(limit=5, percentile=0), "percentile"), (dict(limit=5, percentile=101), "percentile"), (dict(limit=-5, percentile=50), "end_percentiles: a: cpu: limit: -5"),
                          (dict(limit=5, may_exceed=2), "may_exceed"), (dict(limit=5, may_exceed=0, steps=[2]), "steps"), (dict(limit=5, may_exceed=0, steps=[1, 1]), "steps"),
                          (dict(limit=5, may_exceed=0, interpolate=True), "interpolate"), ([], "takes a limit"), ([dict(limit=5, percentile=50), dict(limit=5)], r"cpu \(1\) takes")):
            with self.assertRaisesRegex(ValueError, why):
                check_series(s | dict(end_percentiles=dict(a=dict(cpu=rule))), stay)
        good = dict(limit=6, may_exceed=0)
        check_series(s | dict(end_percentiles=dict(a=dict(cpu=good))), stay)
        for more, why in ((dict(end_percentiles=dict(a=dict(ram=good))), "time series"), (dict(end_percentiles=dict(a=dict(cpu=good)), departure_credit=dict(cpu="0.5")), "departure_credit"),
                          (dict(targets=["x"]), "targets"), (dict(existing_end_violations="yes"), "existing_end_violations"), (dict(end_rules=[1]), "end_rules")):
            with self.assertRaisesRegex(ValueError, why):
                check_series(s | more, stay)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_untouched_host(self):
        """A host over its end limit blocks every plan, unless it may stay so. Then it takes nothing in."""
        from isc_placement.series import propose_series
        on = lambda h, x, **more: dict(service="s", current=h, demand=dict(cpu=[x]*3)) | more
        s = dict(hosts={h: dict(cpu=20) for h in "abc"}, end_limits={h: dict(cpu=10) for h in "abc"}, vms=dict(big=on("a", 15, eligible=["a"]), x=on("b", 8), y=on("b", 4)))
        r = propose_series(s, 3)
        self.assertTrue(r["status"].startswith("infeasible"))
        self.assertIn("existing_end_violations", r["hint"])
        r = propose_series(s | dict(existing_end_violations="no_worse"), 5, executable=True)
        self.assertEqual((r["status"], r["receipt"]["moves"]), ("feasible", 0))
        r = propose_series(s | dict(targets=["a", "b"]), 5, executable=True)
        self.assertEqual((r["receipt"]["targets"], r["receipt"]["moves"]), (dict(met=["b"], unmet=["a"]), 1))
        self.assertEqual(r["plan"]["assign"]["big"], "a")
        self.assertTrue(all(x["to"] == "c" for x in r["plan"]["steps"]))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_reasons_count_vms(self):
        """Load that no VM explains is not counted as a VM."""
        from isc_placement.series import propose_series
        s = dict(hosts=dict(a=dict(cpu=20), b=dict(cpu=20)), end_limits=dict(a=dict(cpu=5), b=dict(cpu=5)), host_load=dict(a=dict(cpu=[9, 9])),
                 vms={v: dict(service=v, current="a", demand=dict(cpu=[2, 2])) for v in "xyz"})
        r = propose_series(s | dict(vms=s["vms"] | dict(w=dict(service="w", current="b", demand=dict(cpu=[2, 2])))), 3)
        self.assertRegex(r["reason"], r"the 4 VMs that may go nowhere else and the load that no VM explains on 1 hosts need 11|the load that no VM explains on 1 hosts need")
        self.assertNotIn("5 VMs", r["reason"])

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_curve_says_how_many(self):
        """If it takes more moves than asked for, the curve says so instead of only `unknown`."""
        from isc_placement.curve import propose_curve
        s = dict(hosts={h: dict(cpu=40) for h in "abc"}, end_limits=dict(a=dict(cpu=10)), objective=dict(balance=dict(cpu={}), min_gain=0),
                 vms={f"v{i}": dict(service="s", current="a", demand=dict(cpu=[5, 5])) for i in range(7)})
        r = propose_curve(s, 6, 3, executable=True)
        self.assertTrue(r["status"].startswith("infeasible"), r)
        self.assertIn("no plan with up to 3 moves", r["reason"])
        r = propose_curve(s, 6, 6, executable=True)
        self.assertEqual((r["status"], r["curve"][0]["moves"]), ("feasible", 5))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_other_questions(self):
        """A request is judged with every target left as it is."""
        from isc_placement.fit import fit
        s = dict(hosts=dict(a=dict(cpu=20), b=dict(cpu=20)), end_limits=dict(a=dict(cpu=5)), targets=["a"], vms=dict(x=dict(service="x", current="a", eligible=["a"], demand=dict(cpu=[9, 9]))))
        r = fit(s, dict(service="n", demand=dict(cpu=[6, 6])), 5)
        self.assertEqual((r["verdict"], r["hosts"]), ("fits_now", ["b"]))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        """The generated files hold, and one with a lower limit or fewer steps that may be over does not."""
        g, done, seen = Random(5), 0, 0
        while done < 5 or not seen:
            s = case(g)
            plan = next((dict(assign=a, retired=[]) for a in layouts(s) if judge(s, a)[0] and any(h != s["vms"][v]["current"] for v, h in a.items())), None)
            if not plan or not s["end_percentiles"]:
                continue
            first, *rest = list(replays(s, plan))
            self.assertIn("theorem within", first)
            self.assertEqual(lean(first).returncode, 0)
            self.assertEqual(lean(rest[0]).returncode, 0)
            row = r"\n   (\d+), (\d+), (\d+), (\d+), (\d+), (\d+)⟩"
            low, most, high, part, whole, limit = map(int, re.search(row, first).groups())
            for bad in ((-1, most, high, part, whole, limit), (low, most, high, part, whole, -1), (low, 99, high, part, whole, limit), *(((low, most, -1, part, whole, limit),) if part else ())):
                self.assertNotEqual(lean(re.sub(row, "\n   "+", ".join(map(str, bad))+"⟩", first, count=1)).returncode, 0, bad)
            seen += bool(re.search(row.replace(r"(\d+), (\d+), (\d+)⟩", r"[1-9]\d*, (\d+), (\d+)⟩"), first))
            done += 1


if __name__ == "__main__":
    unittest.main()
