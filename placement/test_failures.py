"""Surviving the failure of any one host: VMs that start again elsewhere, and load that others take over."""
import importlib.util
import itertools
import re
import shutil
import unittest
from collections import Counter
from fractions import Fraction
from random import Random
from time import monotonic
from unittest.mock import patch

from isc_placement import Model, check
from isc_placement.proof import CORE, library, optimality, replay
from isc_placement.series import check_series, propose_series, replays
from test_refute import lean

HAS_SOLVER = importlib.util.find_spec("ortools")


def vm(nic, ram, service, host=None, **more):
    return dict(demand=dict(nic=nic, ram=ram), service=service, current=host) | more


# If a gateway's host fails, the two others carry 9 each. That leaves no room for a worker of 2 next to them.
GATEWAYS = dict(hosts={h: dict(nic=10, ram=20) for h in "abcd"}, service_caps=dict(gw=1),
                host_failure=dict(takeover=dict(gw=["nic"]), limits=dict(d=dict(nic=12))), vms=dict(
                    g1=vm(6, 4, "gw", "a"), g2=vm(6, 4, "gw", "b"), g3=vm(6, 4, "gw", "c"),
                    w1=vm(2, 6, "w", "a"), w2=vm(2, 6, "w", "b"), w3=vm(3, 6, "w", "c")))


def stay(s):
    return dict(assign={v: x["current"] for v, x in s["vms"].items() if x.get("current")}, retired=[])


def fleet(g):
    names = "abcd"[:g.choice([3, 3, 4])]
    vms = {}
    for i in range(g.randint(2, 5)):
        row = vms[f"v{i}"] = vm(g.randint(0, 5), g.randint(0, 5), g.choice("ggwx"))
        if g.random() < .75:
            row["current"] = g.choice(names)
        elif g.random() < .6:
            row["optional"] = True
        if g.random() < .2:
            row["eligible"] = sorted(g.sample(names, g.randint(1, len(names))))
    s = dict(hosts={h: dict(nic=g.randint(5, 11), ram=g.randint(5, 11)) for h in names}, vms=vms)
    f = s["host_failure"] = {}
    if g.random() < .7:
        f["takeover"] = dict(g=g.choice([["nic"], ["nic"], ["nic", "ram"]]))
    if g.random() < .3:
        f["down"] = ["x"]
    elif g.random() < .3:
        f.update(others="down", restart=["w"])
    if g.random() < .4:
        f["limits"] = {h: dict(nic=g.randint(6, 14)) for h in names if g.random() < .6}
    if g.random() < .3:
        f["hosts"] = sorted(g.sample(names, 2))
    if g.random() < .4:
        s["service_caps"] = dict(g=g.choice([1, 2]))
    if g.random() < .2 and len(vms) > 2:
        s["apart"] = [["v0", "v1"]]
    if g.random() < .15:
        s["retire"] = 1
    if g.random() < .2:
        s.update(domains=dict(rack={h: g.choice("pq") for h in names}), domain_caps=dict(rack=dict(w=1)))
    if g.random() < .3:
        s["departure_credit"] = dict(nic=g.choice(["0.5", "0"]))
    if g.random() < .2:
        s["existing_violations"] = "no_worse"
    if g.random() < .2:
        s["end_limits"] = dict(a=dict(nic=g.randint(4, 10)))
    if g.random() < .15:
        s["forbidden_assignments"] = [dict(v0="a", v1="b")]
    if g.random() < .2:
        s["max_moves_by_service"] = dict(a=0, w=3)
    return s


def survives(s, a, retired):
    """The rule in the README, restated apart from the package."""
    f, vms = s["host_failure"], s["vms"]
    hosts, service = [h for h in s["hosts"] if h not in retired], {v: x["service"] for v, x in vms.items()}
    takeover, resources = f.get("takeover", {}), ("nic", "ram")
    keep = {r: 1-Fraction(s.get("departure_credit", {}).get(r, 1)) for r in resources}
    caps, racks = s.get("service_caps", {}), s.get("domains", {}).get("rack", {})

    def starts(x):
        listed = x in f.get("restart", [])
        return x not in takeover and x not in f.get("down", []) and (listed or f.get("others") != "down")
    for bad in f.get("hosts", hosts):
        if bad in retired:
            continue
        up = [h for h in hosts if h != bad]
        load = {(h, r): sum(keep[r]*x["demand"][r] for v, x in vms.items() if x["current"] == h != a.get(v)) +
                sum(vms[v]["demand"][r] for v in a if a[v] == h) for h in up for r in resources}
        for t, shared in takeover.items():
            lost = [v for v in a if service[v] == t and a[v] == bad]
            left = [v for v in a if service[v] == t and a[v] != bad]
            if lost and not left:
                return False
            for v, r in itertools.product(left, shared):
                load[a[v], r] += Fraction(sum(vms[u]["demand"][r] for u in lost), len(left))
        new = [v for v in a if a[v] == bad and starts(service[v])]

        def fits(to):
            now = {v: h for v, h in a.items() if h != bad} | dict(zip(new, to))
            return (all(h in vms[v].get("eligible", up) for v, h in zip(new, to)) and
                    all(load[h, r]+sum(vms[v]["demand"][r] for v, k in zip(new, to) if k == h) <=
                        f.get("limits", {}).get(h, {}).get(r, s["hosts"][h][r]) for h in up for r in resources) and
                    all(sum(service[v] == c and k == h for v, k in now.items()) <= n for c, n in caps.items() for h in up) and
                    not any(p in now and now[p] == now.get(q) for p, q in s.get("apart", [])) and
                    all(sum(service[v] == c and racks[h] == z for v, h in now.items()) <= n
                        for c, n in s.get("domain_caps", {}).get("rack", {}).items() for z in "pq"))
        if not any(map(fits, itertools.product(up, repeat=len(new)))):
            return False
    return True


def plans(s):
    """Every plan that passes the other rules, as (score, plan)."""
    plain, vms = {k: x for k, x in s.items() if k != "host_failure"}, s["vms"]
    for retired in itertools.combinations(s["hosts"], s.get("retire", 0)):
        for to in itertools.product(*[[*x.get("eligible", s["hosts"])]+[None]*x.get("optional", False) for x in vms.values()]):
            plan = dict(assign={v: h for v, h in zip(vms, to) if h}, retired=list(retired))
            try:
                r = check(plain, plan)
            except ValueError:
                continue
            yield (len(r.get("unplaced", ())), r["moves"], Fraction(r["peak"])), plan


class Failures(unittest.TestCase):
    def refuse(self, why, f, *args):
        with self.assertRaisesRegex(ValueError, why):
            f(*args)

    def test_random(self):
        """check() and propose() against every layout and every way to start VMs again."""
        g, seen = Random(3), Counter()
        for i in range(250):
            s, good = fleet(g), []
            for score, plan in plans(s):
                ok = survives(s, plan["assign"], plan["retired"])
                try:
                    r = check(s, plan)
                    self.assertTrue(ok, (s, plan))
                    self.assertEqual(check(s, plan | dict(recovery={f: x["restart"] for f, x in r["host_failures"].items()}))
                                     ["host_failures"], r["host_failures"])
                    good.append(score)
                except ValueError as e:
                    self.assertFalse(ok, (s, plan, e))
                    seen["mattered"] += 1
            if HAS_SOLVER and i % 2:
                import isc_placement.solve as solve
                old, solve.RESTARTS = solve.RESTARTS, g.choice([0, solve.RESTARTS])
                r = solve.propose(s, 20)
                solve.RESTARTS = old
                if good:
                    q = r["receipt"]
                    self.assertEqual((len(q.get("unplaced", ())), q["moves"], Fraction(q["peak"])), min(good), s)
                    self.assertTrue(r["proven_optimal"])
                else:
                    self.assertTrue(r["status"].startswith("infeasible"), s)
                seen["none" if not good else "found"] += 1
        self.assertTrue(seen["mattered"] > 100, seen)

    def test_example(self):
        self.refuse("if a fails: b: nic capacity", check, GATEWAYS, stay(GATEWAYS))
        down = GATEWAYS | dict(host_failure=dict(others="down"))
        self.assertEqual(check(down, stay(down))["host_failures"]["a"]["restart"], {})
        self.assertEqual(check(down, stay(down))["host_failures"]["a"]["down"], ["g1", "w1"])
        alone = dict(hosts=GATEWAYS["hosts"], vms=dict(g1=GATEWAYS["vms"]["g1"]), host_failure=GATEWAYS["host_failure"])
        self.refuse("if a fails: no other VM of gw can take over", check, alone, stay(alone))
        full = dict(hosts=dict(a=dict(nic=9, ram=9), b=dict(nic=9, ram=9)), host_failure={},
                    vms=dict(x=vm(1, 5, "x", "a"), y=vm(1, 5, "y", "b")))
        self.refuse("if a fails: there is no room to start x", check, full, stay(full))
        check(full | dict(host_failure=dict(hosts=[])), stay(full))
        check(full | dict(host_failure=dict(limits=dict(a=dict(ram=10), b=dict(ram=10)))), stay(full))

    def test_recovery(self):
        s = dict(hosts={h: dict(nic=9, ram=9) for h in "abc"}, host_failure={}, vms=dict(x=vm(1, 5, "x", "a"), y=vm(1, 5, "y", "b")))
        self.assertEqual(check(s, stay(s))["host_failures"]["a"]["restart"], dict(x="c"))
        self.refuse("if a fails: b: ram capacity", check, s, stay(s) | dict(recovery=dict(a=dict(x="b"))))
        self.refuse("if a fails: x: forbidden", check, s, stay(s) | dict(recovery=dict(a=dict(x="a"))))
        self.refuse("if a fails: expected", check, s, stay(s) | dict(recovery=dict(a={})))
        self.refuse("recovery names", check, s, stay(s) | dict(recovery=dict(z={})))
        self.refuse("expected", check, {k: x for k, x in s.items() if k != "host_failure"}, stay(s) | dict(recovery={}))

    def test_input(self):
        for bad in (dict(hosts=["z"]), dict(takeover=dict(gw=[])), dict(takeover=dict(gw=["cpu"])), dict(takeover=["gw"]),
                    dict(down="gw"), dict(down=["gw"], restart=["gw"]), dict(others="up"), dict(limits=dict(z={})),
                    dict(limits=dict(a=dict(cpu=1))), dict(other=1), []):
            with self.assertRaises(ValueError):
                Model(GATEWAYS | dict(host_failure=bad))
        with self.assertRaisesRegex(ValueError, "pools"):
            Model(GATEWAYS | dict(pools=dict(gw=dict(remove=1))))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_options(self):
        from isc_placement.solve import explain, propose
        r = propose(GATEWAYS, 5, executable=True)
        self.assertEqual((r["receipt"]["moves"], r["proven_optimal"]), (3, True))
        self.assertEqual(set(r["plan"]["recovery"]), set("abcd"))
        self.assertEqual(check(GATEWAYS, r["plan"]), r["receipt"])
        with self.assertRaisesRegex(ValueError, "host_failure"):
            explain(GATEWAYS, 1)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_time_series(self):
        """The gateways are busy at different times, so what one takes over depends on the time step."""
        s = dict(hosts={h: dict(nic=10, ram=20) for h in "abc"}, host_load=dict(a=dict(nic=[5, 1, 1])),
                 host_failure=dict(takeover=dict(gw=["nic"])), vms=dict(
                     g1=vm([4, 1, 1], 4, "gw", "a"), g2=vm([1, 5, 1], 4, "gw", "b"), w=vm([1, 1, 6], 6, "w", "b"),
                     x=vm([1, 1, 4], 6, "x", "a")))
        r = propose_series(s, 20, executable=True)
        receipt = check_series(s, {k: x for k, x in r["plan"].items() if k != "recovery"})
        self.assertEqual(receipt["host_failures"].keys(), set("abc"))
        self.assertIn(receipt["host_failures"]["a"]["tightest"]["resource"], ("nic", "ram"))
        self.assertEqual(r["receipt"]["host_failures"], check_series(s, r["plan"])["host_failures"])
        # Taking over 4 on top of 7 is too much at time step 0 alone.
        s["vms"]["w"]["demand"]["nic"] = [6, 1, 1]
        with self.assertRaisesRegex(ValueError, "time step 0: if a fails: b: nic@0 capacity"):
            check_series(s, stay(s))


    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_no_time(self):
        """If time runs out, a plan that changes nothing is not an answer, and the limit covers the whole call."""
        from isc_placement.solve import Search
        g = Random(8)
        s = dict(hosts={f"h{i}": dict(nic=900, ram=100) for i in range(6)}, vms={}, host_failure=dict(others="down"))
        for i in range(48):
            s["vms"][f"v{i}"] = vm([g.randint(0, 100) for _ in range(300)], g.randint(4, 12), f"s{i}", f"h{i % 6}")
        s["vms"]["new"] = vm(0, 40, "new", optional=True)
        r = propose_series(s, 0, executable=True)
        self.assertEqual((r["status"], r["plans_checked"]), ("unknown", 0))
        self.assertIn("before any plan was checked", r["reason"])
        self.assertTrue(r.keys().isdisjoint({"plan", "receipt", "unchanged"}))
        self.assertLess(r["seconds"]["total"], 6)
        with patch.object(Search, "build", side_effect=TimeoutError), patch.object(Search, "squeeze", return_value=[]):
            r = propose_series(s, 3, executable=True)
        self.assertEqual((r["status"], r["unchanged"]["receipt"]["moves"], r["plans_checked"]), ("unknown", 0, 0))
        self.assertNotIn("plan", r)
        self.assertIn("ran out", r["reason"])
        check_series(s, r["unchanged"]["plan"])
        self.assertLess(r["seconds"]["total"], 6)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_retired_hosts_do_not_fail(self):
        """b has a lower limit after a failure of c. If c retires, that cannot happen, and moving v0 is enough."""
        from isc_placement.solve import propose
        s = dict(hosts=dict(a=dict(nic=6, ram=5), b=dict(nic=11, ram=9), c=dict(nic=8, ram=10)), retire=1, departure_credit=dict(nic="0.5"),
                 vms=dict(v0=vm(3, 2, "g", "b"), v1=vm(5, 0, "x", "b")), host_failure=dict(
                     takeover=dict(g=["nic", "ram"]), others="down", limits=dict(a=dict(nic=7), b=dict(nic=6)), hosts=["b", "c"]))
        r = propose(s, 5)
        self.assertEqual((r["plan"]["retired"], r["receipt"]["moves"], r["proven_optimal"]), (["c"], 1, True))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_long_history(self):
        """A year of hourly samples in steps of six hours, with every host failure, within the limit. It once took minutes."""
        g = Random(3)
        s = dict(hosts={f"h{i}": dict(cpu=1200, ram=104) for i in range(12)}, vms={}, host_failure=dict(
            takeover={f"gw{p}": ["cpu"] for p in range(3)}, others="down"), service_caps={f"gw{p}": 1 for p in range(3)})
        for i in range(120):
            s["vms"][f"v{i}"] = vm(0, g.choice([8, 10]), f"s{i}", f"h{i % 12}")
        for i in range(12):
            s["vms"][f"gw{i}"] = vm(0, 4, f"gw{i % 3}", f"h{i}")
        for v in s["vms"].values():
            top = g.randint(10, 100)
            v["demand"] = dict(cpu=[g.randint(0, top) for _ in range(1441)], ram=v["demand"]["ram"])
        s["vms"]["new"] = dict(demand=dict(cpu=0, ram=16), service="new", optional=True)
        began = monotonic()
        r = propose_series(s, 20, executable=True)
        self.assertLess(monotonic()-began, 25)      # Some slack for a busy computer.
        self.assertEqual((r["status"], r["receipt"].get("unplaced", [])), ("feasible", []))
        self.assertGreater(r["receipt"]["moves"], 0)
        self.assertEqual(r["receipt"]["host_failures"].keys(), s["hosts"].keys())
        parts = dict(r["seconds"])
        total = parts.pop("total")
        self.assertGreater(parts.keys(), {"reading", "layouts", "ordering", "failures", "checking", "receipt"})
        self.assertLess(abs(total-sum(parts.values())), 2)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_gateways_stay(self):
        """Small VMs make room around gateways, on a fleet where letting every gateway move is too much to search."""
        from isc_placement.solve import propose
        g, names = Random(1), [f"h{i:02}" for i in range(16)]
        s = dict(hosts={h: dict(nic=64, ram=400) for h in names}, vms={}, service_caps={f"gw{p}": 1 for p in range(4)},
                 host_failure=dict(takeover={f"gw{p}": ["nic"] for p in range(4)}, others="down"))
        for i in range(240):
            s["vms"][f"v{i}"] = vm(g.randint(0, 4), g.choice([8, 16]), f"s{i}", names[i % 16])
        for i, h in enumerate(names):
            s["vms"][f"gw{h}"] = vm(20, 8, f"gw{i//4}", h)
        self.refuse("fails: .* nic capacity", check, s, stay(s))
        r = propose(s, 12, executable=True)
        self.assertEqual(r["status"], "feasible")
        self.assertFalse([x for x in r["plan"]["steps"] if x["vm"].startswith("gw")])


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Kernel(unittest.TestCase):
    def verdicts(self, sources):
        """The numbers of the sources that Lean rejects."""
        start = library(*CORE, "Failure")
        text, ends = start+"\nopen Placement\n", []
        for i, source in enumerate(sources):
            self.assertTrue(source.startswith(start))
            part = re.sub(r"^(open Placement|#print axioms.*)$", "", source[len(start):], flags=re.M)
            text += f"namespace T{i}\n{part}\nend T{i}\n"
            ends.append(text.count("\n"))
        run = lean(text)
        failed = {next(i for i, end in enumerate(ends) if line <= end)
                  for line in map(int, re.findall(r"\.lean:(\d+):\d+: error", run.stdout))}
        self.assertEqual(run.returncode != 0, bool(failed), run.stdout[:2000]+run.stderr)
        self.assertNotIn("sorry", run.stdout if not failed else "")
        return failed

    def test_random(self):
        g, sources = Random(5), []
        while len(sources) < 50:
            s = fleet(g)
            good = [plan for _, plan in plans(s) if survives(s, plan["assign"], plan["retired"])]
            if good:
                sources.append(replay(s, g.choice(good)))
        self.assertEqual(self.verdicts(sources), set())

    def test_forged(self):
        s = GATEWAYS
        plan = dict(assign=dict(g1="d", g2="b", g3="c", w1="a", w2="d", w3="a"), retired=[])
        good = replay(s, plan)
        head = "def reaction : Reaction := "
        old = next(line for line in good.splitlines() if line.startswith(head))
        self.assertIn("(4,0,⟨12,1⟩)", old)
        nobody = old.replace("[(0,[0])]", "[]", 1)
        self.assertNotEqual(nobody, old)
        bad = [good.replace(old, new) for new in (
            old.replace("⟨12,1⟩", "⟨10,1⟩"),    # d takes less during a failure
            old.replace("(4,0,", "(3,0,"),      # another host has the higher limit
            nobody)]                            # gateways would have to start again
        moved = good.replace("def final : List Nat := [4,", "def final : List Nat := [1,")
        self.assertNotEqual(moved, good)
        less = re.sub(r"(theorem anyHostMayFail : ∀ f ∈ )\[1,2,3,4\]", r"\1[1,2,3,4,5]", good)
        self.assertNotEqual(less, good)
        homes = re.sub(r"(Snapshot.survives \[[0-9,]*),[0-9]\]", r"\1,0]", good, count=1)
        self.assertNotEqual(homes, good)
        sources = [good, *bad, moved, less, homes]
        self.assertEqual(self.verdicts(sources), set(range(1, len(sources))))

    def test_series_and_claims(self):
        s = dict(hosts={h: dict(nic=10, ram=20) for h in "abc"}, host_load=dict(a=dict(nic=[5, 1, 2])),
                 host_failure=dict(takeover=dict(gw=["nic"])), vms=dict(
                     g1=vm([4, 1, 1], 4, "gw", "a"), g2=vm([1, 5, 1], 4, "gw", "b"), w=vm([1, 1, 5], 6, "w", "b")))
        self.assertEqual(self.verdicts([*replays(s, stay(s), 2)]), set())
        if HAS_SOLVER:
            plan = dict(assign=dict(g1="d", g2="b", g3="c", w1="a", w2="d", w3="a"), retired=[])
            source, *_ = optimality(GATEWAYS, plan)
            run = lean(source)
            self.assertEqual(run.returncode, 0, run.stdout[-3000:])
            self.assertIn("anyHostMayFail", source)


if __name__ == "__main__":
    unittest.main()
