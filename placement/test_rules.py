"""Lean proofs that use move limits per service, partial credit, soft limits, pool shares, move order and raised limits."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations
from random import Random
from unittest.mock import patch
import importlib.util
import re
import shutil
import unittest

from isc_placement import check
from isc_placement.optimal import Bounder
from isc_placement import proof
from isc_placement.proof import (CORE, SEARCH, explanation, library, minimum, numbers, optimality, refutation, replay,
                                 unordered)
from isc_placement.refute import script
from test_moves import go
from test_optimal import plans
from test_options import extend, sample as fleet, walk
from test_policies import hosts, vm
from test_refute import lean

HAS_SOLVER = importlib.util.find_spec("ortools")
SWAP = dict(hosts=hosts(a=10, b=10, c=99), vms=dict(     # p and q could only trade places.
    p=vm(6, "a", ["b"]), q=vm(6, "b", ["a"]), r=vm(2, "c")))
DEAD_END = dict(hosts=hosts(a=5, b=7, c=5), vms=dict(
    p=vm(1, "c", ["b"]), q=vm(2, "c", ["b"]), r=vm(5, "b", ["c"]), s=vm(2, "b", ["a"])))
# Trading q and s takes two moves but has no order, so three moves are the fewest that do.
TRADE = (dict(hosts=hosts(a=7, b=7, c=4), vms=dict(
    p=vm(2, "c"), q=vm(5, "a"), r=vm(1, "b"), s=vm(4, "b"), n=vm(3, eligible=["a"]))),
    dict(assign=dict(n="a", p="a", q="b", r="b", s="c"), retired=[],
         steps=[go("p", "a"), go("s", "c"), go("q", "b"), go("n", "a")]))


def body(source):
    """Drop the library a proof starts with."""
    for names in ((*SEARCH, "Optimal"), (*SEARCH, "Fewest"), SEARCH, CORE):
        if source.startswith(library(*names)):
            return source[len(library(*names)):].replace("\nopen Placement\n", "")
    raise AssertionError("unknown library")


def together(*sources):
    """One Lean file with the library once."""
    lib = library(*SEARCH, "Optimal", "Fewest")
    return lib + "\nopen Placement\n" + "".join(
        f"namespace T{i}\n{body(x)}\nend T{i}\n" for i, x in enumerate(sources))


def forged(make, true, false):
    """The Lean source for one snapshot, but with the search results and score of another."""
    seen, names = [], ("script", "bound", "check")

    def spy(f):
        def call(*args, **kwargs):
            seen.append(f(*args, **kwargs))
            return seen[-1]
        return call
    with patch.multiple(proof, **{n: spy(getattr(proof, n)) for n in names}):
        make(true)
    results = iter(seen)
    with patch.multiple(proof, **{n: lambda *args, **kwargs: next(results) for n in names}):
        return make(false)


class Search(unittest.TestCase):
    def test_claims(self):
        """No false claim on random fleets with every option, and hardly any gap."""
        rng, seen = Random(31), {}

        def note(kind, found):
            hit, total = seen.get(kind, (0, 0))
            seen[kind] = hit+bool(found), total+1
        for _ in range(250):
            s = extend(rng, fleet(rng))
            soft = {k: s.pop(k) for k in ("soft_limits", "hard_limits") if k in s}
            good = list(plans(s))
            proof = refutation(s)
            self.assertFalse(proof and good, s)
            if not good:
                note("none", proof)
            if soft and good:
                self.assertIsNone(refutation(s | soft))
            if not good or s["pools"]:
                continue

            def direct(plan):
                a = {v: plan["assign"].get(v) for v in s["vms"]}
                movers = [v for v, h in plan["assign"].items() if h != s["vms"][v]["current"]]
                return any(walk(s, a, p, plan["retired"]) for p in permutations(movers))
            ordered = [score for score, plan in good if direct(plan)]
            proof = unordered(s)
            self.assertFalse(proof and ordered, s)
            if not ordered:
                note("order", proof)
        self.assertEqual(seen["none"][0], seen["none"][1])
        self.assertGreater(seen["none"][1], 100)
        self.assertEqual(seen.get("order", (0, 0))[0], seen.get("order", (0, 0))[1])

    def test_order(self):
        self.assertTrue(unordered(SWAP))
        self.assertIsNone(refutation(SWAP))
        self.assertIsNone(unordered(SWAP | dict(hosts=hosts(a=12, b=10, c=99))))
        # No plan exists here at all, so none has an order. An optional VM must not break the search.
        s = dict(hosts=hosts(a=4, b=4), max_moves=1, vms=dict(
            x=vm(3, "a"), y=vm(3, "a"), z=vm(2, "a"), n=vm(3, optional=True)))
        self.assertTrue(refutation(s))
        self.assertTrue(unordered(s))
        # p or q can go first, but not both, so r never can. No fixed set blocks itself.
        self.assertTrue(unordered(DEAD_END))
        with patch.object(Bounder, "leaf", return_value=None):
            self.assertIsNone(unordered(DEAD_END))

    def test_best_among_ordered(self):
        self.assertEqual(check(*TRADE)["moves"], 3)
        self.assertEqual(check(TRADE[0], dict(assign=dict(n="a", p="c", q="b", r="b", s="a"), retired=[]))["moves"], 2)
        self.assertEqual(optimality(*TRADE)[1:], (["unplaced", "cost", "peak"], True))
        loose = dict(assign=TRADE[1]["assign"], retired=[])
        self.assertEqual(optimality(TRADE[0], loose)[1:], (["unplaced"], False))

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_explain_raises_an_exceeded_limit(self):
        """a starts over its cap of 5. One raise of a is enough, though it has to cover the starting load too."""
        from isc_placement.solve import explain, propose, raised
        s = dict(hosts=hosts(a=5, b=1), existing_violations="no_worse",
                 vms=dict(x=vm(7, "a", ["a"]), n=vm(2)))
        r = explain(s)
        self.assertEqual((len(r["raise_limits"]), r["fewest"]), (1, True))
        s["vms"]["m"] = vm(2, eligible=["a"])
        r = explain(s)
        self.assertEqual(r["raise_limits"], [dict(limit="capacity", host="a", resource="ram", increase="6")])
        self.assertEqual(propose(raised(s, r["raise_limits"]))["status"], "feasible")
        # The same for a service cap that some host already exceeds.
        s = dict(hosts=hosts(a=9), service_caps=dict(web=1), existing_violations="no_worse", vms=dict(
            x=vm(1, "a", service="web"), y=vm(1, "a", service="web"), z=vm(1, service="web")))
        self.assertEqual(explain(s)["raise_limits"], [dict(limit="service_cap", service="web", increase=2)])

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_fewest(self):
        from isc_placement.solve import explain
        rng, counts = Random(32), {}
        for _ in range(150):
            s = extend(rng, fleet(rng))
            s.pop("soft_limits", None), s.pop("hard_limits", None)
            if "proportional" in str(s["pools"]):       # explain refuses these
                continue
            r = explain(s, 10)
            n = len(r.get("raise_limits", ()))
            if not n:
                continue
            self.assertTrue(r["fewest"])
            self.assertTrue(explanation(s, r)[1], s)
            self.assertIsNone(minimum(s, n+1, seconds=2), s)
            counts[n] = counts.get(n, 0)+1
        self.assertTrue(counts.get(1) and counts.get(2) and counts.get(3), counts)

    def test_both(self):
        """Pools that have to fit under both ways of sharing."""
        rng, seen = Random(35), Counter()
        while seen["best"] < 400:
            s = extend(rng, fleet(rng))
            for pool in s["pools"].values():
                pool["redistribute"] = ["equal", "proportional"]
            if not s["pools"]:
                continue
            for k in ("soft_limits", "hard_limits"):
                s.pop(k, None)
            good = sorted(plans(s), key=lambda x: x[0])
            source = refutation(s)
            self.assertEqual(source is None, bool(good), s)
            if good:
                source, proved, _ = optimality(s, good[0][1])
                self.assertEqual(proved, ["unplaced", "cost", "peak"], s)
                other, plan = rng.choice(good)
                same = next((i for i in range(3) if other[i] != good[0][0][i]), 3)
                self.assertLessEqual(len(optimality(s, plan)[1]), same, s)
                seen["best"] += 1
            seen["joint"] += ",some ⟨[" in source
        self.assertGreater(seen["joint"], 0)


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Kernel(unittest.TestCase):
    def verify(self, good, altered):
        """Lean accepts every source. It rejects every altered one, given as source or as (index, old text, new text)."""
        text = []
        for row in altered:
            if type(row) is str:
                text.append(body(row))
                continue
            i, old, new = row
            source = body(good[i])
            self.assertEqual(source.count(old), 1, (i, old, source))
            text.append(source.replace(old, new))
        source = library(*SEARCH, "Optimal", "Fewest") + "\nopen Placement\n"
        ends = []
        for i, x in enumerate(text):
            source += f"namespace T{i}\n{x}\nend T{i}\n"
            ends.append(source.count("\n"))
        with ThreadPoolExecutor(2) as pool:
            accepted, run = pool.map(lean, [together(*good), source])
        self.assertEqual(accepted.returncode, 0, accepted.stdout+accepted.stderr)
        self.assertNotIn("sorryAx", accepted.stdout)
        self.assertNotEqual(run.returncode, 0)
        lines = map(int, re.findall(r"\.lean:(\d+):\d+: error", run.stdout))
        failed = {next(i for i, end in enumerate(ends) if line <= end) for line in lines}
        self.assertEqual(failed, set(range(len(text))))     # Each one fails, not only the first.

    def test_steps(self):
        soft = dict(hosts=hosts(s=100, t=100, d=100), soft_limits=dict(d=dict(ram=60)), departure_credit=dict(ram="0.75"),
                    max_moves_by_service=dict(web=2), vms=dict(
                        here=vm(45, "d"), a=vm(20, "s", service="web"), b=vm(10, "s"), rest=vm(60, "s"),
                        c=vm(10, "t", service="web"), other=vm(69, "t")))
        at = dict(here="d", a="d", b="s", rest="s", c="d", other="t")
        def steps(s):
            return replay(s, dict(assign=at, retired=[], steps=[go("a", "d"), go("c", "d")]))
        good = steps(soft)
        half = dict(hosts=hosts(a=10, b=14), departure_credit=dict(ram="0.5"),
                    vms=dict(x=vm(8, "a"), y=vm(6, "b", ["b"]), n=vm(6, eligible=["a"])))

        def trade(s):
            return replay(s, dict(assign=dict(x="b", y="b", n="a"), retired=[]))
        tight = trade(half)
        pool = dict(hosts=hosts(a=8, b=6, c=7), pools=dict(web=dict(remove=1, redistribute=["equal", "proportional"])),
                    vms=dict(x=vm(6, "a", service="web"), y=vm(3, "b", service="web"), z=vm(3, "c", service="web")))
        plan = dict(assign=dict(x="a", y="b"), removed=["z"], retired=[])
        shares = replay(pool, plan)
        self.assertIn("verifiedProportional", shares)
        self.assertEqual(check(pool, plan)["peak_by_split"], dict(equal="1", proportional="1"))
        cool = dict(hosts=hosts(s=100, d=100), soft_limits=dict(d=dict(ram=60)),
                    vms=dict(here=vm(45, "d"), a=vm(15, "s")))

        def fill(s):
            return replay(s, dict(assign=dict(here="d", a="d"), retired=[], steps=[go("a", "d")]))
        full = fill(cool)
        self.verify([good, tight, shares, full], [
            forged(steps, soft, soft | dict(max_moves_by_service=dict(web=1))),
            forged(fill, cool, cool | dict(soft_limits=dict(d=dict(ram=59)))),      # just met from a cooler host
            forged(steps, soft, soft | dict(hard_limits=dict(d=dict(ram=65)))),     # just met
            forged(trade, half, half | dict(hosts=hosts(a="9.5", b=14))),           # half credit
            (2, "[.equal,.proportional]⟩]", "[.equal]⟩]"),
            (1, "⟨1,0,20,", "⟨1,0,24,")])           # a wrong translation of the snapshot

    def test_proofs(self):
        caps = dict(hosts=hosts(a=9, b=9), max_moves_by_service=dict(web=1), vms=dict(
            x=vm(1, "a", ["b"], service="web"), y=vm(1, "a", ["b"], service="web")))
        kept = dict(hosts=hosts(a=9, b=20), departure_credit=dict(ram="0.5"),
                    vms=dict(x=vm(8, "a"), n=vm(6, eligible=["a"])))
        self.assertEqual(script(numbers(caps))[-1], ".stop (.group 1 1)")
        self.verify([refutation(caps), refutation(kept), unordered(SWAP), unordered(DEAD_END), optimality(*TRADE)[0]], [
            forged(refutation, caps, caps | dict(max_moves_by_service=dict(web=2))),
            forged(refutation, kept, kept | dict(hosts=hosts(a=10, b=20))),
            forged(unordered, SWAP, SWAP | dict(hosts=hosts(a=12, b=10, c=99))),
            forged(unordered, DEAD_END, DEAD_END | dict(hosts=hosts(a=5, b=8, c=5))),
            (4, "Cheapest weights 0 3 true", "Cheapest weights 0 3 false"),
            (0, "⟨1,0,9,", "⟨1,0,0,")])             # a wrong translation of the snapshot

    def test_domains(self):
        racks = dict(domains=dict(rack=dict(a="r1", b="r1", c="r2", d="r2")), domain_caps=dict(rack=dict(web=1)))
        big, web = hosts(a=9, b=9, c=9, d=9), dict(service="web")
        many = racks | dict(hosts=big, vms={v: vm(1, **web) for v in "xyz"})
        # r1 starts over its cap, so n cannot enter, and r2 has no room.
        over = racks | dict(hosts=hosts(a=9, b=9, c=1, d=1), existing_violations="no_worse",
                            vms=dict(x=vm(1, "a", **web), y=vm(1, "b", **web), n=vm(2, **web)))
        trade = racks | dict(hosts=big, vms=dict(x=vm(1, "a", ["c"], **web), y=vm(1, "c", ["b"], **web)))
        # One of each service has to change racks. The prices of the racks add up to that.
        apart = racks | dict(hosts=big, domain_caps=dict(rack={f"s{i}": 1 for i in range(8)}), vms={
            f"{v}{i}": vm(1, h, service=f"s{i}") for i in range(8) for v, h in (("x", "a"), ("y", "b"))})
        plan = dict(assign={v: "ab"[v[0] == "y"] if int(v[1]) % 2 == (v[0] == "y") else "cd"[v[0] == "y"]
                            for v in apart["vms"]}, retired=[])
        self.assertEqual(check(apart, plan)["moves"], 8)
        self.assertEqual(script(numbers(many)), [".stop (.spread 0 [0,1])"])
        self.assertIn(".stop (.entry 0 0)", script(numbers(over)))
        self.assertTrue(unordered(trade))
        self.assertIsNone(refutation(trade))
        best, proved, _ = optimality(apart, plan)
        self.assertEqual(proved, ["unplaced", "cost", "peak"])
        self.assertLess(len(best)-len(library(*SEARCH, "Optimal")), 20_000)
        steps = [dict(swap=["x", "y"])]

        def swap(s):
            return replay(s, dict(assign=dict(x="c", y="a"), retired=[], steps=steps))
        swapped = trade | dict(vms=dict(x=vm(1, "a", **web), y=vm(1, "c", **web)))

        def move(s):
            return replay(s, dict(assign=dict(x="d", y="c"), retired=[], steps=[go("x", "d")]))
        two = swapped | dict(domain_caps=dict(rack=dict(web=2)))
        self.verify([refutation(many), refutation(over), unordered(trade), best, swap(swapped), move(two)], [
            forged(refutation, many, many | dict(domain_caps=dict(rack=dict(web=2)))),
            forged(refutation, over, over | dict(domain_caps=dict(rack=dict(web=3)))),
            forged(unordered, trade, trade | dict(domain_caps=dict(rack=dict(web=2)))),
            forged(move, two, swapped),
            (0, "[[[1,2],[3,4]]]", "[[[1],[2,3,4]]]"),        # a wrong translation of the snapshot
            (3, "Cheapest weights 0 8 false", "Cheapest weights 0 9 false")])

    def test_choices(self):
        """Proportional shares that need one proof per choice of removed VMs."""
        web = dict(web=dict(remove=1, redistribute="proportional"))
        s = dict(hosts=hosts(a=10, b=7), pools=web, vms=dict(
            x=vm("4.5", "a", service="web"), y=vm(3, "b", service="web"), z=vm(2, "b", service="web"), n=vm("2.5", "a")))
        plan = dict(assign=dict(x="a", y="b", n="a"), removed=["z"], retired=[])
        self.assertEqual(check(s, plan)["peak"], "41/50")
        source, proved, _ = optimality(s, plan)
        self.assertEqual(proved, ["unplaced", "cost", "peak"])
        tight = s | dict(hosts=hosts(a=6, b=5))
        # Someone has to stay who carries load, so x cannot go.
        zero = dict(hosts=hosts(a=4), pools=web, vms=dict(x=vm(5, "a", service="web"), y=vm(0, "a", service="web")))
        none, idle = refutation(tight), refutation(zero)
        self.assertIn("[view0,view1,view2]", none)
        self.assertIn("[view0]", idle)
        self.verify([source, none, idle], [
            (0, " 41 50 false :=", " 42 50 false :="),
            forged(refutation, tight, tight | dict(hosts=hosts(a=6, b=9))),
            (1, "[view0,view1,view2]", "[view0,view1]"),
            (2, "[⟨0,1⟩]", "[⟨1,1⟩]")])

    def test_joint(self):
        """Conflicts that need equal and proportional shares at once."""
        web = dict(web=dict(remove=1, redistribute=["equal", "proportional"]))
        rest = dict(offline=[], retire=0, existing_violations="forbid", max_moves=4, service_caps={}, apart=[],
                    pools=web, departure_credit={}, forbidden_assignments=[], max_moves_by_service={},
                    objective=dict(peak_resources=["ram"], peak_over="all_hosts"))
        none = rest | dict(hosts=hosts(a=6, b=8), vms=dict(
            x=vm(6, "a", service="web"), y=vm(4, "a", service="web"), z=vm(2, "b", service="web"), n=vm(2)))
        for x in none["vms"].values():
            x["eligible"] = ["a", "b"]
        best = rest | dict(
            hosts=dict(h0=dict(cpu=5, ram=4), h1=dict(cpu=6, ram="6.5"), h2=dict(cpu=1, ram="6.5")),
            vms={v: dict(service="web", current="h1", eligible=to, move_cost=cost, demand=dict(cpu=cpu, ram=ram))
                 for v, cpu, ram, cost, to in (("v0", 0, 4, 0, ["h0", "h1", "h2"]), ("v1", 4, 2, 0, ["h0", "h1", "h2"]),
                                               ("v2", 2, 1, 1, ["h0", "h1"]))},
            apart=[["v0", "v1"]], retire=1, existing_violations="no_worse", max_moves=3)
        # Under proportional shares v1 keeps its load, so h2 changes under equal shares alone if v1 stays.
        some = rest | dict(
            hosts=dict(h0=dict(cpu=3, ram="6.5"), h1=dict(cpu=2, ram="6.5"), h2=dict(cpu=7, ram="6.5")),
            vms={v: dict(service="web", current=at, eligible=["h0", "h1", "h2"], move_cost=cost,
                         demand=dict(cpu=cpu, ram=ram))
                 for v, cpu, ram, cost, at in (("v0", 4, 4, 0, "h2"), ("v1", 0, 2, 1, "h2"), ("v2", 3, 0, 3, "h0"),
                                               ("v3", 0, 1, 1, None))},
            apart=[["v0", "v1"]], max_moves=2, forbidden_assignments=[dict(v1="h1")],
            objective=dict(peak_resources=["ram"], peak_over="changed_hosts"))
        for s in none, best, some:      # Neither way alone rules everything out.
            with patch.object(proof.Views, "search", lambda self, prove, seconds, joint=True, old=proof.Views.search:
                              old(self, prove, seconds, False)):
                if s is none:
                    self.assertIsNone(refutation(s))
                else:
                    plan = min(plans(s), key=lambda x: x[0])[1]
                    self.assertNotIn("peak", optimality(s, plan)[1])
        good = [refutation(none)]
        for s in best, some:
            source, proved, _ = optimality(s, min(plans(s), key=lambda x: x[0])[1])
            self.assertEqual(proved, ["unplaced", "cost", "peak"])
            good.append(source)
        for source in good:
            self.assertIn(",some ⟨[", source)
        room = none | dict(hosts=hosts(a=6, b=10))
        check(room, dict(assign=dict(x="b", y="a", n="b"), removed=["z"], retired=[]))
        self.verify(good, [
            forged(refutation, none, room),
            re.sub(r",some ⟨.*⟩⟩$", ",none⟩", good[0], flags=re.M),    # The searched case has loads that the view lacks.
            good[0].replace("[.equal,.proportional]", "[.equal]"),         # The pool shares in one way, but the view has two.
            (1, " 14 13 false :=", " 15 13 false :=")])

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_fewest(self):
        from isc_placement.solve import explain
        s = dict(hosts=hosts(a=5, b=5), max_moves=0, vms=dict(
            x=vm(4, "a", ["b"]), y=vm(3, eligible=["b"]), z=vm(6, eligible=["a"])))
        r = explain(s)
        self.assertEqual(len(r["raise_limits"]), 3)
        source, proved = explanation(s, r)
        self.assertTrue(proved)
        self.verify([source], [(0, "fleet.Fewest 3", "fleet.Fewest 4")])

    def test_random(self):
        rng, sources = Random(33), []
        while len(sources) < 40:
            s = extend(rng, fleet(rng))
            soft = {k: s.pop(k) for k in ("soft_limits", "hard_limits") if k in s}
            good = list(plans(s))
            if not good:
                sources.append(refutation(s))
                continue
            if soft and not s["pools"]:
                s |= soft
                for _, plan in good:
                    a = {v: plan["assign"].get(v) for v in s["vms"]}
                    movers = [v for v, h in plan["assign"].items() if h != s["vms"][v]["current"]]
                    steps = next((p for p in permutations(movers) if walk(s, a, p, plan["retired"])), None)
                    if steps:
                        plan["steps"] = [go(v, a[v]) for v in steps]
                        break
                else:
                    continue
            else:
                plan = min(good, key=lambda x: x[0])[1]
            sources.append(optimality(s, plan, seconds=5)[0])
        run = lean(together(*filter(None, sources)))
        self.assertEqual(run.returncode, 0, run.stdout+run.stderr)
        self.assertNotIn("sorryAx", run.stdout)


if __name__ == "__main__":
    unittest.main()
