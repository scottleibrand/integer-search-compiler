"""Temporary stops: the fewest extra moves against every walk, and Lean replay."""
from collections import Counter
from heapq import heappop, heappush
import importlib.util
from itertools import product
from random import Random
import re
import shutil
import unittest

from isc_placement import Model, State, check, order
from isc_placement.detours import detour
from isc_placement.nights import nightly
from isc_placement.proof import SEARCH, detour_replay, library
from test_moves import go
from test_nights import brute as brute_nights
from test_policies import hosts, vm
from test_refute import lean

# x and y have to trade places, and c has room for either.
TRADE = dict(hosts=hosts(a=10, b=10, c=6), vms=dict(x=vm(6, "a", ["b", "c"]), y=vm(5, "b", ["a", "c"]), z=vm(4, "a", ["a"])))
TRADED = dict(assign=dict(x="b", y="a", z="a"), retired=[])


def fleet(rng):
    names = "abcd"[:rng.randint(3, 4)]
    vms = {f"v{i}": dict(service=rng.choice("st"), move_cost=rng.randint(0, 2),
                         demand=dict(cpu=rng.randint(1, 5), ram=rng.randint(0, 4))) for i in range(rng.randint(3, 5))}
    s = dict(hosts={h: dict(cpu=rng.randint(4, 9), ram=rng.randint(4, 9)) for h in names}, vms=vms,
             existing_violations=rng.choice(["forbid", "no_worse"]))
    if rng.random() < .4:
        s["service_caps"] = dict(s=rng.randint(1, 2))
    if rng.random() < .3:
        s["apart"] = [rng.sample(sorted(vms), 2)]
    if rng.random() < .2:
        s["departure_credit"] = dict(cpu="0.5")
    if rng.random() < .25:
        s |= dict(domains=dict(rack={h: rng.choice("pq") for h in names}), domain_caps=dict(rack=dict(t=rng.randint(1, 2))))
    if rng.random() < .15:
        s["soft_limits"] = {h: dict(cpu=rng.randint(2, 4)) for h in names if rng.random() < .6}
    if rng.random() < .2:
        s["max_moves_by_service"] = dict(s=rng.randint(1, 3))
    for row in vms.values():
        if rng.random() < .12:
            row["eligible"] = rng.sample(names, 2)
        row["current"] = rng.choice(row.get("eligible", names))
    if rng.random() < .1:
        s["offline"] = ["a"]
    if rng.random() < .1:
        s["arrival_limits"] = {h: dict(cpu=rng.randint(3, 8)) for h in names if rng.random() < .7}
    if rng.random() < .4:
        s["end_limits"] = {h: dict(cpu=rng.randint(3, 8)) for h in names if rng.random() < .7}
    return s


def pressed(rng):
    """Small full fleets in which two VMs have to change places. Either could stop on c, but not end there."""
    while True:
        size = {f"v{i}": rng.randint(2, 5) for i in range(rng.randint(3, 4))}
        at = {v: rng.choice("ab" if v in ("v0", "v1") else "abc") for v in size}
        used = {h: sum(x for v, x in size.items() if at[v] == h) for h in "abc"}
        if at["v0"] == at["v1"]:
            continue
        yield dict(hosts=hosts(**{h: x+rng.randint(0, 1+4*(h == "c")) if x else rng.randint(3, 6) for h, x in used.items()}),
                   vms={v: vm(x, at[v]) | dict(move_cost=rng.randint(1, 2)) for v, x in size.items()},
                   forbidden_assignments=[{v: h} for v in ("v0", "v1") for h in (at[v], "c")])


def layouts(s):
    m = Model(s)
    for hs in product(*(m.allowed[v] for v in m.vms)):
        plan = dict(assign=dict(zip(m.vms, hs)), retired=[])
        try:
            check(s, plan)
        except ValueError:
            continue
        yield plan


def fewest(s, plan, most):
    """The fewest extra moves over every walk in which a VM stops at most once on the way."""
    m, a = Model(s), plan["assign"]
    vs = sorted(a)
    direct = sum(m.current[v] != a[v] for v in vs)
    heap = [(0, 0, tuple((m.current[v],) for v in vs))]
    seen, tick = {heap[0][2]}, 0
    while heap:
        moves, _, paths = heappop(heap)
        state = State(m, plan["retired"])
        for v, path in zip(vs, paths):      # Loads depend on the paths, not on their order.
            for h in path[1:]:
                state.put(v, h)
        if all(path[-1] == a[v] for v, path in zip(vs, paths)) and not any(
                state.load[h][r] > int(x) for h, row in s.get("end_limits", {}).items() if h in m.hosts
                for r, x in row.items()):
            return moves-direct
        for i, (v, path) in enumerate(zip(vs, paths)):
            for h in m.hosts:
                if h == path[-1] or len(path) == 3 or len(path) == 2 and (path[-1] == a[v] or h != a[v]):
                    continue
                more = (*paths[:i], (*path, h), *paths[i+1:])
                by = Counter(m.service[u] for u, row in zip(vs, more) for _ in row[1:])
                if more in seen or moves+1 > direct+most or any(by[k] > n for k, n in m.move_caps.items()):
                    continue
                if state.problem(v, h) is None:
                    seen.add(more)
                    tick += 1
                    heappush(heap, (moves+1, tick, more))
    return None


def tangled(rng):
    """Layouts without a direct order."""
    while True:
        s = fleet(rng)
        m = Model(s)
        for _ in range(12 if all(m.allowed.values()) else 0):
            plan = dict(assign={v: rng.choice(m.allowed[v]) for v in m.vms}, retired=[])
            try:
                check(s, plan)
            except ValueError:
                continue
            if order(s, plan) is None:
                yield s, plan
            break


class Detours(unittest.TestCase):
    def test_enumeration(self):
        seen = Counter()
        for (s, plan), _ in zip(tangled(Random(51)), range(150)):
            r = detour(s, plan, 3, 20)
            self.assertEqual(r and r["extra_moves"], fewest(s, plan, 3), (s, plan))
            seen[r and r["extra_moves"]] += 1
            if r:
                self.assertTrue(r["fewest"])
                self.assertEqual(len({x["vm"] for x in r["temporary"]}), len(r["temporary"]))
        self.assertTrue(all(seen[k] for k in (None, 1, 2, 3)), seen)

    def test_trade(self):
        r = detour(TRADE, TRADED)
        self.assertEqual((r["extra_moves"], r["fewest"], len(r["temporary"])), (1, True, 1))
        stop = r["temporary"][0]
        self.assertEqual(r["steps"][stop["arrives"]-1], go(stop["vm"], "c"))
        self.assertEqual(r["steps"][stop["leaves"]-1], go(stop["vm"], TRADED["assign"][stop["vm"]]))
        self.assertEqual(detour(TRADE | dict(vms=TRADE["vms"] | dict(y=vm(5, "b"))),
                                dict(assign=dict(x="c", y="b", z="a"), retired=[]))["temporary"], [])
        self.assertIsNone(detour(TRADE, TRADED, 0))
        # Every limit counts on the way: moves, room, and hosts that a VM may not use.
        self.assertIsNone(detour(TRADE | dict(max_moves=2), TRADED))
        self.assertIsNone(detour(TRADE | dict(hosts=hosts(a=10, b=10, c=4)), TRADED))
        only = {v: row | dict(eligible=["a", "b"]) for v, row in TRADE["vms"].items()}
        self.assertIsNone(detour(TRADE | dict(vms=only), TRADED))
        with self.assertRaises(ValueError):
            detour(TRADE, TRADED, -1)

    def test_vm_that_stays(self):
        """The room that p and q need is taken by a VM that has to step aside and come back."""
        s = dict(hosts=hosts(a=6, b=6, c=5, d=3), vms=dict(
            p=vm(5, "a", ["a", "b", "c"]), q=vm(5, "b", ["a", "b", "c"]), r=vm(3, "c", ["c", "d"])))
        plan = dict(assign=dict(p="b", q="a", r="c"), retired=[])
        r = detour(s, plan, 3)
        self.assertEqual((r["extra_moves"], r["fewest"]), (3, True))
        self.assertIn(dict(vm="r", host="d"), [dict(vm=x["vm"], host=x["host"]) for x in r["temporary"]])
        self.assertIsNone(detour(s, plan, 2))

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_propose(self):
        from isc_placement.solve import propose
        # n needs the trade. x may pass through c, but not end there.
        s = TRADE | dict(forbidden_assignments=[dict(x="c")], vms=dict(
            x=vm(6, "a"), y=vm(5, "b", ["a", "b"]), z=vm(4, "a", ["a"]), n=vm(1, eligible=["a"], optional=True)))
        plain = propose(s, 5, executable=True)
        r = propose(s, 5, extra_moves=1)
        self.assertEqual(plain["status"], "feasible")
        self.assertEqual((plain["receipt"]["unplaced"], r["receipt"]["unplaced"]), (["n"], []))
        self.assertIn("fits_without_order", plain)
        self.assertNotIn("fits_without_order", r)
        self.assertEqual((r["extra_moves"], r["fewest_extra_moves"], len(r["temporary"])), (1, True, 1))
        self.assertFalse(r["proven_optimal"])
        self.assertEqual([row["name"] for row in r["objectives"] if row["proven"]], ["unplaced"])       # None is left out, and that cannot be beaten.

    @unittest.skipUnless(importlib.util.find_spec("ortools"), "requires solve extra")
    def test_propose_random(self):
        """As cheap as any plan with at most two extra moves, and never worse than one without stops."""
        from isc_placement.solve import propose
        rng, seen = Random(52), Counter()
        for s in pressed(rng):
            if seen["used"] == 100:
                break
            ways = [(plan, detour(s, plan, 2, 20)) for plan in layouts(s)]
            costs = [check(s, plan | dict(steps=r["steps"]))["sequence_cost"] for plan, r in ways if r]
            direct = [check(s, plan)["cost"] for plan, r in ways if r and not r["extra_moves"]]
            if not costs or direct and min(costs) == min(direct):
                continue
            r = propose(s, 5, extra_moves=2)
            seen["all"] += 1
            if r["status"] != "feasible":
                continue
            cost = check(s, r["plan"])["sequence_cost"]
            self.assertLessEqual(cost, min(direct, default=cost))
            seen["used"] += "temporary" in r
            seen["best"] += cost == min(costs)
        self.assertEqual(seen["best"], seen["all"])

    def test_nights(self):
        """Nights try every order that keeps each VM's own steps in order."""
        rng, seen = Random(53), Counter()
        for s, plan in tangled(rng):
            r = detour(s, plan, 2, 20)
            if not r or len(r["steps"]) > 6:
                continue
            spec = dict(minutes=16, window=rng.choice([16, 32, 48]))
            whole = plan | dict(steps=r["steps"])
            want, got = brute_nights(s, whole, spec, r["steps"]), nightly(s, whole, spec)
            self.assertTrue(got["fewest"])
            self.assertEqual((sum(not x["stop"] for x in got["nights"]), len(got["nights"])), want)
            seen["all"] += 1
            if seen["all"] == 40:
                break


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Kernel(unittest.TestCase):
    def verdicts(self, sources):
        start = library(*SEARCH, "Optimal", "Detour")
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
        self.assertNotIn("sorry", run.stdout)
        return failed

    def test_fewest_moves(self):
        sources = []
        for s, plan in tangled(Random(54)):
            r = detour(s, plan, 1, 20)
            if r and "soft_limits" not in s:
                source, proved = detour_replay(s, plan | dict(steps=r["steps"]))
                # The proof does not use arrival limits, so a case that hinges on one has none.
                self.assertTrue(proved or "arrival_limits" in s)
                sources.append(source)
            if len(sources) == 20:
                break
        self.assertEqual(self.verdicts(sources), set())

    def test_altered(self):
        source, proved = detour_replay(TRADE, TRADED | dict(steps=detour(TRADE, TRADED)["steps"]))
        self.assertTrue(proved)
        self.assertEqual(self.verdicts([source]), set())
        found = re.search(r"Snapshot\.longer \[1\] idle (\S+) (\S+) ", source)
        facts, block = found.groups()
        bad = []
        for old, new in ((f"idle {facts} {block} ", f"idle {facts} [0] "),              # x alone could wait for y
                         (f"idle {facts} {block} ", f"idle [] {block} "),               # nothing known
                         (f"idle {facts} {block} ", f"idle {facts.replace('(0,2)', '(0,3)')} {block} "),    # not in the plan
                         ("fleet.Longer final [] 2", "fleet.Longer final [] 3")):
            self.assertEqual(source.count(old), 1, old)
            bad.append(source.replace(old, new))
        self.assertEqual(self.verdicts(bad), set(range(len(bad))))
        # With more room on b, x can go first.
        plan = TRADED | dict(steps=[go("x", "c"), go("y", "a"), go("x", "b")])
        roomy = TRADE | dict(hosts=hosts(a=10, b=11, c=6))
        self.assertFalse(detour_replay(roomy, plan)[1])


if __name__ == "__main__":
    unittest.main()
