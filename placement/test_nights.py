"""Nightly batches: the search against every order and every cut, and Lean replay."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from random import Random
import re
import shutil
import unittest

from isc_placement import Model, State, check
from isc_placement.nights import Progress, Spec, check_nights, nightly
from isc_placement.proof import CORE, library, nights_replay
from test_moves import go
from test_options import extend, sample
from test_policies import hosts, vm
from test_refute import lean

# n needs x to leave a first, which makes b hotter than any host was.
ROOM = dict(hosts=hosts(a=10, b=10), vms=dict(x=vm(6, "a"), y=vm(3, "b"), n=vm(8, eligible=["a"])))
ROOMY = dict(assign=dict(x="b", y="b", n="a"), retired=[])
# Three VMs have to leave c. Each night with a departure is worth it.
DRAIN = dict(hosts=hosts(a=10, b=10, c=10), offline=["c"], vms=dict(x=vm(2, "c"), y=vm(2, "c"), z=vm(2, "c")))
DRAINED = dict(assign=dict(x="a", y="b", z="a"), retired=[])

TRADE = (dict(hosts=hosts(a=10, b=9, c=2), vms=dict(x=vm(7, "a"), y=vm(8, "b"), z=vm(1, "a"))),
         dict(assign=dict(x="b", y="a", z="a"), retired=[],
              steps=[go("z", "c"), dict(swap=["x", "y"]), go("z", "a")]), dict(minutes=10, window=20, arrivals_per_host=1))


def brute(s, plan, spec, steps):
    """The fewest (nights that need another, nights) over every order and every way to cut it."""
    m = Model(s)
    limits, progress, best, n = Spec(m, spec), Progress(m), None, len(steps)
    for row in permutations(steps):
        try:
            check(s, dict(assign=plan["assign"], retired=plan["retired"], steps=list(row)))
        except ValueError:
            continue
        state = State(m, plan["retired"])
        scores, bad = [progress(state)], [False]
        for step in row:
            state.put(step["vm"], step["to"])
            scores.append(progress(state))
            bad.append(progress.excluded(state.at) or any(
                state.load[h][r] > max(Fraction(x), m.start[h][r]) for h, limit in s.get("end_limits", {}).items()
                if h in m.hosts for r, x in limit.items()))
        reach = {(0, 0): 0}     # (steps done, steps at the last stop) -> nights that need another
        for night, window in enumerate(limits.windows or [limits.each]*2*n):
            after = {}
            for (i, last), joins in reach.items():
                used, landed = Fraction(0), Counter()
                for end in range(i, n+1):
                    if end > i:
                        used += limits.minutes[row[end-1]["vm"]]
                        landed[row[end-1]["to"]] += 1
                        if used > window or any(k > limits.most.get(h, k) for h, k in landed.items()):
                            break
                    if end == n:
                        best = min(best or (joins, night+1), (joins, night+1))
                        continue
                    good = scores[end] < scores[last] and not bad[end]
                    k = end, end if good else last
                    after[k] = min(after.get(k, n), joins+(end > i and not good))
            reach = after
    return best


def cases(rng):
    """Random plans that some order can reach, with the time their moves take."""
    while True:
        s = extend(rng, sample(rng)) | dict(pools={})
        if rng.random() < .5:
            s.pop("soft_limits", None), s.pop("hard_limits", None)
        m = Model(s)
        retired = rng.sample(m.hosts, m.retire)
        state, steps = State(m, retired), []
        for v in rng.sample(m.vms, len(m.vms)):
            free = [h for h in m.hosts if h != state.at.get(v) and state.problem(v, h) is None]
            if free and rng.random() < .9:
                steps.append(go(v, rng.choice(free)))
                state.put(v, steps[-1]["to"])
        plan = dict(assign=dict(state.at), retired=retired)
        try:
            check(s, plan | dict(steps=steps))
        except ValueError:
            continue
        if not 0 < len(steps) < 6:
            continue
        spec = dict(minutes=rng.randint(1, 4), minutes_by_vm={v: rng.randint(0, 5) for v in m.vms if rng.random() < .3},
                    window=rng.randint(3, 9) if rng.random() < .6 else [rng.randint(0, 9) for _ in range(rng.randint(1, 5))])
        if rng.random() < .4:
            spec["arrivals_per_host"] = rng.choice([1, 2, {rng.choice(m.hosts): 1}])
        yield s, plan | dict(steps=steps) if rng.random() < .5 else plan, spec, steps


class Nights(unittest.TestCase):
    def refuse(self, why, f, *args):
        with self.assertRaisesRegex(ValueError, why):
            f(*args)

    def test_enumeration(self):
        rng, seen = Random(41), Counter()
        for (s, plan, spec, steps), _ in zip(cases(rng), range(3000)):
            want, r = brute(s, plan, spec, steps), nightly(s, plan, spec)
            got = None
            if r["status"] == "feasible":
                got = sum(not x["stop"] and bool(x["steps"]) for x in r["nights"]), len(r["nights"])
                self.assertTrue(r["fewest"])
                seen["idle"] += any(not x["steps"] for x in r["nights"])
                seen["join"] += got[0] > 0
                seen["many"] += got[1] > 2
            self.assertEqual(got, want, (s, plan, spec))
            seen["none"] += want is None
        self.assertTrue(all(seen[k] > 5 for k in ("idle", "join", "many", "none")), seen)

    def test_together(self):
        r = nightly(ROOM, ROOMY, dict(minutes=16, minutes_by_vm=dict(n=16), window=16))
        self.assertEqual([x["steps"] for x in r["nights"]], [[go("x", "b")], [go("n", "a")]])
        self.assertEqual(r["together"], [[1, 2]])
        self.assertEqual([x["stop"] for x in r["nights"]], [False, True])
        self.assertEqual(r["nights"][1]["improves"], "unplaced")
        # Placing a new VM takes no time unless told.
        r = nightly(ROOM, ROOMY, dict(minutes=16, window=16))
        self.assertEqual((len(r["nights"]), r["together"]), (1, []))

    def test_time_and_arrivals(self):
        r = nightly(DRAIN, DRAINED, dict(minutes=16, window=40))
        self.assertEqual([len(x["steps"]) for x in r["nights"]], [2, 1])
        self.assertEqual([x["improves"] for x in r["nights"]], ["must_leave"]*2)
        self.assertEqual(r["together"], [])
        r = nightly(DRAIN, DRAINED, dict(minutes=16, window=480, arrivals_per_host=1))
        self.assertEqual(len(r["nights"]), 2)
        self.assertEqual(len(nightly(DRAIN, DRAINED, dict(minutes=16, window=480, arrivals_per_host=dict(b=1)))["nights"]), 1)
        # A weekend in the middle, and a night that is too short for anything.
        r = nightly(DRAIN, DRAINED, dict(minutes="16.5", window=[10, 17, 480]))
        self.assertEqual([len(x["steps"]) for x in r["nights"]], [0, 1, 2])
        r = nightly(DRAIN, DRAINED, dict(minutes=16, window=[16, 16]))
        self.assertEqual((r["status"], r["fewest"]), ("infeasible_unverified", False))

    def test_given_order(self):
        """Swaps and detours keep the order they came in."""
        steps = TRADE[1]["steps"]
        r = nightly(*TRADE)
        self.assertEqual([x for row in r["nights"] for x in row["steps"]], steps)
        self.assertEqual([x["minutes"] for x in r["nights"]], ["10", "20", "10"])
        self.assertFalse(r["fewest"])

    def test_check(self):
        spec = dict(minutes=16, window=40)
        nights = [dict(steps=[go("x", "a"), go("y", "b")], stop=True), dict(steps=[go("z", "a")], stop=True)]
        check_nights(DRAIN, DRAINED, spec, nights)
        self.refuse("32 of 20 minutes", check_nights, DRAIN, DRAINED, spec | dict(window=20), nights)
        self.refuse("no window", check_nights, DRAIN, DRAINED, spec | dict(window=[40]), nights)
        self.refuse("steps do not reach", check_nights, DRAIN, DRAINED, spec, nights[:1])
        self.refuse("last night ends", check_nights, DRAIN, DRAINED, spec, [nights[0], nights[1] | dict(stop=False)])
        self.refuse("arrivals at a", check_nights, DRAIN, DRAINED, spec | dict(window=48, arrivals_per_host=1),
                    [dict(steps=nights[0]["steps"]+nights[1]["steps"], stop=True)])
        self.refuse("no better", check_nights, ROOM, ROOMY, dict(minutes=1, window=1),
                    [dict(steps=[go("x", "b")], stop=True), dict(steps=[go("n", "a")], stop=True)])
        # A night may pass through a forbidden combination, but not end in one.
        s = DRAIN | dict(forbidden_assignments=[dict(x="a", y="c")])
        self.refuse("forbidden assignment", check_nights, s, DRAINED, spec,
                    [dict(steps=[go("x", "a")], stop=True), dict(steps=[go("y", "b"), go("z", "a")], stop=True)])
        self.assertEqual(nightly(s, DRAINED, dict(minutes=1, window=1))["together"], [])
        for bad in (dict(window=1), dict(minutes=1), dict(minutes=-1, window=1), dict(minutes=1, window=1, more=1),
                    dict(minutes=1, window=1, minutes_by_vm=dict(q=1)), dict(minutes=1, window=1, arrivals_per_host="1")):
            self.refuse("", nightly, DRAIN, DRAINED, bad)


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class Kernel(unittest.TestCase):
    def run_all(self, sources):
        """Check many sources in one file. Return the numbers of those that Lean rejects."""
        start = library(*CORE, "Nights")
        text, ends = start+"\nopen Placement\n", []
        for i, source in enumerate(sources):
            self.assertTrue(source.startswith(start))
            part = re.sub(r"^(open Placement|#print axioms.*)$", "", source[len(start):], flags=re.M)
            text += f"namespace T{i}\n{part}\nend T{i}\n"
            ends.append(text.count("\n"))
        run = lean(text)
        lines = map(int, re.findall(r"\.lean:(\d+):\d+: error", run.stdout))
        failed = {next(i for i, end in enumerate(ends) if line <= end) for line in lines}
        self.assertEqual(run.returncode != 0, bool(failed), run.stdout[:2000]+run.stderr)
        self.assertNotIn("sorry", run.stdout)
        return failed

    def test_random(self):
        rng, sources, seen = Random(42), [], Counter()
        for s, plan, spec, _ in cases(rng):
            r = nightly(s, plan, spec)
            if r["status"] != "feasible" or len(r["nights"]) == 1 and rng.random() < .9:
                continue
            source, proved = nights_replay(s, r, spec)
            sources.append(source)
            seen["proved"] += proved
            seen["join"] += bool(r["together"])
            if len(sources) == 60:
                break
        self.assertEqual(self.run_all(sources), set())
        self.assertTrue(seen["proved"] > 20 and seen["join"], seen)

    def test_altered(self):
        spec = dict(minutes=16, window=40, arrivals_per_host=1)
        drain, proved = nights_replay(DRAIN, nightly(DRAIN, DRAINED, spec), spec)
        self.assertTrue(proved)
        single = dict(minutes=16, minutes_by_vm=dict(n=16), window=16)
        room, proved = nights_replay(ROOM, nightly(ROOM, ROOMY, single), single)
        self.assertFalse(proved)
        trade, _ = nights_replay(TRADE[0], nightly(*TRADE), TRADE[2])
        self.assertEqual(self.run_all([drain, room, trade]), set())
        name = "def nights : List Night := "
        self.assertIn("rules : Rules := ⟨[16,16,16],[40,40],", drain)

        def edit(source, old, new):
            self.assertEqual(source.count(old), 1, old)
            return source.replace(old, new)
        joined = re.search(re.escape(name)+r"(.*)", room).group(1)
        bad = [edit(drain, "⟨[16,16,16],[40,40],", "⟨[16,16,16],[40,15],"),        # too little time
               edit(drain, "⟨[16,16,16],[40,40],", "⟨[16,16,16],[48,40],"),        # one night is enough
               edit(drain, "⟨[16,16,16],[40,40],", "⟨[16,30,16],[40,40],"),
               edit(drain, "[(1,1),(2,1)]", "[(1,0),(2,1)]"),
               edit(trade, "[(1,1),(2,1),(3,1)]", "[(1,1),(2,0),(3,1)]"),
               edit(room, joined, joined.replace("none", "some 6")),               # not worth stopping at
               edit(room, joined, joined.replace("],none⟩,⟨[", ","))]              # both in one night
        self.assertEqual(self.run_all(bad), set(range(len(bad))))


if __name__ == "__main__":
    unittest.main()
