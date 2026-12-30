"""The scheduler's rules on the board against a second, literal version of them, and the promise for any order against every order."""
import importlib.util
import itertools
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from random import Random
from time import monotonic

from isc_placement import kubernetes as k8s
from isc_placement.proof import library as source_of
from test_kubernetes import HAS_SOLVER, cluster, node, pod

ZONE, HOST = "topology.kubernetes.io/zone", k8s.HOSTNAME
REQUIRED = "requiredDuringSchedulingIgnoredDuringExecution"
LEAN = shutil.which("lean")


def literal(data, at, v, lost=()):
    """The nodes that take pod v, by reading the rules one by one as the documentation of Kubernetes has them. at is {pod: node}."""
    nodes = {n["metadata"]["name"]: n for n in data["nodes"]}
    pods = {p["metadata"]["namespace"]+"/"+p["metadata"]["name"]: p for p in data["pods"]}
    label = lambda h, key: nodes[h]["metadata"]["labels"].get(key)
    spec, own = pods[v]["spec"], pods[v]["metadata"]["namespace"]
    number = lambda p, r: float(k8s.quantity(p["spec"]["containers"][0]["resources"]["requests"][r]))

    def about(p, t, q):
        """Whether term t of pod p is about pod q."""
        spaces = t.get("namespaces") or ([] if t.get("namespaceSelector") is not None else [p["metadata"]["namespace"]])
        there = q["metadata"]["namespace"]
        of = next((n["metadata"]["labels"] for n in data["namespaces"] if n["metadata"]["name"] == there), {})
        inside = there in spaces or t.get("namespaceSelector") is not None and all(of.get(k) == x for k, x in t["namespaceSelector"].get("matchLabels", {}).items())
        mine = p["metadata"]["labels"]
        return inside and k8s.chosen(t["labelSelector"], q["metadata"]["labels"]) and all(
            k not in mine or q["metadata"]["labels"].get(k) == mine[k] for k in t.get("matchLabelKeys", ()))
    terms = lambda p, kind: p["spec"].get("affinity", {}).get(kind, {}).get(REQUIRED, [])
    out = []
    for h, n in nodes.items():
        others = {u: g for u, g in at.items() if u != v}
        ok = h not in lost and all(label(h, k) == x for k, x in spec.get("nodeSelector", {}).items())
        ok &= all(any(x.get("key") == t["key"] for x in spec.get("tolerations", ())) for t in n["spec"]["taints"])
        for r in "cpu", "memory":
            ok &= sum(number(pods[u], r) for u, g in others.items() if g == h)+number(pods[v], r) <= float(k8s.quantity(n["status"]["allocatable"][r]))
        port = lambda p: {x["hostPort"] for x in p["spec"]["containers"][0].get("ports", ())}
        ok &= not any(g == h and port(pods[u]) & port(pods[v]) for u, g in others.items())
        for t in terms(pods[v], "podAntiAffinity"):
            ok &= not any(about(pods[v], t, pods[u]) and label(h, t["topologyKey"]) is not None and label(g, t["topologyKey"]) == label(h, t["topologyKey"]) for u, g in others.items())
        for u, g in others.items():
            for t in terms(pods[u], "podAntiAffinity"):
                ok &= not (about(pods[u], t, pods[v]) and label(h, t["topologyKey"]) is not None and label(g, t["topologyKey"]) == label(h, t["topologyKey"]))
        near = terms(pods[v], "podAffinity")
        if near:
            friends = [g for u, g in others.items() if all(about(pods[v], t, pods[u]) for t in near)]
            somewhere = any(label(g, t["topologyKey"]) is not None for g in friends for t in near)
            ok &= all(label(h, t["topologyKey"]) is not None and (any(label(g, t["topologyKey"]) == label(h, t["topologyKey"]) for g in friends)
                                                                  or not somewhere and all(about(pods[v], t, pods[v]) for t in near)) for t in near)
        spread = spec.get("topologySpreadConstraints", ())
        for t in spread:
            key = t["topologyKey"]
            counts = {}
            for g in nodes:
                if all(label(g, x["topologyKey"]) is not None for x in spread) and all(label(g, k) == x for k, x in spec.get("nodeSelector", {}).items()):
                    if t.get("nodeTaintsPolicy") == "Honor" and (g in lost or not all(any(x.get("key") == y["key"] for x in spec.get("tolerations", ())) for y in nodes[g]["spec"]["taints"])):
                        continue
                    counts.setdefault(label(g, key), 0)
                    counts[label(g, key)] += sum(f == g and about(pods[v], t, pods[u]) for u, f in others.items())
            low = min(counts.values(), default=0) if len(counts) >= t.get("minDomains", 1) else 0
            ok &= label(h, key) is not None and bool(counts) and counts.get(label(h, key), 0)+about(pods[v], t, pods[v])-low <= t["maxSkew"]
        if ok:
            out.append(h)
    return out


def rules(g, app):
    """Random rules for a pod."""
    pick, spec = lambda: dict(matchLabels=dict(app=g.choice([app, app, "a", "b"]))), {}
    term = lambda: dict(topologyKey=g.choice([ZONE, HOST, HOST]), labelSelector=pick()) | g.choice([{}]*4+[
        dict(namespaces=["d", "e"]), dict(namespaceSelector={}), dict(namespaceSelector=dict(matchLabels=dict(team="x"))), dict(matchLabelKeys=["v"])])
    if g.random() < .35:
        spec["affinity"] = dict(podAntiAffinity={REQUIRED: [term() for _ in range(g.choice([1, 1, 2]))]})
    if g.random() < .15:
        spec.setdefault("affinity", {})["podAffinity"] = {REQUIRED: [term() for _ in range(g.choice([1, 1, 2]))]}
    if g.random() < .35:
        spec["topologySpreadConstraints"] = [dict(topologyKey=key, maxSkew=g.randint(1, 2), whenUnsatisfiable="DoNotSchedule", labelSelector=pick()) | g.choice(
            [{}, {}, dict(minDomains=3), dict(minDomains=4), dict(nodeTaintsPolicy="Honor"), dict(matchLabelKeys=["v"])]) for key in g.sample([ZONE, HOST], g.choice([1, 1, 2]))]
    if g.random() < .15:
        spec["nodeSelector"] = dict(disk="ssd")
    if g.random() < .2:
        spec["tolerations"] = [dict(key="gpu", operator="Exists")]
    return spec


def made(g, nodes, pods, low=1, high=3):
    ns = [node(f"n{i}", cpu=str(g.randint(3, 6)), memory=f"{g.randint(4, 8)}Gi", labels=dict(disk=g.choice(["ssd", "hdd"])) | ({ZONE: f"z{i % 3}"} if g.random() < .9 else {}),
               taints=[dict(key="gpu", value="", effect="NoSchedule")] if g.random() < .15 else ()) for i in range(nodes)]
    ps, at = [], {}
    for i in range(pods):
        app = g.choice("ab")
        p = pod(f"p{i}", f"n{g.randrange(nodes)}", cpu=str(g.randint(low, high)), memory=f"{g.randint(1, 3)}Gi", labels=dict(app=app, v=g.choice("12")), **rules(g, app))
        p["metadata"]["namespace"] = g.choice("ddde")
        if g.random() < .1:
            p["spec"]["containers"][0]["ports"] = [dict(hostPort=80)]
        ps.append(p)
    spaces = [dict(metadata=dict(name=n, labels=dict(team=x))) for n, x in (("d", "y"), ("e", "x"))]
    data = cluster(ns, ps, namespaces=spaces)
    # Start from what the scheduler would have done.
    for p in list(data["pods"]):
        v = p["metadata"]["namespace"]+"/"+p["metadata"]["name"]
        to = literal(data, at, v)
        if to:
            at[v] = p["spec"]["nodeName"] = g.choice(to)
        else:
            data["pods"].remove(p)
    return data, at


def two_lost(g, i):
    """Two nodes, n0 and n1, that have pods of an application with a rule about its own pods."""
    sel = dict(labelSelector=dict(matchLabels=dict(app="a")))
    away = lambda key: dict(affinity=dict(podAntiAffinity={REQUIRED: [sel | dict(topologyKey=key)]}))
    spread = lambda key, skew, **x: dict(topologySpreadConstraints=[sel | dict(topologyKey=key, maxSkew=skew, whenUnsatisfiable="DoNotSchedule") | x])
    n = g.randint(6, 9)
    rule = [away(ZONE), away(HOST), spread(ZONE, 1), spread(ZONE, 2), spread(HOST, 2), spread(ZONE, 2, minDomains=4)][i % 6]
    rows = [(h, "a") for h in range(2)]+[(g.randrange(2, n), "a") for _ in range(0 if "affinity" in rule else g.randint(1, 5))]+[(g.randrange(n), "b") for _ in range(5)]
    data = cluster([node(f"n{h}", labels={ZONE: f"z{h % 5 if 'affinity' in rule else h % 3}"}) for h in range(n)],
                   [pod(f"p{k}", f"n{h}", cpu=f"{g.randint(1, 8)}00m", labels=dict(app=app), **(rule if app == "a" else {})) for k, (h, app) in enumerate(rows)])
    return data, {"d/"+q["metadata"]["name"]: q["spec"]["nodeName"] for q in data["pods"]}


@unittest.skipUnless(HAS_SOLVER, "requires solve extra")
class Rules(unittest.TestCase):
    def test_every_rule(self):
        import numpy as np
        g, seen = Random(1), Counter()
        for _ in range(900):
            data, at = made(g, g.randint(3, 7), 12, high=2)
            c = k8s.Cluster(data)
            c.rules()
            b = c.board
            before = b.free.copy(), dict(b.at)
            lost = g.sample(b.names, g.randint(0, 2))
            gone = b.lose(lost)
            now = {v: h for v, h in at.items() if h not in lost}
            for v in at:
                if v in now:
                    continue
                want = literal(data, now, v, lost)
                self.assertEqual([b.names[i] for i in np.flatnonzero(b.mask(v))], sorted(want), v)
                seen[len(want) > 0, "topologySpreadConstraints" in c.pods[v]["spec"], "podAffinity" in c.pods[v]["spec"].get("affinity", {})] += 1
                if want:
                    now[v] = g.choice(want)
                    b.put(v, b.index[now[v]])
            for v in list(b.at):
                if at[v] in lost:
                    b.take(v)
            b.back(gone)
            self.assertTrue((b.free == before[0]).all() and b.at == before[1])
        self.assertGreater(min(seen[a, x, y] for a in (True, False) for x in (True, False) for y in (True, False)), 4, seen)

    def test_any_order(self):
        """Walk through every order and every choice of node. A pod with a promise never gets stuck."""
        from isc_placement.board import Promise
        g, seen = Random(2), Counter()
        for i in range(800):
            two = i % 8 < 3
            data, at = two_lost(g, i//8*3+i % 8) if two else made(g, g.randint(4, 6), g.randint(4, 9), high=2)
            c = k8s.Cluster(data)
            c.rules()
            b = c.board
            gone = ["n0", "n1"] if two else [g.choice(b.names)]
            b.lose(gone)
            lost = sorted(v for v, x in at.items() if x in gone)
            lost = sorted(lost, key=lambda v: c.pods[v]["metadata"]["labels"]["app"])[:4]
            if not lost:
                continue
            open_, stuck, done, whole = set(Promise(b, lost).all()), set(), set(), []

            def walk(left):
                key = tuple(sorted((v, b.at[v]) for v in lost if v in b.at))
                if key in done:
                    return
                done.add(key)
                if not left:
                    whole.append(key)
                for v in left:
                    nodes = b.mask(v).nonzero()[0]
                    if not len(nodes):
                        stuck.add(v)
                    for i in nodes:
                        b.put(v, int(i))
                        walk([u for u in left if u != v])
                        b.take(v)
            walk(lost)
            self.assertLessEqual(stuck, open_)
            for v in lost:
                seen["spread with others"] += v not in open_ and any(not x.fixed for x in Promise(b, lost).rules(v))
            r = k8s.after(c, lost, [], monotonic()+5)
            seen[r["verdict"]] += 1
            if r["verdict"] != "undecided":
                self.assertEqual(r["verdict"] == "fits", bool(whole), r)
            if r.get("order") == "depends":
                self.assertTrue(stuck, r)
            for v in lost:
                seen["stuck" if v in stuck else "open" if v in open_ else "promise"] += 1
        self.assertGreater(min(seen["stuck"], seen["promise"], seen["fits"], seen["does not fit"]), 100, seen)
        self.assertGreater(seen["spread with others"], 50, seen)
        self.assertLess(seen["undecided"]*10, seen["fits"]+seen["does not fit"], seen)     # Rules that the solver has no form for.
        self.assertGreater(seen["promise"], seen["open"], seen)

    def test_audit_answers(self):
        """Orders, moves and verdicts of the audit, replayed with the literal rules."""
        g, seen = Random(3), Counter()
        for i in range(300):
            data, at = made(g, 5, 12, high=2)
            want = pod("new", None, cpu=str(g.randint(2, 4)), memory="1Gi", labels=dict(app="a", v="1"), **rules(g, "a"))
            data["pods"].append(k8s.slim("pods", want))
            r = k8s.audit(data, seconds=6)
            row, = r["pending"]
            seen[row["verdict"]] += 1
            now = dict(at)
            for m in row.get("moves", ()):
                self.assertIn(m["to"], literal(data, now, m["pod"]))
                now[m["pod"]] = m["to"]
            self.assertEqual(bool(literal(data, now, "d/new")), row["verdict"] in ("fits_now", "fits_after_moves"), row)
            if row["verdict"] != "fits_now":
                self.assertFalse(literal(data, at, "d/new"))
            for x in r["room"]:
                seen[x["verdict"]] += 1
            for x in r["order"]:
                seen[x["order"]] += 1
        self.assertGreater(min(seen["fits_after_moves"], seen["depends"], seen["does not fit"], seen["fits_now"]), 8, seen)

    def test_lost_node_that_is_still_listed(self):
        """A required spread over nodes counts the lost node as empty, so the pod waits until the node is deleted."""
        spread = dict(topologySpreadConstraints=[dict(topologyKey=HOST, maxSkew=1, whenUnsatisfiable="DoNotSchedule", labelSelector=dict(matchLabels=dict(app="a")))])
        data = cluster([node(h) for h in "abc"], [pod("x"+h, h, labels=dict(app="a"), **spread) for h in "abc"])
        r = k8s.audit(data)
        self.assertEqual({x["name"]: x["verdict"] for x in r["room"]}, dict.fromkeys("abc", "fits once the lost nodes are deleted"))
        for p in data["pods"]:
            p["spec"]["topologySpreadConstraints"][0]["nodeTaintsPolicy"] = "Honor"
        self.assertEqual((k8s.audit(data)["room"], k8s.audit(data)["order"]), ([], []))

    def test_too_few_domains(self):
        """With fewer domains than minDomains, the lowest counts as 0."""
        for least, want in (2, ["n0", "n1"]), (3, []):
            spread = dict(topologySpreadConstraints=[dict(topologyKey=ZONE, maxSkew=1, minDomains=least, whenUnsatisfiable="DoNotSchedule", labelSelector=dict(matchLabels=dict(app="a")))])
            data = cluster([node(f"n{i}", labels={ZONE: f"z{i}"}) for i in range(2)], [pod(f"p{i}", f"n{i}", labels=dict(app="a")) for i in range(2)]+[pod("new", None, labels=dict(app="a"), **spread)])
            c = k8s.Cluster(data)
            c.rules()
            self.assertEqual([c.board.names[i] for i in c.board.mask("d/new").nonzero()[0]], want)
            self.assertEqual(literal(data, {"d/p0": "n0", "d/p1": "n1"}, "d/new"), want)

    def test_worst_case_of_a_rule(self):
        """Every way in which the other pods can land in the domains."""
        import numpy as np
        from isc_placement.board import Rule
        g, tight = Random(7), 0
        for i in range(300):
            k, n, slack, fixed = g.randint(1, 4), g.randint(1, 4), g.randint(1, 3), g.random() < .3
            now, worth = np.array([g.randint(0, 3) for _ in range(k)]), [g.randint(0, 9) for _ in range(k)]
            rule = Rule(np.arange(k), None, n, now, slack, fixed, np.arange(k))
            domains, levels, most = rule.bound(list(range(k)), worth)
            self.assertTrue(rule.check(domains, worth, levels, most))
            real = 0
            for to in itertools.product(range(k+1), repeat=n):      # The last is for a node outside all of them.
                end = now+np.bincount(to, minlength=k+1)[:k]
                low = 0 if fixed else end.min()
                real = max(real, sum(w for w, x in zip(worth, end) if x >= low+slack))
            self.assertLessEqual(real, most, (now, worth, n, slack, fixed))
            tight += real == most
        self.assertGreater(tight, 150)

    def test_order_matters(self):
        data = cluster([node("a", cpu="8"), node("b", cpu="4"), node("c", cpu="4")], [pod("big", "a", cpu="4"), pod("s1", "a", cpu="1"), pod("s2", "a", cpu="1"), pod("y", "b", cpu="10m")])
        row, = [x for x in k8s.audit(data)["order"] if x["name"] == "a"]
        self.assertEqual((row["order"], row["stuck"]), ("depends", ["d/big"]))
        self.assertIsNone(k8s.proof(data, ["a"]))

    def test_cooling(self):
        g, seen = Random(5), Counter()
        for _ in range(60):
            data, at = made(g, 5, 10, high=1)
            use = {v: dict(cpu=[round(g.random()*2, 2) for _ in range(4)], memory=[2**28]*4) for v in at}
            h = k8s.audit(data, usage=use, limit="0.8", seconds=6)["heat"]
            seen[h.get("moving_pods")] += 1
            for m in h.get("moves", ()):
                self.assertIn(m["to"], literal(data, at, m["pod"]))
                at[m["pod"]] = m["to"]
            if "moves" in h:
                for n in data["nodes"]:
                    for t in range(4):
                        self.assertLessEqual(sum(use[v]["cpu"][t] for v, x in at.items() if x == n["metadata"]["name"]), .8*float(n["status"]["allocatable"]["cpu"])+1e-6)
        self.assertGreater(seen["is enough"], 10, seen)

    def test_replaced_pods(self):
        """Their history goes to the pods that took over, one to one, and data of the pods themselves comes first."""
        data = cluster([node("a")], [pod(f"web-6d4cf56db6-aaaa{i}", "a") for i in "12"]+[pod("log-bbbbb", "a", ("DaemonSet", "log"))])
        none = [None]*2
        row = lambda *xs: dict(cpu=list(xs), memory=[1 if x is not None else None for x in xs])
        use = {"d/web-6d4cf56db6-aaaa1": row(*none, .5, .5), "d/web-5b8d8c7f6d-xxxx1": row(1, 2, 3, None), "d/web-5b8d8c7f6d-xxxx2": row(4, 4, *none), "d/log-ccccc": row(7, *none, None),
               "d/web-api-5b8d8c7f6d-xxxx3": row(9, 9, 9, 9), "d/other": row(1, 1, 1, 1), "d/web-5b8d8c7f6d-xxxx4": row(8, *none, None)}
        c = k8s.Cluster(data, usage=use)
        self.assertEqual({v: xs["cpu"].tolist() for v, xs in c.usage.items()},
                         {"d/web-6d4cf56db6-aaaa1": [4000, 4000, 500, 500], "d/web-6d4cf56db6-aaaa2": [1000, 2000, 3000, 0], "d/log-bbbbb": [7000, 0, 0, 0]})
        self.assertEqual((c.carried, c.dropped), (3, ["d/other", "d/web-5b8d8c7f6d-xxxx4", "d/web-api-5b8d8c7f6d-xxxx3"]))

    @unittest.skipUnless(LEAN, "requires Lean")
    def test_lean(self):
        from isc_placement.board import Promise
        g, texts, kinds = Random(6), [], Counter()
        for i in range(40):
            data, at = two_lost(g, i)
            c = k8s.Cluster(data)
            c.rules()
            c.board.lose(["n0", "n1"])
            p = Promise(c.board, sorted(v for v, h in at.items() if h in ("n0", "n1")))
            source = p.source()
            rules = {x.fixed for v in p.lost for x in p.rules(v)} if source else ()
            if rules:
                kinds.update(rules)
                texts.append(source[source.index("namespace Cluster"):].replace("Cluster", f"Cluster{len(texts)}"))
        self.assertGreater(min(kinds[True], kinds[False]), 7, kinds)
        head = source_of("AnyOrder")
        source = head+"\n".join(texts)

        def lean(text):
            with tempfile.TemporaryDirectory() as d:
                path = Path(d)/"x.lean"
                path.write_text(text)
                return subprocess.run([LEAN, "-DwarningAsError=true", str(path)], capture_output=True, text=True)
        self.assertEqual(lean(source).returncode, 0, lean(source).stdout[:800])
        wrong = [texts[0].replace("def free : List (List Nat) := [", "def free : List (List Nat) := [[0, 0, 0], ", 1), re.sub(r", \d+⟩\]", ", 0⟩]", next(t for t in texts if ", 0⟩]" not in t and "⟩]" in t), count=1)]
        for bad in wrong:
            r = lean(head+bad)
            self.assertTrue(r.returncode and "decide" in r.stdout, r.stdout[:400])


if __name__ == "__main__":
    unittest.main()
