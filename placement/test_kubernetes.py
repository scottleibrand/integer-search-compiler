"""The Kubernetes audit on made-up clusters in the format of the API."""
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

from isc_placement import kubernetes as k8s

HAS_SOLVER = importlib.util.find_spec("ortools")
GI = 2**30


def node(name, cpu="4", memory="16Gi", labels={}, taints=(), ready=True, **spec):
    return dict(metadata=dict(name=name, labels={k8s.HOSTNAME: name} | labels), spec=dict(taints=list(taints)) | spec, status=dict(
        allocatable=dict(cpu=cpu, memory=memory, pods="110"), conditions=[dict(type="Ready", status="True" if ready else "Unknown")]))


def pod(name, at, owner=("ReplicaSet", "web-1"), cpu="500m", memory="1Gi", labels={}, ready=True, **spec):
    return dict(metadata=dict(name=name, namespace="d", labels=labels, ownerReferences=[dict(kind=owner[0], name=owner[1], controller=True)] if owner else []),
                spec=dict(nodeName=at) | dict(containers=[dict(name="c", image="secret/image", env=[dict(name="PASSWORD", value="hunter2")],
                                                               resources=dict(requests=dict(cpu=cpu, memory=memory)))]) | spec if at else
                dict(containers=[dict(name="c", resources=dict(requests=dict(cpu=cpu, memory=memory)))]) | spec,
                status=dict(phase="Running" if at else "Pending", conditions=[dict(type="Ready", status=str(bool(at) and ready))]))


def budget(name, labels, healthy, desired, expected):
    return dict(metadata=dict(name=name, namespace="d"), spec=dict(selector=dict(matchLabels=labels)), status=dict(
        currentHealthy=healthy, desiredHealthy=desired, disruptionsAllowed=max(0, healthy-desired), expectedPods=expected))


def cluster(nodes, pods, budgets=(), **more):
    raw = {"nodes": nodes, "pods": pods, "poddisruptionbudgets.policy": list(budgets), "persistentvolumeclaims": [], "persistentvolumes": [], "namespaces": [],
           "replicasets.apps": [dict(metadata=dict(name="web-1", namespace="d", ownerReferences=[dict(kind="Deployment", name="web", controller=True)]))]} | more
    return k8s.collect(lambda kind: raw[kind])


class Reading(unittest.TestCase):
    def test_quantities(self):
        for x, want in (("250m", Fraction(1, 4)), ("1.5Gi", 3*2**29), ("1e3", 1000), ("2", 2), (3, 3), ("1E", 10**18), ("1E2", 100), ("5n", Fraction(5, 10**9)), (".5", Fraction(1, 2))):
            self.assertEqual(k8s.quantity(x), want)
        for bad in ("", "1KB", "x", "1 Gi", "1Gi\n2"):
            with self.assertRaises(ValueError):
                k8s.quantity(bad)

    def test_requests(self):
        box = lambda cpu, **x: dict(resources=dict(requests=dict(cpu=cpu))) | x
        need = lambda **spec: k8s.needs(dict(spec=spec)).get("cpu")
        self.assertEqual(need(containers=[box("1"), box("250m")]), 1250)
        self.assertEqual(need(containers=[box("1")], initContainers=[box("3"), box("2")]), 3000)
        self.assertEqual(need(containers=[box("1")], initContainers=[box("1", restartPolicy="Always"), box("2")]), 3000)     # 1 for the sidecar while the other starts.
        self.assertEqual(need(containers=[box("4")], initContainers=[box("2"), box("1", restartPolicy="Always")], overhead=dict(cpu="100m")), 5100)
        self.assertEqual(need(containers=[dict(resources=dict(limits=dict(cpu="2")))]), 2000)       # A limit without a request is one.
        self.assertEqual(need(containers=[box("1")], resources=dict(requests=dict(cpu="3"))), 3000)
        self.assertEqual(need(containers=[{}]), None)

    def test_nothing_private_is_kept(self):
        data = json.dumps(cluster([node("a")], [pod("x", "a", volumes=[dict(name="s", secret=dict(secretName="topsecret"))])]))
        for word in ("hunter2", "PASSWORD", "secret"):
            self.assertNotIn(word, data)

    def test_node_rules(self):
        c = k8s.Cluster(cluster([node("a", labels=dict(disk="ssd", n="5")), node("b", taints=[dict(key="gpu", value="yes", effect="NoSchedule")]), node("c", unschedulable=True),
                                 node("d", ready=False)], []))
        rule = lambda *e: dict(affinity=dict(nodeAffinity=dict(requiredDuringSchedulingIgnoredDuringExecution=dict(nodeSelectorTerms=[dict(matchExpressions=list(x)) for x in e]))))
        e = lambda key, op, *xs: dict(key=key, operator=op, values=list(xs))
        for spec, want in (({}, "a"), (dict(nodeSelector=dict(disk="ssd")), "a"), (dict(nodeSelector=dict(disk="hdd")), ""),
                           (dict(tolerations=[dict(key="gpu", operator="Exists")]), "ab"), (dict(tolerations=[dict(key="gpu", value="no")]), "a"),
                           (dict(tolerations=[dict(operator="Exists")]), "abc"), (dict(tolerations=[dict(operator="Exists", effect="NoExecute")]), "a"),
                           (rule([e("n", "Gt", "4")]), "a"), (rule([e("n", "Lt", "4")]), ""), (rule([e("disk", "NotIn", "ssd")]), ""), (rule([]), ""),
                           (rule([e("disk", "In", "hdd")], [e("disk", "Exists")]), "a")):
            p = pod("p", None, **spec)
            c.pods, c.binds = dict(p=p), dict(p=[])
            self.assertEqual("".join(h for h in "abcd" if c.allows("p", h)), want, spec)


@unittest.skipUnless(HAS_SOLVER, "requires solve extra")
class Audit(unittest.TestCase):
    def test_shared_host(self):
        """Three etcd members on three nodes, two of them on one physical host."""
        role = {"node-role.kubernetes.io/control-plane": ""}
        data = cluster([node(h, labels=role) for h in "abc"], [pod("etcd-"+h, h, ("Node", h)) for h in "abc"]+[pod("w1", "a"), pod("w2", "b")],
                       [budget("web", dict(app="w"), 0, 0, 0)])
        r = k8s.audit(data)
        self.assertEqual(r["losses"], [])
        self.assertTrue(any("share a physical host" in x for x in r["not_checked"]))
        r = k8s.audit(data, hosts=dict(a="kvm1", b="kvm1", c="kvm2"))
        row, = r["losses"]
        self.assertEqual((row["name"], [(x["kind"], x["lost"], x["of"]) for x in row["majority"]], [x["name"] for x in row["all_replicas"]]),
                         ("kvm1", [("static", 2, 3), ("control plane nodes", 2, 3)], ["d/web"]))
        self.assertIn("2 of 3 of static d/etcd, so no majority is left", k8s.text(r))
        with self.assertRaisesRegex(ValueError, "lacks nodes: c"):
            k8s.audit(data, hosts=dict(a="kvm1", b="kvm1"))

    def test_budgets(self):
        x, y = dict(app="x"), dict(app="y")
        data = cluster([node("a"), node("b")], [pod("x1", "a", labels=x), pod("x2", "b", labels=x), pod("y1", "a", labels=y), pod("y2", "a", labels=y, ready=False), pod("y3", "b", labels=y | dict(two="2"))],
                       [budget("never", x, 2, 2, 2), budget("now", y, 2, 2, 3), budget("other", dict(two="2"), 1, 0, 1)])
        r = k8s.audit(data)
        self.assertEqual({b["name"]: b["always"] for b in r["maintenance"]["budgets"]}, {"d/never": True, "d/now": False})
        self.assertEqual(r["maintenance"]["two_budgets"], ["d/y3"])
        self.assertEqual({(x["name"], b["name"], b["left"]) for x in r["losses"] for b in x["budgets"]}, {("a", "d/never", 1), ("b", "d/never", 1), ("a", "d/now", 1), ("b", "d/now", 1)})

    def test_heat(self):
        """Requests look fine, but two pods use far more than they ask for at the same time."""
        data = cluster([node("a"), node("b")], [pod("x", "a"), pod("y", "a"), pod("z", "b")])
        use = lambda *xs: dict(cpu=list(xs), memory=[GI]*len(xs))
        usage = {"d/x": use(.1, 2.5), "d/y": use(.2, 2), "d/z": use(1, .5)}
        h = k8s.audit(data, usage=usage)["heat"]
        row, = h["nodes"]
        self.assertEqual((row["node"], row["resource"], row["share"], row["time_step"], [x["pod"] for x in row["over_request"]]), ("a", "cpu", 1.125, 1, ["d/x", "d/y"]))
        self.assertEqual((h["moving_pods"], len(h["moves"])), ("is enough", 1))
        h = k8s.audit(data, usage=usage | {"d/z": use(1, 3.5)})["heat"]
        self.assertEqual((h["moving_pods"], "moves" in h), ("is not enough", False))
        self.assertEqual(k8s.audit(data, usage={"d/x": use(.1, 1)})["heat"]["no_history"], ["d/y", "d/z"])
        for bad in ({"d/x": dict(cpu=[1])}, {"d/x": use(1), "d/y": use(1, 2)}, {"d/x": use(-1)}):
            with self.assertRaises(ValueError):
                k8s.audit(data, usage=bad)

    def test_history(self):
        """The export against a small stand-in for Prometheus, its merge with an older one, and an audit that uses it."""
        from http.server import BaseHTTPRequestHandler, HTTPServer
        from threading import Thread
        from urllib.parse import parse_qs, urlsplit
        asked = []

        class Fake(BaseHTTPRequestHandler):
            def do_GET(self):
                q = {k: x[0] for k, x in parse_qs(urlsplit(self.path).query).items()}
                asked.append(q)
                start, end, step = (int(q[k]) for k in ("start", "end", "step"))
                if "by (node)" in q["query"]:
                    labelled = "kube_pod_info" in q["query"]        # As if the container metrics had no node.
                    rows = [dict(metric=dict(node="a") if labelled else {}, values=[[t, "4"] for t in range(start, end+1, step)])]
                else:
                    rows = [dict(metric=dict(namespace="d", pod=p), values=[[t, str(x if "cpu" in q["query"] else GI)] for t in range(start, end+1, step) if t >= since])
                            for p, x, since in (("x", 2.5, 0), ("y", 2, 86400*9), ("old", 1, 0))]
                body = json.dumps(dict(status="success", data=dict(resultType="matrix", result=rows))).encode()
                self.send_response(200)
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *args):
                pass
        server = HTTPServer(("127.0.0.1", 0), Fake)
        Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        query = k8s.prometheus(f"http://127.0.0.1:{server.server_port}/")
        one = k8s.history(query, 86400*8+77, days=2, step=3600)
        self.assertEqual((one["start"], one["step"], len(one["pods"]["d/x"]["cpu"])), (86400*6+3600, 3600, 48))
        self.assertNotIn("d/y", one["pods"])
        self.assertTrue(all((int(q["end"])-int(q["start"]))//3600 < 24 for q in asked))
        self.assertIn("[240s]", asked[0]["query"])
        two = k8s.history(query, 86400*10, days=1.5, step=3600, add=one)
        self.assertEqual((two["start"], len(two["pods"]["d/x"]["cpu"])), (one["start"], 96))
        self.assertEqual(two["pods"]["d/x"]["cpu"].count(None), 12)     # Neither run asked for these.
        self.assertEqual((two["pods"]["d/y"]["cpu"][-25:]), [2.0]*25)
        self.assertEqual((two["nodes"]["a"]["cpu"].count(4.0), two["nodes"]["a"]["cpu"].count(None)), (84, 12))
        with self.assertRaisesRegex(ValueError, "same step"):
            k8s.history(query, 86400*10, step=1800, add=one)
        r = k8s.audit(cluster([node("a"), node("b")], [pod("x", "a"), pod("y", "a")]), usage=two)
        self.assertEqual([(x["node"], x["share"]) for x in r["heat"]["nodes"]], [("a", 1.0)])
        self.assertEqual(r["short_history"], ["d/y"])
        self.assertTrue(any("1 pods in the usage history are gone" in x for x in r["not_checked"]))

    def test_node_totals(self):
        """x and y peak in the same step but not at the same minute. The node has the real sum, and the time is that of the step's end."""
        data = cluster([node("a"), node("b")], [pod("x", "a"), pod("y", "a"), pod("z", "b")])
        row = lambda *xs: dict(cpu=list(xs), memory=[GI]*len(xs))
        use = dict(start=1767225600, step=300, pods={"d/x": row(.1, 2), "d/y": row(.1, 1.9), "d/z": row(3.7, .1)}, nodes=dict(a=row(.2, 3.5), b=row(3.7, .1)))
        r = k8s.audit(data, usage=use)
        hot, = r["heat"]["nodes"]           # a had 3.5 of 4, and only its pods added up go over 90%.
        self.assertEqual((hot["node"], hot["share"], hot["time_step"], hot["time"], hot["measured"]), ("b", .925, 0, "2026-01-01 00:00 UTC", "node"))
        self.assertIn("node b: cpu reaches 92% at 2026-01-01 00:00 UTC,", k8s.text(r))
        self.assertFalse(any("no totals" in x for x in r["not_checked"]))
        use["nodes"]["a"] = row(.2, 3.8)
        hot = {x["node"]: x for x in k8s.audit(data, usage=use)["heat"]["nodes"]}
        self.assertEqual((hot["a"]["share"], hot["a"]["pods_now"], hot["a"]["time"]), (.95, .975, "2026-01-01 00:05 UTC"))
        del use["nodes"]["a"]
        r = k8s.audit(data, usage=use)
        self.assertEqual({x["node"]: x["measured"] for x in r["heat"]["nodes"]}, dict(a="pods added up", b="node"))
        self.assertTrue(any("no totals for some nodes or times" in x for x in r["not_checked"]))
        # An older part of the history without totals.
        use["nodes"] = dict(a=dict(cpu=[None, .2], memory=[None, 1]), b=row(.1, .1))
        use["pods"]["d/x"] = row(2, .1)
        use["pods"]["d/y"] = row(1.9, .1)
        r = k8s.audit(data, usage=use)
        self.assertEqual([(x["node"], x["share"], x["measured"]) for x in r["heat"]["nodes"]], [("a", .975, "pods added up")])
        self.assertTrue(any("no totals for some nodes or times" in x for x in r["not_checked"]))
        # The load was of pods that are gone.
        use["nodes"] = dict(a=row(.1, .1), b=row(3.9, .1))
        use["pods"] = {"d/x": row(.1, .1), "d/y": row(.1, .1), "d/z": row(.1, .1)}
        self.assertEqual(k8s.audit(data, usage=use)["heat"]["moving_pods"], "is not needed")

    def test_measured_nodes_need_no_moves(self):
        """a is below the limit as measured, though its pods added up are not. So only b has to cool, also for the solver."""
        data = cluster([node("a"), node("b"), node("c")], [pod("x", "a"), pod("y", "a"), pod("z", "b"), pod("w", "b")])
        row = lambda x: dict(cpu=[x], memory=[GI])
        use = dict(start=0, step=60, pods={"d/x": row(1.9), "d/y": row(1.9), "d/z": row(2), "d/w": row(1.8)}, nodes=dict(a=row(3), b=row(3.8), c=row(0)))
        h = k8s.audit(data, usage=use)["heat"]
        self.assertEqual((h["moving_pods"], len(h["moves"]), h["moves"][0]["pod"] in ("d/z", "d/w")), ("is enough", 1, True))
        c = k8s.Cluster(data, usage=use)
        c.rules()
        s, _ = c.snapshot(load=Fraction(9, 10), fine={"a"})
        self.assertEqual((s["hosts"]["a"]["cpu used"], s["hosts"]["b"]["cpu used"]), ("3800", "3600"))

    def test_pinned_and_too_big(self):
        """A pod for one node only does not hide that another fits nowhere, nor that the rest is fine."""
        data = cluster([node(h) for h in "abc"], [pod("osd", "a", nodeSelector={k8s.HOSTNAME: "a"}), pod("big", "a", cpu="3"), pod("small", "a", cpu="100m"),
                                                  pod("u", "b", cpu="1500m"), pod("v", "c", cpu="1200m"), pod("t", "c", cpu="1")])
        r = k8s.audit(data)
        self.assertEqual(r["pinned"], {"d/osd": ["a"]})
        row, = [x for x in r["room"] if x["name"] == "a"]
        big, = row["too_big"]
        self.assertEqual((big["pod"], big["requests"], big["most_free"], big["closest"]), ("d/big", dict(cpu=3000), dict(cpu=2500), "b"))
        self.assertEqual((big["why"], len(big["moves"]), big["then"]), ("other pods have to move first", 1, "b"))
        self.assertEqual((row["pinned"], row["others"]["verdict"], row["others"]["order"], row["others"]["pods"]), (["d/osd"], "fits", "any", 1))
        t = k8s.text(r)
        self.assertIn("d/big requests 3 CPU, and the most free on one node is 2.5 CPU (closest is b with 2.5 CPU): other pods have to move first (1, and no fewer do)). The other 1: fits in any order", t)
        self.assertIn("a: d/osd", t)
        data["pods"][1]["spec"]["containers"][0]["resources"]["requests"]["cpu"] = "3900m"
        data["nodes"][1]["status"]["allocatable"]["cpu"] = data["nodes"][2]["status"]["allocatable"]["cpu"] = "3500m"
        self.assertIn("more than any other node", [x for x in k8s.audit(data)["room"] if x["name"] == "a"][0]["too_big"][0]["why"])

    def test_fewest_moves(self):
        """No plan has fewer moves than the bound, among all ways to place the pods. The solver agrees, and the plans make room."""
        from itertools import product
        g, seen = Random(5), Counter()
        for i in range(250):
            hs, tight = ["a", "b", "c", "d"], g.random() < .5
            pods = [pod("big", "a", cpu=str(g.choice([2, 3])))]+[pod(f"p{h}{k}", h, cpu=g.choice(["500m", "1", "1500m"])) for h in "bcd" for k in range(g.randint(1, 3+tight))]
            data = cluster([node(h) for h in hs], pods)
            use = {h: sum(Fraction(
                {"500m": "0.5", "1500m": "1.5"}.get(x := p["spec"]["containers"][0]["resources"]["requests"]["cpu"], x)) for p in pods if p["spec"]["nodeName"] == h) for h in hs}
            if max(use.values()) > 4:
                continue
            c = k8s.Cluster(data)
            c.rules()
            gone = c.board.lose(["a"])
            if c.board.mask("d/big").any():
                continue
            least, found = k8s.fewest(c, "d/big"), k8s.shift(c, "d/big", 9)
            c.board.back(gone)
            names, need = [p["metadata"]["name"] for p in pods[1:]], [c.need["d/"+p["metadata"]["name"]]["cpu"] for p in pods]
            was, best = [p["spec"]["nodeName"] for p in pods[1:]], None
            for to in product("bcd", repeat=len(names)) if len(names) < 9 else ():
                n = sum(x != y for x, y in zip(was, to))
                if (best is None or n < best) and all(sum(x for x, y in zip(need[1:], to) if y == h) <= 4000 for h in "bcd") and any(
                        sum(x for x, y in zip(need[1:], to) if y == h)+need[0] <= 4000 for h in "bcd"):
                    best = n
            if len(names) >= 9:
                continue
            r = k8s.make_room(c, "d/big", ["a"], 5)
            if best is None:
                self.assertTrue(r["verdict"] == "full" and not found)
            else:
                self.assertLessEqual(least, best)
                self.assertTrue(r["verdict"] == "no_order" or len(r["steps"]) >= best, r)
                if found:
                    self.assertGreaterEqual(len(found[0]), best)
            seen[best] += 1
        self.assertGreater(sum(seen.values()), 20, seen)
        self.assertGreater(len(seen), 2, seen)

    def test_many_moves(self):
        """Six pods have to leave, which is more than were tried before. The report says so, and that the room is for one pod."""
        data = cluster([node(h) for h in "abc"], [pod("big", "a", cpu="3500m")]+[pod(f"p{k}", "b", cpu="500m") for k in range(7)]+[pod("q", "c", cpu="800m")])
        row, = [x for x in k8s.audit(data)["room"] if x["name"] == "a"]
        big, = row["too_big"]
        self.assertEqual((len(big["moves"]), big["moves_at_least"]), (2, 2))       # One from b to c, and then q to b.
        for p in data["pods"]:
            if p["metadata"]["name"] == "q":
                p["spec"]["containers"][0]["resources"]["requests"]["cpu"] = "1"
                p["metadata"]["ownerReferences"] = [dict(kind="DaemonSet", name="q", controller=True)]
        r = k8s.audit(data)
        big, = [x for x in r["room"] if x["name"] == "a"][0]["too_big"]
        self.assertEqual((len(big["moves"]), big["moves_at_least"], big["then"]), (6, 6, "b"))
        self.assertIn("(6, and no fewer do)", k8s.text(r))
        self.assertIn("room for that one pod", k8s.text(r))
        self.assertIn("cordon the node", k8s.text(r))
        self.assertIn("For d/big on b (node a lost): d/p", k8s.text(r))
        for p in data["pods"][1:8]:
            p["metadata"]["ownerReferences"] = [dict(kind="DaemonSet", name="q", controller=True)]
        big, = [x for x in k8s.audit(data)["room"] if x["name"] == "a"][0]["too_big"]
        self.assertIn("not even without all the pods that can move", big["why"])

    def test_time_goes_on(self):
        """What one question does not use goes to the next, a plan with more moves than needed is looked at again, and a worse answer is dropped."""
        plan = lambda n, sure: dict(verdict="fits_after_moves", steps=[dict(pod=f"d/p{i}", to="b") for i in range(n)], then="c", lowest_cost=sure)
        c = k8s.Cluster(cluster([node(h) for h in "abc"], [pod("x", "a"), pod("y", "b")]))
        c.rules()
        row = lambda v, h: dict(fails="node", name=h, too_big=[dict(pod=v, requests=dict(cpu=1), most_free=dict(cpu=0), closest="c", closest_free=dict(cpu=0), why=k8s.OPEN, moves_at_least=2)])
        clock, asked = [0.], []

        def answer(c, v, gone, seconds):
            asked.append((v, round(seconds)))
            if v == "d/x":
                clock[0] += 1
                return plan(2, True)
            clock[0] += seconds
            return plan(9, False) if len(asked) == 2 else plan(3, False)
        rows = [row("d/x", "a"), row("d/y", "b")]
        with patch("isc_placement.kubernetes.make_room", side_effect=answer), patch("isc_placement.kubernetes.monotonic", side_effect=lambda: clock[0]):
            k8s.search_on(c, rows, 60)
        self.assertEqual(asked, [("d/x", 30), ("d/y", 59)])
        self.assertIn("(2, and no fewer do)", rows[0]["reason"])
        self.assertEqual((len(rows[1]["too_big"][0]["moves"]), rows[1]["too_big"][0]["moves_at_least"]), (9, 2))
        with patch("isc_placement.kubernetes.make_room", return_value=plan(12, False)):
            k8s.look(c, rows[1]["too_big"][0], ["b"], 1)
        self.assertEqual(len(rows[1]["too_big"][0]["moves"]), 9)

    def test_volumes(self):
        """What the audit does not know about volumes is said, with the pods."""
        claim = lambda name: [dict(name="v", persistentVolumeClaim=dict(claimName=name))]
        pods = [pod(f"p{i}", "ab"[i % 2]) for i in range(6)]
        for p, name in zip(pods, ("one", "one", "two", "old", "two", "many")):
            p["spec"]["volumes"] = claim(name)
        modes = dict(one=["ReadWriteOnce"], two=["ReadWriteOnce"], many=["ReadWriteMany"], old=None)
        data = cluster([node(h) for h in "ab"], pods, persistentvolumeclaims=[dict(metadata=dict(namespace="d", name=k), spec=dict(volumeName="pv-"+k)) for k in modes],
                       persistentvolumes=[dict(metadata=dict(name="pv-"+k), spec=dict(accessModes=x) if x else {}) for k, x in modes.items()])
        r = k8s.audit(data)
        self.assertEqual(r["volumes_not_checked"], dict(attach_limits=[f"d/p{i}" for i in range(6)], access_modes=["d/p3"], shared=["d/p2", "d/p4"], shared_on_several_nodes=["d/p0", "d/p1"]))
        self.assertEqual(sum("volumes_not_checked" in x for x in r["not_checked"]), 3)
        self.assertTrue(any("run on several nodes already" in x for x in r["not_checked"]))
        self.assertNotIn("volumes_not_checked", k8s.audit(cluster([node("a"), node("b")], [pod("x", "a")])))
        kept = k8s.slim("volumes", dict(metadata=dict(name="x"), spec=dict(accessModes=["ReadWriteOnce"], csi=dict(driver="d"))))
        self.assertEqual(kept["spec"], dict(accessModes=["ReadWriteOnce"]))

    def test_budget_lines(self):
        x = dict(app="x")
        data = cluster([node(h) for h in "abc"], [pod(f"x{h}", h, labels=x) for h in "abc"], [budget("b", x, 3, 3, 3)])
        t = k8s.text(k8s.audit(data))
        self.assertIn("budget d/b: 3 ready, 3 required. 2 ready without any one of node a, node b, node c\n", t)
        self.assertEqual(t.count("budget d/b"), 2)      # The other is about maintenance.

    def test_same_failure_once(self):
        zone = lambda h: {"topology.kubernetes.io/zone": h}
        data = cluster([node(h, labels=zone(h)) for h in "ab"], [pod("x", "a"), pod("y", "a")])
        r = k8s.audit(data, hosts=dict(a="a", b="b"))
        row, = r["losses"]
        self.assertEqual((row["fails"], row["also"]), ("host", [dict(fails="node", name="a"), dict(fails="zone", name="a")]))
        self.assertIn("host a, also zone (a): all 2", k8s.text(r))

    def test_budget_below_its_minimum(self):
        x = dict(app="x")
        data = cluster([node("a")], [pod("x1", "a", labels=x), pod("x2", "a", labels=x, ready=False)], [budget("b", x, 1, 2, 3)])
        b, = k8s.audit(data)["maintenance"]["budgets"]
        self.assertEqual((b["ready"], b["required"], b["below"], b["always"]), (1, 2, True, False))
        self.assertIn("budget d/b blocks evictions now: 1 ready, 2 required, on a", k8s.text(k8s.audit(data)))

    def test_requests_from_the_usage_file(self):
        data = cluster([node("a"), node("b")], [pod("x", "a"), pod("new", None, cpu="3800m")])
        use = dict(cpu=[0, None], memory=[0, 0])
        verdict = lambda **more: k8s.audit(data, usage={"d/x": use | more})["pending"][0]["verdict"]
        self.assertEqual((verdict(), verdict(requests=dict(cpu=3))), ("fits_now", "fits_now"))
        data = cluster([node("a")], [pod("x", "a", cpu="100m"), pod("new", None, cpu="3800m")])
        self.assertEqual((verdict(), verdict(requests=dict(cpu=3))), ("fits_now", "full"))

    def test_pending(self):
        """Free capacity in pieces, a pod that fits nowhere, and rules that rule out every node."""
        data = cluster([node("a"), node("b")], [pod("x", "a", cpu="1500m"), pod("y", "a", cpu="1"), pod("z", "b", cpu="2"), pod("new", None, cpu="2500m"), pod("huge", None, cpu="5"),
                                                pod("picky", None, nodeSelector=dict(disk="ssd")), pod("small", None, cpu="100m"),
                                                pod("claim", None, resourceClaims=[dict(name="gpu")])])
        r = {x["pod"][2:]: x for x in k8s.audit(data)["pending"]}
        self.assertEqual({v: x["verdict"] for v, x in r.items()}, dict(new="fits_after_moves", huge="full", picky="no node accepts it", small="fits_now", claim="not judged"))
        self.assertEqual(len(r["new"]["moves"]), 1)

    def test_lost_nodes_against_every_arrangement(self):
        g, seen = Random(4), Counter()
        for i in range(150):
            hs = "abcd"[:g.randint(3, 4)]
            nodes = [node(h, cpu=str(g.randint(3, 5)), labels=dict(disk=g.choice(["ssd", "hdd"]))) for h in hs]
            free, pods = {n["metadata"]["name"]: int(n["status"]["allocatable"]["cpu"]) for n in nodes}, []
            for j in range(g.randint(5, 10)):
                h, cpu = g.choice(hs), g.randint(1, 2)
                app = g.choice(["one", "two"])
                away = app == "one" and i % 2
                if free[h] < cpu or away and any(p["spec"]["nodeName"] == h and p["metadata"]["labels"]["app"] == "one" for p in pods):
                    continue
                free[h] -= cpu
                pods.append(pod(f"p{j}", h, g.choice([("ReplicaSet", "web-1")]*5+[("DaemonSet", "ds")]), cpu=str(cpu), labels=dict(app=app), **(
                    dict(affinity=dict(podAntiAffinity=dict(requiredDuringSchedulingIgnoredDuringExecution=[dict(topologyKey=k8s.HOSTNAME, labelSelector=dict(matchLabels=dict(app="one")))])))
                    if away else dict(nodeSelector=dict(disk=nodes[hs.index(h)]["metadata"]["labels"]["disk"])) if g.random() < .2 else {})))
            hosts = {h: g.choice(["k1", "k2", "k3"]) for h in hs}
            r = k8s.audit(cluster(nodes, pods), hosts=hosts)
            got = {x["name"]: x["verdict"] for x in r["room"]}
            for k in set(hosts.values()):
                left = [h for h in hs if hosts[h] != k]
                lost = [p for p in pods if hosts[p["spec"]["nodeName"]] == k and p["metadata"]["ownerReferences"][0]["kind"] != "DaemonSet"]
                pins = {"d/"+p["metadata"]["name"] for p in lost if "disk" in p["spec"].get("nodeSelector", {}) and
                        not any(nodes[hs.index(h)]["metadata"]["labels"]["disk"] == p["spec"]["nodeSelector"]["disk"] for h in left)}
                if left:
                    self.assertEqual({v for v, at in r["pinned"].items() if set(at) <= {h for h in hs if hosts[h] == k}}, pins)
                    lost = [p for p in lost if "d/"+p["metadata"]["name"] not in pins]
                    seen["pinned"] += len(pins)
                want = "fits" if not lost and left else "does not fit" if left else "no node is left"
                for to in itertools.product(left, repeat=len(lost)) if lost else ():
                    on = {h: [p for p in pods if p["spec"]["nodeName"] == h]+[p for p, x in zip(lost, to) if x == h] for h in left}
                    if all(sum(int(p["spec"]["containers"][0]["resources"]["requests"]["cpu"]) for p in on[h]) <= int(nodes[hs.index(h)]["status"]["allocatable"]["cpu"]) and
                           all(p["spec"].get("nodeSelector", {}).get("disk", d) == d for d in [nodes[hs.index(h)]["metadata"]["labels"]["disk"]] for p in on[h]) and
                           not any("affinity" in p["spec"] and q is not p and q["metadata"]["labels"]["app"] == "one" for p in on[h] for q in on[h]) for h in left):
                        want = "fits"
                        break
                self.assertEqual(got.get(k, "fits"), want, (k, hosts, r["room"]))
                seen[want] += 1
        self.assertGreater(min(seen["fits"], seen["does not fit"]), 30, seen)
        self.assertGreater(seen["pinned"], 20, seen)

    def test_command(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            (d/"c.json").write_text(json.dumps(cluster([node("a"), node("b")], [pod("x", "a"), pod("y", "a")])))
            (d/"h.json").write_text(json.dumps(dict(a="k1", b="k2")))
            run = lambda *a: subprocess.run([sys.executable, "-m", "isc_placement.kubernetes", "audit", str(d/"c.json"), "--seconds", "5", *a], capture_output=True, text=True)
            r = run("--hosts", str(d/"h.json"))
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("host k1 (a): all 2 of Deployment d/web", r.stdout)
            self.assertIn("NOT CHECKED", r.stdout)
            self.assertEqual(json.loads(run("--json").stdout)["pods"], 2)
            (d/"h.json").write_text("{}")
            self.assertEqual(run("--hosts", str(d/"h.json")).returncode, 2)


if __name__ == "__main__":
    unittest.main()
