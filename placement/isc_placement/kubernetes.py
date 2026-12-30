"""Audit a Kubernetes cluster: what breaks when a host is lost, where load outgrows requests, and what blocks maintenance. Changes nothing.

`collect` only runs `kubectl get`, and keeps only the fields used here. So no environment variables, commands or annotations.
"""
import argparse
import json
import math
import re
import subprocess
import sys
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
from time import monotonic, time

from . import check, require

KINDS = dict(nodes="nodes", pods="pods", budgets="poddisruptionbudgets.policy", replicasets="replicasets.apps",
             claims="persistentvolumeclaims", volumes="persistentvolumes", namespaces="namespaces")
SUFFIX = dict(n=Fraction(1, 10**9), u=Fraction(1, 10**6), m=Fraction(1, 1000), k=10**3, M=10**6, G=10**9, T=10**12, P=10**15, E=10**18,
              Ki=2**10, Mi=2**20, Gi=2**30, Ti=2**40, Pi=2**50, Ei=2**60)
OPEN = "no other node has that much free, and no moves of other pods that make room were found"
SMALL = 400_000         # Pods times nodes, up to which the solver gets the whole cluster.
HOSTNAME = "kubernetes.io/hostname"
MASTER = ("node-role.kubernetes.io/control-plane", "node-role.kubernetes.io/master", "node-role.kubernetes.io/etcd")


def quantity(x):
    """A Kubernetes quantity such as 250m, 1.5Gi or 1e3, exactly."""
    row = re.fullmatch(r"([+-]?(?:\d+\.?\d*|\.\d+))(?:([eE][+-]?\d+)|(Ki|Mi|Gi|Ti|Pi|Ei|[numkMGTPE]))?", str(x))
    require(row, f"unknown quantity {x!r}")
    return Fraction(row[1]+(row[2] or ""))*(SUFFIX[row[3]] if row[3] else 1)


def kubectl(kind):
    done = subprocess.run(["kubectl", "get", kind, "--all-namespaces", "-o", "json"], capture_output=True, text=True)
    if done.returncode:
        raise RuntimeError(f"kubectl get {kind}: {done.stderr.strip()}")
    return json.loads(done.stdout)["items"]


def pick(row, *keys):
    return {k: row[k] for k in keys if k in row}


def slim(kind, x):
    """The part of an object that the audit reads."""
    meta, spec, status = x["metadata"], x.get("spec", {}), x.get("status", {})
    out = dict(metadata=pick(meta, "name", "namespace", "labels", "deletionTimestamp") | dict(
        ownerReferences=[pick(o, "kind", "name", "controller") for o in meta.get("ownerReferences", ())]))
    if kind == "nodes":
        return out | dict(spec=pick(spec, "taints", "unschedulable"), status=pick(status, "allocatable", "capacity") | dict(
            conditions=[pick(c, "type", "status") for c in status.get("conditions", ())]))
    if kind == "pods":
        def box(c):
            return pick(c, "name", "resources", "restartPolicy") | dict(ports=[pick(p, "hostPort", "protocol") for p in c.get("ports", ()) if p.get("hostPort")])
        return out | dict(
            spec=pick(spec, "nodeName", "nodeSelector", "affinity", "tolerations", "topologySpreadConstraints", "overhead", "resources", "schedulingGates", "resourceClaims") | dict(
                containers=[box(c) for c in spec.get("containers", ())], initContainers=[box(c) for c in spec.get("initContainers", ())],
                volumes=[pick(v, "persistentVolumeClaim", "ephemeral") and {k: pick(y, "claimName") for k, y in v.items() if k in ("persistentVolumeClaim", "ephemeral")} | pick(v, "name")
                         for v in spec.get("volumes", ()) if "persistentVolumeClaim" in v or "ephemeral" in v]),
            status=pick(status, "phase") | dict(conditions=[pick(c, "type", "status", "reason") for c in status.get("conditions", ())]))
    if kind == "budgets":
        return out | dict(spec=pick(spec, "selector", "minAvailable", "maxUnavailable", "unhealthyPodEvictionPolicy"),
                          status=pick(status, "currentHealthy", "desiredHealthy", "disruptionsAllowed", "expectedPods"))
    if kind == "claims":
        return out | dict(spec=pick(spec, "volumeName", "accessModes"))
    return out | dict(spec=pick(spec, "nodeAffinity", "accessModes")) if kind == "volumes" else out


def collect(get=kubectl):
    return {k: [slim(k, x) for x in get(kind)] for k, kind in KINDS.items()}


def chosen(selector, labels):
    """Whether a label selector matches. None matches nothing, and an empty one everything."""
    if selector is None:
        return False
    return all(labels.get(k) == x for k, x in selector.get("matchLabels", {}).items()) and all(
        expression(e, labels) for e in selector.get("matchExpressions", ()))


def expression(e, labels):
    op, x, xs = e["operator"], labels.get(e["key"]), e.get("values", [])
    if op in ("Gt", "Lt"):
        try:
            return int(x) > int(xs[0]) if op == "Gt" else int(x) < int(xs[0])
        except (TypeError, ValueError):
            return False
    require(op in ("In", "NotIn", "Exists", "DoesNotExist"), f"unknown operator {op}")
    return dict(In=x is not None and x in xs, NotIn=x is None or x not in xs, Exists=x is not None, DoesNotExist=x is None)[op]


def on_node(selector, node):
    """A node selector: any of its terms, each of which needs all its expressions. An empty term matches nothing."""
    labels, own = node["metadata"].get("labels", {}), {"metadata.name": node["metadata"]["name"]}
    return any((t.get("matchExpressions") or t.get("matchFields")) and all(expression(e, labels) for e in t.get("matchExpressions") or ()) and
               all(expression(e, own) for e in t.get("matchFields") or ()) for t in selector["nodeSelectorTerms"])


def tolerated(taint, tolerations):
    return any((not t.get("effect") or t["effect"] == taint["effect"]) and (
        t.get("operator", "Equal") == "Exists" and (not t.get("key") or t["key"] == taint["key"]) or
        t.get("operator", "Equal") == "Equal" and t.get("key") == taint["key"] and t.get("value", "") == taint.get("value", "")) for t in tolerations)


def needs(pod):
    """What the scheduler reserves for a pod: {resource: amount}, with CPU in thousandths."""
    def asks(c):
        row = c.get("resources", {})
        return {r: quantity(x) for r, x in ({**row.get("limits", {}), **row.get("requests", {})}).items()}

    def plus(a, b):
        return {r: a.get(r, 0)+b.get(r, 0) for r in a.keys() | b.keys()}

    def most(a, b):
        return {r: max(a.get(r, 0), b.get(r, 0)) for r in a.keys() | b.keys()}
    spec, total, side, first = pod["spec"], {}, {}, {}
    for c in spec.get("initContainers", ()):
        if c.get("restartPolicy") == "Always":      # A sidecar, which keeps running.
            side = plus(side, asks(c))
            first = most(first, side)
        else:
            first = most(first, plus(side, asks(c)))
    for c in spec.get("containers", ()):
        total = plus(total, asks(c))
    total = most(plus(total, side), first)
    if "resources" in spec:     # Set for the pod as a whole.
        total |= asks(spec)
    total = plus(total, {r: quantity(x) for r, x in spec.get("overhead", {}).items()})
    return {r: math.ceil(x*1000) if r == "cpu" else math.ceil(x) for r, x in total.items() if x} | dict(pods=1)


CPU = 'sum by (namespace,pod) (max by (namespace,pod,container) (rate(container_cpu_usage_seconds_total{container!="",container!="POD"}[RATE])))'
MEMORY = 'sum by (namespace,pod) (max by (namespace,pod,container) (container_memory_working_set_bytes{container!="",container!="POD"}))'


# All pods of a node together, minute by minute. Their own peaks come at different times, so adding those up says too much.
NODE_CPU = 'sum by (node) (max by (node,namespace,pod,container) (rate(container_cpu_usage_seconds_total{container!="",container!="POD"}[RATE])))'
NODE_MEMORY = 'sum by (node) (max by (node,namespace,pod,container) (container_memory_working_set_bytes{container!="",container!="POD"}))'
# The same where the container metrics do not say which node they are from.
JOINED = 'sum by (node) (PODS * on (namespace,pod) group_left(node) max by (namespace,pod,node) (kube_pod_info{node!=""}))'


def prometheus(url):
    """query(expression, start, end, step) for a server, such as a port-forward to the cluster's own."""
    from urllib.parse import urlencode, urlsplit
    from urllib.request import urlopen
    require(urlsplit(url).scheme in ("http", "https"), "the address of Prometheus starts with http")

    def query(what, start, end, step):
        with urlopen(url.rstrip("/")+"/api/v1/query_range?"+urlencode(dict(query=what, start=start, end=end, step=step)), timeout=300) as f:
            out = json.load(f)
        require(out.get("status") == "success", f"Prometheus: {out.get('error')}")
        for w in out.get("warnings", ()):
            print("Prometheus:", w, file=sys.stderr)
        return out["data"]["result"]
    return query


def history(query, end, days=7, step=300, scrape=60, add=None):
    """The highest CPU and memory of each pod in every step, and of all pods of each node together, as {"start", "step", "pods", "nodes"}.

    A step has the time of its end. start is that of the first, in seconds since 1970 UTC. It asks for one day at a time.

    With add, an earlier history of the same step, the two become one. New data replaces old for the same time.
    """
    require(type(step) is int and type(scrape) is int and step >= scrape > 0 and days > 0, "bad days, step or scrape")
    end = int(end)//step*step       # So that every run uses the same times.
    start, found, nodes = end-math.ceil(days*86400/step)*step, {}, {}

    def ask(what, begin, last):
        return query(f"max_over_time(({what.replace('RATE', f'{4*scrape}s')})[{step}s:{scrape}s])", begin, last, step)

    def note(table, k, r, row):
        for t, x in row["values"]:
            if math.isfinite(float(x)):
                table.setdefault(k, {}).setdefault(int(float(t)), {})[r] = math.ceil(float(x)*1000-1e-6)/1000 if r == "cpu" else math.ceil(float(x))
    for r, what, whole in ("cpu", CPU, NODE_CPU), ("memory", MEMORY, NODE_MEMORY):
        begin = start+step
        while begin <= end:
            last = min(end, begin+86400//step*step-step) if step < 86400 else begin
            for row in ask(what, begin, last):
                note(found, row["metric"].get("namespace", "")+"/"+row["metric"].get("pod", ""), r, row)
            rows = ask(whole, begin, last)
            if not any(row["metric"].get("node") for row in rows):
                rows = ask(JOINED.replace("PODS", what), begin, last)
            for row in rows:
                if row["metric"].get("node"):
                    note(nodes, row["metric"]["node"], r, row)
            begin = last+step
    if add is not None:
        require(type(add) is dict and add.keys() >= {"start", "step", "pods"} and add["step"] == step, f"the earlier history needs the same step of {step} seconds")
        for table, rows in (found, add["pods"]), (nodes, add.get("nodes", {})):
            for v, row in rows.items():
                for i in range(len(row["cpu"])):
                    old = {r: row[r][i] for r in ("cpu", "memory") if row[r][i] is not None}
                    if old:
                        at = table.setdefault(v, {})
                        at[add["start"]+i*step] = old | at.get(add["start"]+i*step, {})
    times = {t for row in found.values() for t in row}
    require(times, "Prometheus has no data for these metrics and times")
    line = range(min(times), max(times)+step, step)
    pods, nodes = ({v: {r: [row.get(t, {}).get(r) for t in line] for r in ("cpu", "memory")} for v, row in sorted(table.items())} for table in (found, nodes))
    return dict(start=line[0], step=step, pods=pods) | (dict(nodes=nodes) if nodes else {})


def rows_of(usage):
    """The pods of a usage file: either a history with its times, or just {pod: lists}."""
    require(type(usage) is dict, "usage is a table by pod")
    return usage["pods"] if {"start", "step", "pods"} <= usage.keys() <= {"start", "step", "pods", "nodes"} else usage


class Cluster:
    def __init__(self, data, hosts=None, usage=None):
        for k in KINDS:
            require(k in data or k == "namespaces", f"the cluster data has no {k}")
        self.data = data
        self.nodes = {n["metadata"]["name"]: n for n in data["nodes"]}
        require(self.nodes, "the cluster has no nodes")
        self.ready = {h for h, n in self.nodes.items() if any(c["type"] == "Ready" and c["status"] == "True" for c in n["status"]["conditions"])}
        self.room = {h: {r: math.floor(quantity(x)*(1000 if r == "cpu" else 1)) for r, x in n["status"]["allocatable"].items()} for h, n in self.nodes.items()}
        self.pods = {f"{p['metadata']['namespace']}/{p['metadata']['name']}": p for p in data["pods"] if p["status"].get("phase") not in ("Succeeded", "Failed")}
        self.at = {v: p["spec"].get("nodeName") for v, p in self.pods.items()}
        self.need = {v: needs(p) for v, p in self.pods.items()}
        sets = {(x["metadata"]["namespace"], x["metadata"]["name"]): x for x in data["replicasets"]}
        self.owner = {}     # pod -> (kind, namespace/name)
        for v, p in self.pods.items():
            ns, o = p["metadata"]["namespace"], self.boss(p)
            if o and o["kind"] == "ReplicaSet" and (ns, o["name"]) in sets:
                o = self.boss(sets[ns, o["name"]]) or o
            if o and o["kind"] == "Node":       # A static pod, such as etcd-NODE. The same pod on other nodes does the same job.
                self.owner[v] = "static", ns+"/"+p["metadata"]["name"].removesuffix("-"+(self.at[v] or ""))
            else:
                self.owner[v] = (o["kind"], ns+"/"+o["name"]) if o else (None, v)
        self.hosts = hosts
        if hosts is not None:
            require(type(hosts) is dict and all(type(h) is str for h in hosts.values()), "the map of hosts is {node: host}")
            require(self.nodes.keys() <= hosts.keys(), "the map of hosts lacks nodes: "+", ".join(sorted(self.nodes.keys()-hosts.keys())[:5]))
        self.usage, self.steps, self.gaps, self.carried, self.dropped = None, 0, [], 0, []
        self.clock, self.together = None, {}
        if usage is not None:
            entire, usage = usage, rows_of(usage)
            if usage is not entire:
                self.clock = entire["start"], entire["step"]
                require(all(type(x) is int for x in self.clock) and self.clock[1] > 0, "start and step are whole seconds")
            sizes = {len(row[r]) for row in usage.values() for r in ("cpu", "memory") if r in row}
            require(all({"cpu", "memory"} <= row.keys() <= {"cpu", "memory", "requests"} for row in usage.values()) and len(sizes) == 1 and min(sizes) > 0,
                    "usage is {\"namespace/pod\": {\"cpu\": [cores, ...], \"memory\": [bytes, ...]}}, with lists of the same length")
            self.steps = sizes.pop()

            import numpy as np

            def whole(xs, unit):
                xs = np.array([math.nan if x is None else float(x) for x in xs])
                require(not (xs < 0).any(), "usage cannot be negative")
                return np.ceil(np.round(xs*unit, 6))
            rows = {v: [whole(row["cpu"], 1000), whole(row["memory"], 1)] for v, row in usage.items()}
            require(all(len(xs) == self.steps for row in rows.values() for xs in row), "all lists have the same length")
            if usage is not entire:
                for h, row in entire.get("nodes", {}).items():
                    self.together[h] = {r: whole(row[r], unit) for r, unit in (("cpu", 1000), ("memory", 1))}
                    require(all(len(xs) == self.steps for xs in self.together[h].values()), "all lists have the same length")
            self.carried, self.dropped = self.inherit(rows)
            # A step without data counts as no use. Say so where that is most of them.
            self.gaps = sorted(v for v, row in rows.items() if v in self.pods and np.isnan(row[0]).sum() > self.steps/2)
            self.usage = {v: {r: np.nan_to_num(xs).astype(np.int64) for r, xs in zip(("cpu", "memory"), row)} for v, row in rows.items() if v in self.pods}
            del rows
            for v, row in usage.items():
                if v in self.need and "requests" in row:
                    require(all(x >= 0 for x in row["requests"].values()), "requests cannot be negative")
                    self.need[v] |= {r: math.ceil(Fraction(str(x))*(1000 if r == "cpu" else 1)) for r, x in row["requests"].items()}

    def inherit(self, rows):
        """Hand the history of pods that are gone to those that took over from them. Return (how many were used, those that were not).

        The name of a pod says which workload it was of. Each old pod goes to one pod that has no data for most of its time, the latest first.
        """
        import numpy as np
        ends = dict(Deployment=r"-[a-z0-9]{1,10}-[a-z0-9]{5}", ReplicaSet=r"-[a-z0-9]{5}", DaemonSet=r"-[a-z0-9]{5}")
        teams, heirs = {}, {}
        for v, (kind, name) in self.owner.items():
            if kind in ends:
                teams.setdefault(name, (re.compile(re.escape(name)+ends[kind]), []))[1].append(v)
        old = []
        for v, row in rows.items():
            if v not in self.pods:
                parts = v.split("-")
                team = next((t for k in (2, 1) if (t := "-".join(parts[:-k])) in teams and teams[t][0].fullmatch(v)), None)
                seen = np.flatnonzero(~np.isnan(row[0]) | ~np.isnan(row[1]))
                if team is not None and len(seen):
                    old.append((-int(seen[-1]), v, team, seen))
        used = set()
        for _, v, team, seen in sorted(old, key=lambda x: x[:2]):
            free = {}
            for u in teams[team][1]:
                if u not in heirs:
                    heirs[u] = rows[u] if u in rows else [np.full(self.steps, math.nan), np.full(self.steps, math.nan)]
                free[u] = int(np.isnan(heirs[u][0][seen]).sum())
            u = min(free, key=lambda u: (-free[u], u))
            if free[u]*2 > len(seen):
                used.add(v)
                for mine, its in zip(heirs[u], rows[v]):
                    np.copyto(mine, its, where=np.isnan(mine))
        rows.update((u, row) for u, row in heirs.items() if u in rows or not np.isnan(row[0]).all())
        return len(used), sorted(v for v in rows if v not in self.pods and v not in used)

    @staticmethod
    def boss(x):
        return next((o for o in x["metadata"].get("ownerReferences", ()) if o.get("controller")), None)

    def when(self, t):
        """The end of a time step in UTC, if the usage says when it starts."""
        if self.clock is None:
            return None
        return datetime.fromtimestamp(self.clock[0]+t*self.clock[1], timezone.utc).strftime("%Y-%m-%d %H:%M UTC")

    def healthy(self, v):
        return self.at[v] in self.ready and "deletionTimestamp" not in self.pods[v]["metadata"] and any(
            c["type"] == "Ready" and c["status"] == "True" for c in self.pods[v]["status"]["conditions"])

    def wants(self, v, h):
        """Whether pod v may go to node h by the labels it asks for."""
        spec, n = self.pods[v]["spec"], self.nodes[h]
        labels = n["metadata"].get("labels", {})
        must = ((spec.get("affinity") or {}).get("nodeAffinity") or {}).get("requiredDuringSchedulingIgnoredDuringExecution")
        return all(labels.get(k) == x for k, x in (spec.get("nodeSelector") or {}).items()) and (not must or on_node(must, n))

    def bears(self, v, h):
        """Whether pod v tolerates the taints of node h."""
        n = self.nodes[h]
        taints = list(n["spec"].get("taints") or ())
        if n["spec"].get("unschedulable"):
            taints.append(dict(key="node.kubernetes.io/unschedulable", effect="NoSchedule"))
        return all(t["effect"] == "PreferNoSchedule" or tolerated(t, self.pods[v]["spec"].get("tolerations") or ()) for t in taints)

    def bears_all(self, v):
        """Whether pod v tolerates a node that does not answer."""
        return all(tolerated(dict(key="node.kubernetes.io/unreachable", effect=x), self.pods[v]["spec"].get("tolerations") or ()) for x in ("NoSchedule", "NoExecute"))

    def allows(self, v, h):
        """Whether node h accepts pod v by its labels, taints and volumes. What depends on other pods comes on top."""
        return h in self.ready and self.wants(v, h) and self.bears(v, h) and all(on_node(x, self.nodes[h]) for x in self.binds[v])

    def movable(self, v):
        return self.owner[v][0] not in ("DaemonSet", "static", None) and v not in self.unknown and "deletionTimestamp" not in self.pods[v]["metadata"]

    def rules(self):
        """Read the rules between pods. Sets `board`, and `unknown`: pods with a rule that is not supported.

        For the solver, it sets who may not share a node with whom, and `odd`: pods with a rule that the solver has no form for.
        """
        from .board import Board
        claims = {(x["metadata"]["namespace"], x["metadata"]["name"]): x["spec"].get("volumeName") for x in self.data["claims"]}
        volumes = {x["metadata"]["name"]: x["spec"] for x in self.data["volumes"]}
        self.stored, self.modeless, users = set(), set(), {}     # Pods with volumes, those with no known access mode, and who uses each volume that one node at a time can have.
        self.binds, self.unknown, self.odd, self.apart = {v: [] for v in self.pods}, {}, {}, set()
        for v, p in self.pods.items():
            ns, spec = p["metadata"]["namespace"], p["spec"]
            for x in spec.get("volumes", ()):
                claim = x.get("persistentVolumeClaim", {}).get("claimName") or p["metadata"]["name"]+"-"+x["name"]
                volume = volumes.get(claims.get((ns, claim)))
                if volume is None:
                    self.unknown[v] = "a volume that is not there yet"
                    continue
                self.stored.add(v)
                modes = volume.get("accessModes")
                if not modes:
                    self.modeless.add(v)
                elif not {"ReadWriteMany", "ReadOnlyMany"} & set(modes):
                    users.setdefault((ns, claim), set()).add(v)
                if volume.get("nodeAffinity", {}).get("required"):
                    self.binds[v].append(volume["nodeAffinity"]["required"])
            if spec.get("resourceClaims"):
                self.unknown[v] = "a claim for devices"
            kinds = spec.get("affinity") or {}
            if "namespaces" not in self.data and any(t.get("namespaceSelector") for k in ("podAffinity", "podAntiAffinity")
                                                     for t in (kinds.get(k) or {}).get("requiredDuringSchedulingIgnoredDuringExecution") or ()):
                self.unknown[v] = "a rule about namespaces by label, which this file does not have. Collect it again"
        # Where such pods run on several nodes now, that rule does not bind them.
        self.apart_now = sorted({v for vs in users.values() if len({self.at[v] for v in vs}-{None}) > 1 for v in vs})
        self.sharing = sorted({v for vs in users.values() if len(vs) > 1 for v in vs}-set(self.apart_now))
        b = self.board = Board(self)
        ids, n = b.domain(HOSTNAME)
        unique = n == len(self.nodes)
        for v in self.pods:
            if b.spread[v]:
                self.odd[v] = "a required spread over nodes or zones"
            if b.near[v]:
                self.odd[v] = "a rule to be near other pods"
            if any(key != HOSTNAME or not unique for _, key in b.away[v]):
                self.odd[v] = "a rule to be away from other pods that goes beyond nodes"
        for v in self.pods:
            for t in b.facing[v]:
                if t[1] != HOSTNAME or not unique:
                    self.odd.setdefault(v, "a pod that has to be away from it, beyond nodes")
        self.odd |= self.unknown
        if len(self.pods)*len(self.nodes) <= SMALL:
            self.apart = self.pairs(self.pods)

    def pairs(self, pods):
        """Which of these pods may not share a node."""
        b, out, ports = self.board, set(), {}
        hit = {}
        for v in pods:
            for m in b.hits[v]:
                hit.setdefault(m, []).append(v)
            for x in b.held[v]:
                ports.setdefault(x, []).append(v)
        for v in pods:
            for m, key in b.away[v]:
                if key == HOSTNAME:
                    out |= {(min(u, v), max(u, v)) for u in hit.get(m, ()) if u != v}
        for vs in ports.values():
            out |= {(u, v) for u in vs for v in vs if u < v}
        return out

    def snapshot(self, gone=(), pods=None, load=None, fine=()):
        """(Snapshot, pods that it leaves out). Pods on nodes that are gone, and pending ones in `pods`, look for a node.

        load is the share of a node that real use may reach at any time step. A plan then has to get below it everywhere but on the nodes in fine,
        which only have to get no worse.
        """
        nodes, vms, out = sorted(self.ready-set(gone)), {}, {}
        require(nodes, "no node is left")
        known = sorted({r for h in nodes for r in self.room[h]})
        for v, h in self.at.items():
            kind = self.owner[v][0]
            if h in nodes:
                stays = kind in ("DaemonSet", "static", None) or v in self.odd or "deletionTimestamp" in self.pods[v]["metadata"]
                where = [h] if stays else sorted({h} | {g for g in nodes if self.allows(v, g)})
            elif h in gone and kind not in ("DaemonSet", "static", None) or h is None and v in (pods or ()):
                if v in self.odd:
                    out[v] = self.odd[v]
                    continue
                where = [g for g in nodes if self.allows(v, g)]
            else:
                continue
            lack = [r for r in self.need[v] if r not in known]
            if lack:
                out[v] = f"no node has {lack[0]}"
                continue
            demand = {r: self.need[v].get(r, 0) for r in known}
            if load is not None:
                row = self.usage.get(v) or {r: [self.need[v].get(r, 0)]*self.steps for r in ("cpu", "memory")}
                demand |= {r+" used": xs if type(xs) is list else xs.tolist() for r, xs in row.items()}
            vms[v] = dict(service=v, demand=demand, eligible=where) | (dict(current=h) if h in nodes else {})
        hosts = {h: {r: self.room[h].get(r, 0) for r in known} | ({r+" used": str(Fraction(math.floor(self.room[h][r]*load))) for r in ("cpu", "memory")}
                 if load is not None else {}) for h in nodes}
        apart = [p for p in sorted(self.apart) if p[0] in vms and p[1] in vms]
        if load is not None:        # Only the load has to get better. What else is over its limit may stay so.
            apart = [p for p in apart if self.at[p[0]] != self.at[p[1]]]
            for h in nodes:
                for r in known:
                    hosts[h][r] = max(hosts[h][r], sum(x["demand"][r] for x in vms.values() if x["current"] == h))
                for r in ("cpu used", "memory used") if h in fine else ():
                    now = max(map(sum, zip(*(x["demand"][r] for x in vms.values() if x["current"] == h))), default=0)
                    hosts[h][r] = str(max(Fraction(hosts[h][r]), now))
        return dict(hosts=hosts, vms=vms, apart=[list(p) for p in apart], existing_violations="no_worse" if load is None else "forbid"), out

    def groups(self):
        """{what fails: its nodes}: every node, every physical host and every zone, if there are several."""
        out = {("node", h): [h] for h in self.nodes}
        for h, g in (self.hosts or {}).items():
            if h in self.nodes:
                out.setdefault(("host", g), []).append(h)
        zones = {}
        for h, n in self.nodes.items():
            z = n["metadata"].get("labels", {}).get("topology.kubernetes.io/zone")
            if z:
                zones.setdefault(("zone", z), []).append(h)
        return out | (zones if len(zones) > 1 else {})


def losses(c):
    """What each failure takes down at once: groups of pods, control plane members, and budgets that it breaks."""
    size, on, found = Counter(), {h: Counter() for h in c.nodes}, []
    for v, team in c.owner.items():
        if team[0] not in (None, "DaemonSet", "Job") and c.healthy(v):
            size[team] += 1
            on[c.at[v]][team] += 1
    now, kept = Counter(), {h: Counter() for h in c.nodes}
    for i, vs in enumerate(guarded(c)):
        for v in vs:
            if c.healthy(v):
                now[i] += 1
                kept[c.at[v]][i] += 1
    same = {}       # Where every node is a host and a zone of its own, say it once.
    for k, nodes in sorted(c.groups().items()):
        same.setdefault(frozenset(nodes), []).append(k)
    masters = {h for h in c.ready if any(k in c.nodes[h]["metadata"].get("labels", {}) for k in MASTER)}
    for nodes, ((what, name), *more) in sorted(same.items(), key=lambda x: x[1]):
        row = dict(fails=what, name=name, nodes=sorted(nodes)) | (dict(also=[dict(fails=x, name=y) for x, y in more]) if more else {}) | dict(all_replicas=[], majority=[], budgets=[])
        hits, less = Counter(), Counter()
        for h in nodes:
            hits.update(on[h])
            less.update(kept[h])
        for (kind, team), hit in sorted(hits.items()):
            n = size[kind, team]
            if n > 1 and hit == n:
                row["all_replicas"].append(dict(kind=kind, name=team, lost=hit, of=n))
            elif kind in ("StatefulSet", "static") and n > 2 and n-hit < n//2+1:
                row["majority"].append(dict(kind=kind, name=team, lost=hit, of=n))
        hit = len(masters & nodes)
        if len(masters) > 2 and len(masters)-hit < len(masters)//2+1:
            row["majority"].append(dict(kind="control plane nodes", name="", lost=hit, of=len(masters)))
        for i in sorted(less):
            b = c.data["budgets"][i]
            need = b["status"].get("desiredHealthy", 0)
            if now[i]-less[i] < need <= now[i]:
                row["budgets"].append(dict(name=f"{b['metadata']['namespace']}/{b['metadata']['name']}", ready=now[i], left=now[i]-less[i], needs=need))
        if row["all_replicas"] or row["majority"] or row["budgets"]:
            found.append(row)
    return found


def guarded(c):
    """The pods of each budget."""
    spaces, out = {}, []
    for v, p in c.pods.items():
        spaces.setdefault(p["metadata"]["namespace"], []).append((v, p["metadata"].get("labels", {})))
    for b in c.data["budgets"]:
        what = b["spec"].get("selector")
        out.append([v for v, labels in spaces.get(b["metadata"]["namespace"], ()) if chosen(what, labels)])
    return out


def blocked(c):
    """Budgets under which no pod can ever be evicted, or not now, and pods that two budgets guard, which cannot be evicted at all."""
    out, count = [], Counter()
    for b, vs in zip(c.data["budgets"], guarded(c)):
        s = b["status"]
        count.update(vs)
        if vs and s.get("disruptionsAllowed", 0) == 0:
            ready, required = s.get("currentHealthy", 0), s.get("desiredHealthy", 0)
            never = s.get("expectedPods", 0) <= required
            out.append(dict(name=f"{b['metadata']['namespace']}/{b['metadata']['name']}", pods=len(vs), nodes=sorted({c.at[v] for v in vs if c.at[v]}),
                            ready=ready, required=required, below=ready < required, always=never, why="it allows no eviction even when every pod is ready" if never else
                            "fewer pods are ready than it requires" if ready < required else "no more pods are ready than it requires") | (
                                dict(not_ready_can_go=True) if b["spec"].get("unhealthyPodEvictionPolicy") == "AlwaysAllow" else {}))
    return dict(budgets=out, two_budgets=sorted(v for v, n in count.items() if n > 1))


def plain(row):
    """Amounts for a person: {resource: "1.5 CPU"}."""
    return {r: f"{x/1000:g} CPU" if r == "cpu" else f"{x/2**30:.3g} GiB" if r == "memory" or r.endswith("storage") else f"{x} {r}" for r, x in row.items()}


def accepting(b, v):
    """Nodes that accept a pod but for what it requests, as far as no other pod can change it. Required spread and being near others can change, so they are left out."""
    ok = b.static(v).copy()
    for m, key in b.away[v]:
        ok &= ~b.taken(b.counts[m], key)
    for t in b.facing[v]:
        ok &= ~b.taken(b.carried[t], t[1])
    for x in b.held[v]:
        ok &= b.ports[x] == 0
    return ok


def fewest(c, v):
    """How many pods have to leave a node at least before pod v has room, on the best node for that. None if even all that can move are not enough."""
    import numpy as np
    b, best = c.board, None
    need, asks = b.need[v], b.need[v] > 0
    fine = accepting(b, v)
    for i in np.flatnonzero(b.static(v) & (b.size[:, asks] >= need[asks]).all(axis=1)).tolist():
        lack = np.maximum(need-b.free[i], 0)*asks
        n, sizes = 0 if fine[i] else 1, [b.need[u] for u in b.on[i] if c.movable(u)]
        for r in np.flatnonzero(lack):
            total = np.cumsum(sorted((int(x[r]) for x in sizes), reverse=True))
            k = int(np.searchsorted(total, lack[r]))+1
            n = max(n, k) if k <= len(total) else None
            if n is None:
                break
        if n is not None and n <= len(sizes) and (best is None or n < best):
            best = n
    return best


def make_room(c, v, gone, seconds):
    """fit() for pod v alone once these nodes are gone. Other pods may move, but none that was on those nodes counts."""
    from .fit import fit
    s, _ = c.snapshot(gone=gone, pods=[v])
    s["vms"] = {u: x for u, x in s["vms"].items() if u == v or "current" in x}
    vm = s["vms"].pop(v)
    # fit() names the request itself, so say who it has to be apart from by nodes that have none of them.
    foes = {x for p in c.apart if v in p for x in p if x != v}
    vm["eligible"] = [h for h in vm["eligible"] if not any(c.at.get(u) == h for u in foes)]
    for u in foes & s["vms"].keys():
        s["vms"][u]["eligible"] = [s["vms"][u]["current"]]
    s["apart"] = [p for p in s["apart"] if v not in p and p[0] in s["vms"] and p[1] in s["vms"]]
    if not vm["eligible"]:
        return dict(verdict="full")
    r = fit(s, vm, seconds)
    if "plan" in r:
        r["steps"] = [dict(pod=x["vm"], to=x["to"]) for x in r["plan"]["steps"] if x["vm"] != r["vm"]]
        r["then"] = r["plan"]["assign"][r["vm"]]
    return r


def misfits(c, lost):
    """Lost pods that no node has room for even alone: what each requests, the most that is free, and moves of others that make room for it alone."""
    import numpy as np
    b, out = c.board, []
    for v in lost:
        ok, asks = accepting(b, v), np.flatnonzero(b.need[v])
        if not ok.any():
            out.append(dict(pod=v, why="the rules between pods forbid every other node"))
        elif not (ok & b.room(v)).any():
            nodes, need = np.flatnonzero(ok), b.need[v][asks]
            free = np.maximum(b.free[nodes][:, asks], 0)
            i = int((np.maximum(need-free, 0)/need).max(axis=1).argmin())       # The node that comes closest.
            short = [k for k in range(len(asks)) if free[i][k] < need[k]]
            row = dict(pod=v, requests={b.resources[asks[k]]: int(need[k]) for k in short}, most_free={b.resources[asks[k]]: int(free[:, k].max()) for k in short},
                       closest=b.names[nodes[i]], closest_free={b.resources[asks[k]]: int(free[i][k]) for k in short})
            if not (b.size[nodes][:, asks] >= need).all(axis=1).any():
                row["why"] = "it requests more than any other node that accepts it has in all"
            elif (least := fewest(c, v)) is None:
                row["why"] = "no other node has that much free, not even without all the pods that can move"
            elif found := shift(c, v, tries(least)):
                row |= dict(why="other pods have to move first", moves=[dict(pod=u, to=h) for u, h in found[0]], then=found[1], moves_at_least=least)
            else:
                row |= dict(why=OPEN, moves_at_least=least)
            out.append(row)
    return out


def tries(least):
    """The most single moves to try where at least this many are needed."""
    return max(4, min(least+2, 20))


def search_on(c, room, until):
    """Let the solver look for moves for the pods that single moves made no room for, or for fewer moves, one pod at a time.

    What one does not use goes to the others. Those that are still open get another turn, as long as that gives them more time than before.
    """
    if len(c.pods)*len(c.nodes) > SMALL:
        return
    groups = c.groups()

    def open_(x):
        return x["pod"] not in c.odd and (x["why"] == OPEN or "moves" in x and x["moves_at_least"] < len(x["moves"]))
    todo, had, turned = [(row, x) for row in room for x in row.get("too_big", ()) if open_(x)], {}, True
    while turned:
        turned = False
        now = [(row, x) for row, x in todo if open_(x)]
        for k, (row, x) in enumerate(now):
            share = (until-monotonic())/(len(now)-k)
            if share <= max(.05, 1.5*had.get(id(x), 0)):
                continue
            had[id(x)], turned = share, True
            look(c, x, groups[row["fails"], row["name"]], share)
    for row in {id(row): row for row, _ in todo}.values():
        row["reason"] = reasons(row["too_big"])


def look(c, x, gone, seconds):
    """What the solver says about moves that make room for one pod. It never makes the answer worse."""
    r = make_room(c, x["pod"], gone, seconds)
    x["moves_at_least"] = max(x["moves_at_least"], math.ceil(Fraction(r.get("cost_at_least", 0))))
    if "steps" in r:
        if "moves" not in x or len(r["steps"]) < len(x["moves"]):
            x |= dict(why="other pods have to move first", moves=r["steps"], then=r["then"])
        if r["lowest_cost"]:
            x["moves_at_least"] = len(r["steps"])
    elif "moves" in x:
        pass
    elif r["verdict"] == "full":
        x["why"] = "no other node has that much free, and no moves of other pods make room"+(", with those under kept_in_place where they are" if c.odd else "")
        del x["moves_at_least"]
    elif r["verdict"] == "no_order":
        x["why"] = "no other node has that much free. Moving others would make room, but in no order of single moves"


def reasons(big):
    return "; ".join(map(sentence, big[:5]))+(f"; and {len(big)-5} more" if len(big) > 5 else "")


def sentence(x):
    """What misfits() found about one pod."""
    if "requests" not in x:
        return f"{x['pod']}: {x['why']}"
    need, free, there = (plain(x[k]) for k in ("requests", "most_free", "closest_free"))
    return f"{x['pod']} requests {', '.join(need.values())}, and the most free on one node is {', '.join(free.values())}" + (
        f" (closest is {x['closest']} with {', '.join(there.values())})")+f": {x['why']}"+(
            f" ({len(x['moves'])}, and {'no fewer do' if len(x['moves']) == x['moves_at_least'] else 'at least '+str(x['moves_at_least'])})" if "moves" in x else
            f". At least {x['moves_at_least']} would have to" if "moves_at_least" in x else "")


def after(c, lost, others, until):
    """Whether these pods find nodes. Those that fit nowhere are named, and the rest is judged without them."""
    big = misfits(c, lost)
    if not big:
        return together(c, lost, others, until)
    names = {x["pod"] for x in big}
    rest = [v for v in lost if v not in names]
    return dict(verdict="does not fit", too_big=big, reason=reasons(big),
                others=together(c, rest, others, until) | dict(pods=len(rest)) if rest else dict(pods=0))


def together(c, lost, others, until):
    """Whether these pods, which are off the board, find nodes when the scheduler places one at a time and no other pod moves."""
    from .board import Promise
    b = c.board
    stuck = Promise(b, lost, others).all()
    if not stuck:
        return dict(verdict="fits", order="any")
    runs = b.tries(lost)
    good, bad = next((how for s, how in runs if not s), None), next(((s, how) for s, how in runs if s), None)
    if good:
        return dict(verdict="fits", order="depends", works=good, fails=bad[1], stuck=bad[0]) if bad else dict(verdict="fits", order="not proven", no_promise=stuck)
    row = dict(stuck=bad[0])
    if any(b.spread[v] for v in bad[0]):        # The lost nodes still count as empty places, until someone deletes them.
        closed = [i for i in range(len(b.names)) if not b.open[i] and b.names[i] in c.ready]
        b.listed[closed] = False
        freed = any(not s for s, _ in b.tries(lost))
        b.listed[closed] = True
        if freed:
            return row | dict(verdict="fits once the lost nodes are deleted", reason="until then they count as empty for the required spread of "+", ".join(bad[0][:5]))
    return row | settle(c, lost, max(0, until-monotonic()))


def settle(c, lost, seconds):
    """Ask the solver. It gets a simpler problem, which leaves out rules that it has no form for. So "does not fit" holds, and a plan is tried on the board."""
    import numpy as np
    from .solve import propose
    b, vms = c.board, {}
    for v in lost:
        ok = accepting(b, v) & b.room(v)
        vms[v] = dict(service=v, demand=dict(zip(b.resources, b.need[v].tolist())), eligible=[b.names[i] for i in np.flatnonzero(ok)])
    if len(lost)*len(b.names) > SMALL:
        return dict(verdict="undecided", reason="no order that was tried works, and this is too large for the solver")
    used = {h for x in vms.values() for h in x["eligible"]}
    hosts = {h: dict(zip(b.resources, np.maximum(b.free[b.index[h]], 0).tolist())) for h in sorted(used)}
    unique = b.domain(HOSTNAME)[1] == len(b.names)
    r = propose(dict(hosts=hosts, vms=vms, apart=[list(p) for p in sorted(c.pairs(lost))] if unique else []), seconds)
    if "plan" not in r:
        return dict(verdict="does not fit" if r["status"].startswith("infeasible") else "undecided", reason=r.get("reason", ""))
    to = r["plan"]["assign"]
    left, again = sorted(lost), True
    while left and again:       # In any order that works, as some pods have to follow others.
        again = False
        for v in list(left):
            i = b.index[to[v]]
            if b.mask(v)[i]:
                b.put(v, i)
                left.remove(v)
                again = True
    for v in lost:
        if v in b.at:
            b.take(v)
    if left:
        return dict(verdict="undecided", reason="there is room, but not found within the rules between pods of "+", ".join(left[:5]))
    return dict(verdict="fits", order="depends", works="a plan of the solver", fails="every order that was tried")


def room_after(c, seconds):
    """Whether the pods of each failed node or host have room by their requests on the others, if no other pod moves.

    Return (what was found, how many failures were tried, {pod that may only run on the nodes that fail: those nodes}).
    """
    out, until, pinned = [], monotonic()+seconds, {}
    todo = [(k, nodes) for k, nodes in sorted(c.groups().items()) if k[0] != "zone" and (k[0] == "host" or c.hosts is None) and set(nodes) & c.ready]
    for (what, name), nodes in todo:
        row = dict(fails=what, name=name)
        if not c.ready-set(nodes):
            out.append(row | dict(verdict="no node is left"))
            continue
        gone = c.board.lose(nodes)
        lost = [v for v, _ in gone[0] if c.owner[v][0] not in ("DaemonSet", "static", None)]
        skipped = {v: c.unknown[v] for v in lost if v in c.unknown}
        lost = [v for v in lost if v not in skipped]
        stay = [v for v in lost if not c.board.static(v).any()]
        for v in stay:
            pinned[v] = [h for h, ok in zip(c.board.names, c.board.fixed[c.board.kinds[v]]) if ok]
        lost = [v for v in lost if v not in stay]
        if stay:
            row["pinned"] = stay
        if lost:
            row |= dict(pods=len(lost)) | after(c, lost, list(skipped), min(until, monotonic()+max(5, seconds/4)))
        if skipped:
            row = dict(verdict="fits", order="any") | row | dict(not_judged=skipped)
        c.board.back(gone)
        if "verdict" in row and (skipped or row.get("order") != "any"):
            out.append(row)
    return out, len(todo), pinned


def heat(c, limit, seconds):
    """Nodes whose real use goes over a share of what they have, the pods behind it, and whether moving pods would do."""
    import numpy as np

    from .series import propose_series
    hot, b, flagged = [], c.board, set()
    for h in sorted(c.ready):
        vs = sorted(b.on[b.index[h]])
        for r in ("cpu", "memory"):
            rows = {v: c.usage[v][r] for v in vs if v in c.usage}
            alone = sum(rows.values()) if rows else None
            total = alone       # Each pod's own peak in a step added up, or what the node had, where that is known.
            if h in c.together:
                total = np.where(np.isnan(c.together[h][r]), 0 if alone is None else alone, c.together[h][r])
            if total is not None and total.max() > c.room[h][r]*limit:
                flagged.add(h)
                t = int(total.argmax())
                top = int(total[t])
                over = sorted(((int(xs[t])-c.need[v].get(r, 0), v) for v, xs in rows.items() if xs[t] > c.need[v].get(r, 0)), reverse=True)
                hot.append(dict(node=h, resource=r, share=round(top/c.room[h][r], 3) if c.room[h][r] else None, time_step=t, **(dict(time=c.when(t)) if c.clock else {}),
                                measured="node" if h in c.together and not np.isnan(c.together[h][r][t]) else "pods added up", pods_now=round(int(alone.max())/c.room[h][r], 3) if rows and c.room[h][r] else None,
                                requested=round(sum(c.need[v].get(r, 0) for v in vs)/c.room[h][r], 3) if c.room[h][r] else None,
                                over_request=[dict(pod=v, used=int(c.usage[v][r][t]), requested=c.need[v].get(r, 0)) for _, v in over[:5]]))
    out = dict(nodes=hot, limit=float(limit), no_history=sorted(v for v, h in c.at.items() if h in c.ready and v not in c.usage))
    if hot:
        fine = c.ready & c.together.keys()-flagged
        moves, why = cool(c, limit, fine)
        if moves == []:
            return out | dict(moving_pods="is not needed", reason="the pods that are there now stay below the limit together. The load was of pods that have gone or moved since")
        if moves is not None:
            return out | dict(moving_pods="is enough", moves=moves)
        if why:
            return out | dict(moving_pods="is not enough", reason=why)
        if len(c.pods)*len(c.nodes) > SMALL:
            return out | dict(moving_pods="undecided", reason="single moves were not enough, and this is too large for the solver")
        s, _ = c.snapshot(load=limit, fine=fine)
        r = propose_series(s, seconds, executable=True)
        out["moving_pods"] = "is enough" if "plan" in r else "is not enough" if r["status"].startswith("infeasible") else "undecided"
        if "plan" in r:
            out["moves"] = [dict(pod=x["vm"], to=x["to"]) for x in r["plan"]["steps"]]
        else:
            out["reason"] = r.get("reason", "")
    return out


def cool(c, limit, fine=()):
    """(Moves one after another that bring every node below the limit, None), or (None, why nothing can or None if that is open).

    It adds up the highest use of each pod in a step, which is on the safe side. Nodes in fine were measured to be below the limit, so they only have to get no worse.
    """
    import numpy as np
    b, names = c.board, ("cpu", "memory")

    class Use(dict):        # Made when asked for, as all together can be large.
        def __missing__(self, v):
            return np.array([c.usage[v][r] for r in names]) if v in c.usage else np.array([[c.need[v].get(r, 0)]*c.steps for r in names])
    use = Use()
    top = np.array([[math.floor(c.room[h].get(r, 0)*limit) for r in names] for h in b.names])[:, :, None]
    load = np.zeros((len(b.names), 2, c.steps), dtype=np.int64)
    for v, i in b.at.items():
        load[i] += use[v]
    top = np.repeat(top, c.steps, axis=2)
    for h in fine:
        i = b.index[h]
        top[i] = np.maximum(top[i], load[i].max(axis=1)[:, None])
    total, most = load[b.open].sum(axis=0), top[b.open].sum(axis=0)
    if (total > most).any():
        r, t = np.argwhere(total > most)[0]
        return None, f"all nodes together use more {names[r]} than the limit allows at {c.when(t) or f'time step {t}'}, if the pods peak at the same moment of that step"
    share = (load/np.maximum(top, 1)).max(axis=(1, 2))
    moves, start = [], dict(b.at)
    while True:
        i = int(np.where(b.open, share, 0).argmax())
        if not (load[i] > top[i]).any():
            break
        r, t = np.unravel_index((load[i]/np.maximum(top[i], 1)).argmax(), load[i].shape)
        done = False
        for v in sorted((v for v in b.on[i] if c.movable(v)), key=lambda v: (-int(use[v][r, t]), v))[:60]:
            b.take(v)
            nodes = np.flatnonzero(b.mask(v))
            nodes = nodes[nodes != i]
            nodes = nodes[np.argsort(share[nodes], kind="stable")][:64]
            grown = load[nodes]+use[v]
            fits = np.flatnonzero((grown <= top[nodes]).all(axis=(1, 2)))
            if len(fits) and use[v][r, t] > 0:
                j = int(nodes[fits[(grown[fits]/np.maximum(top[nodes[fits]], 1)).max(axis=(1, 2)).argmin()]])
                b.put(v, j)
                load[i] -= use[v]
                load[j] += use[v]
                for k in i, j:
                    share[k] = (load[k]/np.maximum(top[k], 1)).max()
                moves.append(dict(pod=v, to=b.names[j]))
                done = True
                break
            b.put(v, i)
        if not done:
            moves = None
            break
    for v, i in start.items():
        if b.at[v] != i:
            b.take(v)
            b.put(v, i)
    return moves, None


def shift(c, v, most=4):
    """Up to `most` single moves that make room for pod v on some node, as [(pod, node)] and that node, or None."""
    import numpy as np
    b = c.board
    need, asks = b.need[v], b.need[v] > 0
    short = np.maximum(need-b.free, 0)[:, asks]/np.maximum(b.size, 1)[:, asks]
    nodes = np.flatnonzero(b.rules(v) & (b.size[:, asks] >= need[asks]).all(axis=1))
    for i in nodes[np.argsort(short[nodes].sum(axis=1), kind="stable")][:200].tolist():
        moves, left = [], [u for u in b.on[i] if c.movable(u)]
        while len(moves) < most and not b.room(v)[i]:
            lack = np.maximum(need-b.free[i], 0)*asks
            # The smallest that is enough, or else the one that helps most.
            left.sort(key=lambda u: (not (b.need[u] >= lack).all(), b.share(u)*(1 if (b.need[u] >= lack).all() else -1), u))
            for u in left:
                b.take(u)
                to = np.flatnonzero(b.mask(u))
                to = to[to != i]
                if len(to) and (b.need[u][lack > 0] > 0).any():
                    b.put(u, b.tight(u, to))
                    moves.append((u, b.names[b.at[u]]))
                    left.remove(u)
                    break
                b.put(u, i)
            else:
                break
        good = bool(b.mask(v)[i])
        for u, _ in reversed(moves):
            b.take(u)
            b.put(u, i)
        if good:
            return moves, b.names[i]
    return None


def waiting(c, seconds):
    """Pods without a node: whether one has room, whether moving others would make room, or neither."""
    out, b = [], c.board
    todo = [v for v, h in c.at.items() if h is None and not c.pods[v]["spec"].get("schedulingGates")]
    until, seen = monotonic()+seconds, {}
    for k, v in enumerate(todo):
        def add(verdict, **more):
            out.append(dict(pod=v, verdict=verdict) | more)
        if v in c.unknown:
            add("not judged", reason=c.unknown[v])
            continue
        # Copies of a pod get the same answer.
        sign = b.need[v].tobytes(), b.static(v).tobytes(), b.away[v], b.near[v], b.spread[v], b.hits[v], b.held[v], c.owner[v]
        if c.owner[v][0] and sign in seen:
            out.append(seen[sign] | dict(pod=v))
            continue
        asks = b.need[v] > 0
        if not b.static(v).any():
            add("no node accepts it", reason="labels, taints or volumes rule out every node")
        elif b.mask(v).any():
            add("fits_now")
        elif not ((b.size[:, asks] >= b.need[v][asks]).all(axis=1) & b.static(v)).any():
            add("full", reason="it asks for more than any node that accepts it has in all")
        elif not b.rules(v).any():
            add("no node accepts it", reason="on every node that would, the rules between pods forbid it")
        elif (least := fewest(c, v)) is None:
            add("full", reason="no node has that much free, not even without all the pods that can move")
        elif found := shift(c, v, tries(least)):
            add("fits_after_moves", moves=[dict(pod=u, to=h) for u, h in found[0]])
        elif v in c.odd or len(c.pods)*len(c.nodes) > SMALL:
            add("undecided", reason=f"no single moves that make room were found. At least {least} would be needed")
        else:
            r = make_room(c, v, (), max(0, until-monotonic())/(len(todo)-k))
            add(r["verdict"], **(dict(moves=r["steps"]) if "steps" in r else {}),
                **(dict(reason=r["reason"]) if r.get("reason") else {}))
        seen[sign] = out[-1]
    return out


def audit(data, *, hosts=None, usage=None, limit="0.9", seconds=60):
    """The whole report. hosts is {node: physical host}, and usage {"namespace/pod": {"cpu": [cores], "memory": [bytes]}}."""
    limit = Fraction(str(limit))
    require(0 < limit <= 1, "bad limit")
    until = monotonic()+seconds
    c = Cluster(data, hosts, usage)
    c.rules()
    lacks, tried, pinned = room_after(c, seconds/3)
    out = dict(nodes=len(c.nodes), not_ready=sorted(c.nodes.keys()-c.ready), pods=len(c.pods), losses=losses(c), room=[x for x in lacks if x["verdict"] != "fits"],
               order=[x for x in lacks if x["verdict"] == "fits"], failures_tried=tried, pinned=dict(sorted(pinned.items())),
               maintenance=blocked(c), pending=waiting(c, seconds/3), not_checked=[])
    say = out["not_checked"].append
    if usage is not None:
        say("System processes outside of pods. The load of nodes here covers pods only, so what a node reports itself is higher")
        out["heat"] = heat(c, limit, max(1, min(seconds/3, until-monotonic())))
        if out["heat"]["no_history"]:
            say("Pods without usage history count with their requests when pods are moved"+(", and are left out of the load of nodes" if not c.together else ""))
        if not c.ready <= c.together.keys() or any((x != x).any() for row in c.together.values() for x in row.values()):
            say("The usage has no totals for "+("any node" if not c.together else "some nodes or times")+", so the highest use of each pod in a time step is added up. That can be more than the node ever had")
    else:
        say("Real load, as there is no usage history (--usage)")
    if c.gaps:
        out["short_history"] = c.gaps
        say(f"{len(c.gaps)} pods have usage data for less than half of the time steps. The other steps count as no use")
    if usage is not None:
        if c.carried:
            out["history_from_replaced_pods"] = c.carried
            say(f"The history of {c.carried} pods that are gone counts for the pods of the same workload that took over from them, on the nodes of those")
        if c.dropped:
            say(f"{len(c.dropped)} pods in the usage history are gone and no pod took over from them. Their use is not counted, so past load can have been higher")
    if hosts is None:
        say("Which nodes share a physical host, as there is no map (--hosts). One failure may take down more than shown")
    if c.odd:
        out["kept_in_place"] = dict(sorted(c.odd.items()))
        say("Pods under kept_in_place have a rule that the solver has no form for. Its answers \"is not enough\" and \"full\" hold with them where they are")
    if c.unknown:
        say("Pods with volumes that are not there yet or claims for devices: "+", ".join(sorted(c.unknown)[:10]))
    for what, vs in {"How many volumes a node can attach": c.stored, "Whether volumes can be used on two nodes at once, as the file has no access modes for them. Collect it again": c.modeless,
                     "That pods which share a volume for one node at a time stay together": c.sharing}.items():
        if vs:
            say(f"{what}. This is about {len(vs)} pods: {listed(sorted(vs), 10)}. All are under volumes_not_checked")
    if c.stored:
        out["volumes_not_checked"] = dict(attach_limits=sorted(c.stored), access_modes=sorted(c.modeless), shared=c.sharing, shared_on_several_nodes=c.apart_now)
        if c.apart_now:
            say(f"{len(c.apart_now)} pods share a volume for one node at a time, but run on several nodes already. So that rule does not seem to bind them: {listed(c.apart_now)}")
    search_on(c, out["room"], until)       # In all the time that is left.
    say("Priorities and preemption, new pods that arrive in the meantime, autoscalers, and other scheduler plugins")
    say("The control plane's software, storage and networks")
    return out


def listed(names, most=3):
    return ", ".join(list(names)[:most])+(f" and {len(names)-most} more" if len(names) > most else "")


def text(r):
    """The report for a person."""
    out = [f"{r['nodes']} nodes, {r['pods']} pods"+(f". Not ready: {', '.join(r['not_ready'])}" if r["not_ready"] else "")]

    def part(title, rows):
        out.append(f"\n{title}\n"+("\n".join("  "+x for x in rows) if rows else "  Nothing found"))
    broken = {}
    for x in r["losses"]:
        for y in x["budgets"]:
            broken.setdefault((y["name"], y["ready"], y["needs"]), {}).setdefault(y["left"], []).append(f"{x['fails']} {x['name']}")
    part("ONE FAILURE TAKES OUT TOO MUCH", [f"{x['fails']} {x['name']}{''.join(f", also {y['fails']}"+(f" {y['name']}" if y['name'] != x['name'] else '') for y in x.get('also', ()) if y['fails'] != 'node')} ({', '.join(x['nodes'])}): "+"; ".join(
        [f"all {y['of']} of {y['kind']} {y['name']}" for y in x["all_replicas"]]+[f"{y['lost']} of {y['of']} of {(y['kind']+' '+y['name']).strip()}, so no majority is left" for y in x["majority"]]) for x in r["losses"] if x["all_replicas"] or x["majority"]] +
        [f"budget {name}: {ready} ready, {needs} required. "+"; ".join(f"{left} ready without {names[0]}" if len(names) == 1 else f"{left} ready without any one of {', '.join(names)}" for left, names in sorted(rows.items()))
         for (name, ready, needs), rows in sorted(broken.items())])
    part(f"NO ROOM FOR THE PODS OF A LOST HOST OR NODE ({r['failures_tried']} tried, by requests)", [
        f"{x['fails']} {x['name']}: {x['verdict']}"+(f" ({x['reason']})" if x.get("reason") else "")+(f". The other {x['others']['pods']}: {x['others']['verdict']}"+dict(
            any=" in any order", depends=", but some get stuck in some orders", **{"not proven": f" in every order that was tried, without a proof for {len(x['others'].get('no_promise', ()))}"}).get(x['others'].get('order'), "") if x.get("others", {}).get("pods") else "")+(f". Not judged: {', '.join(x['not_judged'])}" if x.get("not_judged") else "") for x in r["room"]])
    if any("moves" in y for x in r["room"] for y in x.get("too_big", ())):
        out.append("  Moves make room for that one pod, before the other lost pods are placed. Those may take the room first")
        out.append("  To move a pod is to evict it, and the scheduler picks where it goes. So cordon the node that is to get the large pod, evict, and uncordon it for that pod")
        for x in r["room"]:
            for y in x.get("too_big", ()):
                if "moves" in y:
                    out.append(f"  For {y['pod']} on {y['then']} ({x['fails']} {x['name']} lost): "+", ".join(f"{z['pod']} to {z['to']}" for z in y["moves"]))
    where = {}
    for v, nodes in r["pinned"].items():
        where.setdefault(", ".join(nodes), []).append(v)
    part("PINNED PODS (down for as long as these nodes are, as they may run on no other)", [f"{h}: {', '.join(vs)}" for h, vs in where.items()])
    part("ROOM, BUT THE SCHEDULER MAY MISS IT", [f"{x['fails']} {x['name']}: "+dict(
        any="every pod that can be judged finds a node in any order", depends=f"works with {x.get('works')}, but with {x.get('fails')} some get stuck"+(f": {listed(x['stuck'])}" if x.get("stuck") else ""),
        **{"not proven": f"every order that was tried works, but there is no proof for {len(x.get('no_promise', ()))} of {x.get('pods')} pods: {listed(x.get('no_promise', ()))}"})[x["order"]] +
        (f". Not judged: {', '.join(x['not_judged'])}" if x.get("not_judged") else "") for x in r["order"]])
    n = r["failures_tried"]-len(r["room"])-sum(x["order"] != "any" for x in r["order"])
    out.append(f"  After {n} of the {r['failures_tried']} failures, every lost pod that is not pinned finds a node in any order, whichever the scheduler picks for each")
    part("MAINTENANCE IS BLOCKED", [f"budget {x['name']} blocks evictions {'always' if x['always'] else 'now'}: {x['ready']} ready, {x['required']} required, on {', '.join(x['nodes'])}" +
                                        (". Pods that are not ready can still be evicted" if x.get("not_ready_can_go") else "") for x in r["maintenance"]["budgets"]] +
         [f"pod {v} has two budgets, so it cannot be evicted" for v in r["maintenance"]["two_budgets"]])
    part("PENDING PODS", [f"{x['pod']}: {x['verdict']}"+(f", {len(x['moves'])} moves" if x.get("moves") else "")+(f" ({x['reason']})" if x.get("reason") else "") for x in r["pending"]])
    if "heat" in r:
        h = r["heat"]
        rows = [f"node {x['node']}: {x['resource']} reaches {x['share']:.0%} at {x.get('time') or 'time step '+str(x['time_step'])}{'' if x['measured'] == 'node' else ' at most'}, with {x['requested']:.0%} requested"+(
            f". Most over: {', '.join(y['pod'] for y in x['over_request'][:3])}" if x["over_request"] else "") for x in h["nodes"] if x["share"] is not None]
        if "moving_pods" in h:
            rows.append(f"Moving pods {h['moving_pods']}"+(f": {len(h['moves'])} moves" if "moves" in h else f" ({h['reason']})" if h.get("reason") else ""))
        part(f"REAL LOAD OVER {h['limit']:.0%} OF A NODE", rows)
    part("NOT CHECKED", r["not_checked"])
    return "\n".join(out)


def proof(data, nodes, *, usage=None):
    """A Lean file that proves that every pod of these nodes finds another one, in any order and wherever the scheduler puts each. None if that is open."""
    from .board import Promise
    c = Cluster(data, usage=usage)
    require(nodes and set(nodes) <= c.nodes.keys(), "unknown nodes: "+", ".join(sorted(set(nodes)-c.nodes.keys())))
    c.rules()
    off, _, _ = c.board.lose(sorted(set(nodes)))
    lost = [v for v, _ in off if c.owner[v][0] not in ("DaemonSet", "static", None)]
    pinned = [v for v in lost if not c.board.static(v).any()]
    lost = [v for v in lost if v not in pinned]
    require(lost, "no pod has to move"+", but some may run nowhere else"*bool(pinned))
    require(not (bad := [v for v in lost if v in c.unknown]), "pods with rules that are not supported: "+", ".join(bad[:5]))
    source = Promise(c.board, lost).source()
    return source and "".join(f"-- Not covered, as it may run on no other node: {json.dumps(v)}\n" for v in pinned)+source


def main():
    p = argparse.ArgumentParser(prog="python -m isc_placement.kubernetes")
    sub = p.add_subparsers(dest="do", required=True)
    sub.add_parser("collect", help="read the cluster with kubectl get, and print the fields the audit needs")
    u = sub.add_parser("usage", help="read usage history from Prometheus, for --usage")
    u.add_argument("url", help="such as http://localhost:9090 after kubectl port-forward")
    u.add_argument("--days", type=float, default=7)
    u.add_argument("--step", type=int, default=300, help="seconds per time step, of which the highest value counts (default 300)")
    u.add_argument("--scrape", type=int, default=60, help="seconds between samples in Prometheus (default 60)")
    u.add_argument("--add", metavar="FILE", help="an earlier output to extend, to keep more than Prometheus does")
    q = sub.add_parser("prove", help="print a Lean file that proves that the pods of lost nodes find others in any order")
    q.add_argument("cluster")
    q.add_argument("nodes", nargs="+", metavar="NODE", help="nodes that are lost together")
    a = sub.add_parser("audit", help="report on what that says")
    a.add_argument("cluster")
    a.add_argument("--hosts", metavar="FILE", help="{node: physical host}")
    a.add_argument("--usage", metavar="FILE", help='{"namespace/pod": {"cpu": [cores, ...], "memory": [bytes, ...]}}')
    a.add_argument("--limit", default="0.9", help="the share of a node that real load may reach (default 0.9)")
    a.add_argument("--seconds", type=float, default=60)
    a.add_argument("--json", action="store_true", help="print everything as JSON")
    args = p.parse_args()

    def load(path):
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    try:
        if args.do == "collect":
            print(json.dumps(collect(), indent=1, sort_keys=True))
            return
        if args.do == "usage":
            print(json.dumps(history(prometheus(args.url), time(), args.days, args.step, args.scrape, args.add and load(args.add)), sort_keys=True))
            return
        if args.do == "prove":
            source = proof(load(args.cluster), args.nodes)
            require(source, "no proof found, so some order may leave a pod without a node")
            print(source)
            return
        r = audit(load(args.cluster), hosts=args.hosts and load(args.hosts), usage=args.usage and load(args.usage), limit=args.limit, seconds=args.seconds)
        print(json.dumps(r, indent=1, sort_keys=True) if args.json else text(r))
    except (OSError, ValueError, RuntimeError) as e:
        print(f"{p.prog}: {e}", file=sys.stderr)
        sys.exit(2)


if __name__ == "__main__":
    main()
