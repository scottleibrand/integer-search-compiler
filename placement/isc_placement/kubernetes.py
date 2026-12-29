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
from fractions import Fraction
from time import monotonic, time

from . import check, require

KINDS = dict(nodes="nodes", pods="pods", budgets="poddisruptionbudgets.policy", replicasets="replicasets.apps",
             claims="persistentvolumeclaims", volumes="persistentvolumes")
SUFFIX = dict(n=Fraction(1, 10**9), u=Fraction(1, 10**6), m=Fraction(1, 1000), k=10**3, M=10**6, G=10**9, T=10**12, P=10**15, E=10**18,
              Ki=2**10, Mi=2**20, Gi=2**30, Ti=2**40, Pi=2**50, Ei=2**60)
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
        return out | dict(spec=pick(spec, "taints", "unschedulable"), status=pick(status, "allocatable") | dict(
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
        return out | dict(spec=pick(spec, "selector", "minAvailable", "maxUnavailable"),
                          status=pick(status, "currentHealthy", "desiredHealthy", "disruptionsAllowed", "expectedPods"))
    if kind == "claims":
        return out | dict(spec=pick(spec, "volumeName"))
    return out | dict(spec=pick(spec, "nodeAffinity")) if kind == "volumes" else out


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
    """The highest CPU and memory of each pod in every step, as {"start", "step", "pods"}. It asks for one day at a time.

    With add, an earlier history of the same step, the two become one. New data replaces old for the same time.
    """
    require(type(step) is int and type(scrape) is int and step >= scrape > 0 and days > 0, "bad days, step or scrape")
    end = int(end)//step*step       # So that every run uses the same times.
    start, found = end-math.ceil(days*86400/step)*step, {}
    for r, what in ("cpu", CPU.replace("RATE", f"{4*scrape}s")), ("memory", MEMORY):
        begin = start+step
        while begin <= end:
            last = min(end, begin+86400//step*step-step) if step < 86400 else begin
            for row in query(f"max_over_time(({what})[{step}s:{scrape}s])", begin, last, step):
                pod = row["metric"].get("namespace", "")+"/"+row["metric"].get("pod", "")
                for t, x in row["values"]:
                    if math.isfinite(float(x)):
                        found.setdefault(pod, {}).setdefault(int(float(t)), {})[r] = float(x)
            begin = last+step
    if add is not None:
        require(type(add) is dict and add.keys() >= {"start", "step", "pods"} and add["step"] == step, f"the earlier history needs the same step of {step} seconds")
        for v, row in add["pods"].items():
            for i in range(len(row["cpu"])):
                old = {r: row[r][i] for r in ("cpu", "memory") if row[r][i] is not None}
                if old:
                    at = found.setdefault(v, {})
                    at[add["start"]+i*step] = old | at.get(add["start"]+i*step, {})
    times = {t for row in found.values() for t in row}
    require(times, "Prometheus has no data for these metrics and times")
    line = range(min(times), max(times)+step, step)
    return dict(start=line[0], step=step, pods={v: {r: [row.get(t, {}).get(r) for t in line] for r in ("cpu", "memory")} for v, row in sorted(found.items())})


def rows_of(usage):
    """The pods of a usage file: either a history with its times, or just {pod: lists}."""
    require(type(usage) is dict, "usage is a table by pod")
    return usage["pods"] if usage.keys() == {"start", "step", "pods"} else usage


class Cluster:
    def __init__(self, data, hosts=None, usage=None):
        for k in KINDS:
            require(k in data, f"the cluster data has no {k}")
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
        self.usage, self.steps, self.gaps = None, 0, []
        if usage is not None:
            usage = rows_of(usage)
            sizes = {len(row[r]) for row in usage.values() for r in ("cpu", "memory") if r in row}
            require(all({"cpu", "memory"} <= row.keys() <= {"cpu", "memory", "requests"} for row in usage.values()) and len(sizes) == 1 and min(sizes) > 0,
                    "usage is {\"namespace/pod\": {\"cpu\": [cores, ...], \"memory\": [bytes, ...]}}, with lists of the same length")
            self.steps = sizes.pop()

            def whole(x, unit):
                x = Fraction(str(x or 0))*unit
                require(x >= 0, "usage cannot be negative")
                return math.ceil(x)
            self.usage = {v: {r: [whole(x, unit) for x in row[r]] for r, unit in (("cpu", 1000), ("memory", 1))} for v, row in usage.items()}
            # A step without data counts as no use. Say so where that is most of them.
            self.gaps = sorted(v for v, row in usage.items() if v in self.pods and sum(x is None for x in row["cpu"]) > self.steps/2)
            for v, row in usage.items():
                if v in self.need and "requests" in row:
                    self.need[v] |= {r: whole(x, 1000 if r == "cpu" else 1) for r, x in row["requests"].items()}

    @staticmethod
    def boss(x):
        return next((o for o in x["metadata"].get("ownerReferences", ()) if o.get("controller")), None)

    def healthy(self, v):
        return self.at[v] in self.ready and "deletionTimestamp" not in self.pods[v]["metadata"] and any(
            c["type"] == "Ready" and c["status"] == "True" for c in self.pods[v]["status"]["conditions"])

    def allows(self, v, h):
        """Whether node h accepts pod v by its labels, taints and volumes. What depends on other pods comes on top."""
        spec, n = self.pods[v]["spec"], self.nodes[h]
        labels = n["metadata"].get("labels", {})
        must = spec.get("affinity", {}).get("nodeAffinity", {}).get("requiredDuringSchedulingIgnoredDuringExecution")
        if h not in self.ready or any(labels.get(k) != x for k, x in spec.get("nodeSelector", {}).items()) or must and not on_node(must, n):
            return False
        taints = list(n["spec"].get("taints") or ())
        if n["spec"].get("unschedulable"):
            taints.append(dict(key="node.kubernetes.io/unschedulable", effect="NoSchedule"))
        if any(t["effect"] != "PreferNoSchedule" and not tolerated(t, spec.get("tolerations") or ()) for t in taints):
            return False
        return all(on_node(x, n) for x in self.binds[v])

    def rules(self):
        """Read the rules between pods. Sets who may be apart from whom, and `odd`: pods with a rule that is not supported."""
        claims = {(x["metadata"]["namespace"], x["metadata"]["name"]): x["spec"].get("volumeName") for x in self.data["claims"]}
        volumes = {x["metadata"]["name"]: x["spec"] for x in self.data["volumes"]}
        self.binds, self.odd, self.apart = {v: [] for v in self.pods}, {}, set()
        names = {h: n["metadata"].get("labels", {}).get(HOSTNAME) for h, n in self.nodes.items()}
        unique = None not in names.values() and len(set(names.values())) == len(names)
        ports = {}
        for v, p in self.pods.items():
            ns, spec = p["metadata"]["namespace"], p["spec"]
            for x in spec.get("volumes", ()):
                claim = x.get("persistentVolumeClaim", {}).get("claimName") or p["metadata"]["name"]+"-"+x["name"]
                volume = volumes.get(claims.get((ns, claim)))
                if volume is None:
                    self.odd[v] = "a volume that is not there yet"
                elif volume.get("nodeAffinity", {}).get("required"):
                    self.binds[v].append(volume["nodeAffinity"]["required"])
            if spec.get("resourceClaims"):
                self.odd[v] = "a claim for devices"
            if any(c.get("whenUnsatisfiable") == "DoNotSchedule" for c in spec.get("topologySpreadConstraints") or ()):
                self.odd[v] = "a required spread over nodes or zones"
            kinds = spec.get("affinity", {})
            if kinds.get("podAffinity", {}).get("requiredDuringSchedulingIgnoredDuringExecution"):
                self.odd[v] = "a rule to be near other pods"
            for t in kinds.get("podAntiAffinity", {}).get("requiredDuringSchedulingIgnoredDuringExecution") or ():
                if t["topologyKey"] != HOSTNAME or not unique or t.keys() & {"namespaceSelector", "matchLabelKeys", "mismatchLabelKeys"}:
                    self.odd[v] = "a rule to be away from other pods that goes beyond nodes"
                    # It binds those others too.
                    for u, q in self.pods.items():
                        if chosen(t.get("labelSelector"), q["metadata"].get("labels", {})):
                            self.odd.setdefault(u, "a pod that has to be away from it, beyond nodes")
                    continue
                for u, q in self.pods.items():
                    if u != v and q["metadata"]["namespace"] in (t.get("namespaces") or [ns]) and chosen(t.get("labelSelector"), q["metadata"].get("labels", {})):
                        self.apart.add(tuple(sorted((u, v))))
            for c in [*spec.get("containers", ()), *spec.get("initContainers", ())]:
                for x in c["ports"]:
                    ports.setdefault((x["hostPort"], x.get("protocol", "TCP")), set()).add(v)
        for vs in ports.values():
            self.apart |= {(u, v) for u in vs for v in vs if u < v}

    def snapshot(self, gone=(), pods=None, load=None):
        """(Snapshot, pods that it leaves out). Pods on nodes that are gone, and pending ones in `pods`, look for a node.

        load is the share of a node that real use may reach at any time step. A plan then has to get below it everywhere.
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
                demand |= {r+" used": xs for r, xs in row.items()}
            vms[v] = dict(service=v, demand=demand, eligible=where) | (dict(current=h) if h in nodes else {})
        hosts = {h: {r: self.room[h].get(r, 0) for r in known} | ({r+" used": str(Fraction(math.floor(self.room[h][r]*load))) for r in ("cpu", "memory")}
                 if load is not None else {}) for h in nodes}
        apart = [p for p in sorted(self.apart) if p[0] in vms and p[1] in vms]
        if load is not None:        # Only the load has to get better. What else is over its limit may stay so.
            apart = [p for p in apart if self.at[p[0]] != self.at[p[1]]]
            for h in nodes:
                for r in known:
                    hosts[h][r] = max(hosts[h][r], sum(x["demand"][r] for x in vms.values() if x["current"] == h))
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
    teams, found = {}, []
    for v, (kind, name) in c.owner.items():
        if kind not in (None, "DaemonSet", "Job") and c.healthy(v):
            teams.setdefault((kind, name), []).append(v)
    masters = [h for h in c.ready if any(k in c.nodes[h]["metadata"].get("labels", {}) for k in MASTER)]
    for (what, name), nodes in sorted(c.groups().items()):
        row = dict(fails=what, name=name, nodes=sorted(nodes), all_replicas=[], majority=[], budgets=[])
        for (kind, team), vs in sorted(teams.items()):
            hit = sum(c.at[v] in nodes for v in vs)
            if len(vs) > 1 and hit == len(vs):
                row["all_replicas"].append(dict(kind=kind, name=team, lost=hit, of=len(vs)))
            elif kind in ("StatefulSet", "static") and len(vs) > 2 and len(vs)-hit < len(vs)//2+1:
                row["majority"].append(dict(kind=kind, name=team, lost=hit, of=len(vs)))
        hit = len(set(masters) & set(nodes))
        if len(masters) > 2 and len(masters)-hit < len(masters)//2+1:
            row["majority"].append(dict(kind="control plane nodes", name="", lost=hit, of=len(masters)))
        for b in c.data["budgets"]:
            vs, need = guarded(c, b), b["status"].get("desiredHealthy", 0)
            left, now = sum(c.healthy(v) and c.at[v] not in nodes for v in vs), sum(map(c.healthy, vs))
            if left < need <= now:
                row["budgets"].append(dict(name=f"{b['metadata']['namespace']}/{b['metadata']['name']}", left=left, needs=need))
        if row["all_replicas"] or row["majority"] or row["budgets"]:
            found.append(row)
    return found


def guarded(c, budget):
    return [v for v, p in c.pods.items() if p["metadata"]["namespace"] == budget["metadata"]["namespace"] and
            chosen(budget["spec"].get("selector"), p["metadata"].get("labels", {}))]


def blocked(c):
    """Budgets under which no pod can ever be evicted, or not now, and pods that two budgets guard, which cannot be evicted at all."""
    out, count = [], Counter()
    for b in c.data["budgets"]:
        vs, s = guarded(c, b), b["status"]
        count.update(vs)
        if vs and s.get("disruptionsAllowed", 0) == 0:
            never = s.get("expectedPods", 0) <= s.get("desiredHealthy", 0)
            out.append(dict(name=f"{b['metadata']['namespace']}/{b['metadata']['name']}", pods=len(vs), nodes=sorted({c.at[v] for v in vs if c.at[v]}),
                            why="it allows no eviction even when every pod is healthy" if never else "too few pods are healthy now", always=never))
    return dict(budgets=out, two_budgets=sorted(v for v, n in count.items() if n > 1))


def simple(s):
    """Whether placing the largest first, each where most is left or where least is, works. check() has the last word."""
    foes = {}
    for a, b in s["apart"]:
        foes.setdefault(a, set()).add(b)
        foes.setdefault(b, set()).add(a)
    total = {r: sum(row[r] for row in s["hosts"].values()) or 1 for r in next(iter(s["hosts"].values()))}

    def size(row):
        return max(row[r]/x for r, x in total.items())
    for sign in -1, 1:
        left, at = {h: dict(row) for h, row in s["hosts"].items()}, {}
        for v in sorted(s["vms"], key=lambda v: (-size(s["vms"][v]["demand"]), len(s["vms"][v]["eligible"]), v)):
            d, bad = s["vms"][v]["demand"], {at.get(u) for u in foes.get(v, ())}
            fits = [h for h in s["vms"][v]["eligible"] if h not in bad and all(left[h][r] >= x for r, x in d.items())]
            if not fits:
                break
            at[v] = h = min(fits, key=lambda h: (sign*min(left[h][r]/total[r] for r in d if d[r]), h))
            left[h] = {r: x-d[r] for r, x in left[h].items()}
        else:
            check(s, dict(assign=at, retired=[]))
            return True
    return False


def room_after(c, seconds):
    """Whether the pods of each failed node or host have room by their requests on the others, if no other pod moves."""
    from .solve import propose
    out, until = [], monotonic()+seconds
    todo = [(k, nodes) for k, nodes in sorted(c.groups().items()) if k[0] != "zone" and (k[0] == "host" or c.hosts is None) and set(nodes) & c.ready]
    for i, ((what, name), nodes) in enumerate(todo):
        row = dict(fails=what, name=name)
        if not c.ready-set(nodes):
            out.append(row | dict(verdict="no node is left"))
            continue
        s, skipped = c.snapshot(gone=nodes)
        lost = {v: x for v, x in s["vms"].items() if "current" not in x}
        # All others stay. So take what they use off their nodes, and leave them out.
        foes = {}
        for a, b in s["apart"]:
            foes.setdefault(a, set()).add(b)
            foes.setdefault(b, set()).add(a)
        for v, x in s["vms"].items():
            if v not in lost:
                room = s["hosts"][x["current"]]
                for k, d in x["demand"].items():
                    room[k] = max(0, room[k]-d)
        for v, x in lost.items():
            x["eligible"] = [h for h in x["eligible"] if not any(c.at[u] == h for u in foes.get(v, ()))]
        s |= dict(vms=lost, apart=[p for p in s["apart"] if p[0] in lost and p[1] in lost])
        row |= dict(pods=len(lost)) | (dict(not_judged=skipped) if skipped else {})
        nowhere = [v for v, x in lost.items() if not x["eligible"]]
        if nowhere:
            out.append(row | dict(verdict="does not fit", reason="no other node accepts "+", ".join(nowhere[:5])))
            continue
        if not lost:
            continue
        r = {} if simple(s) else propose(s, max(0, (until-monotonic())/(len(todo)-i)))
        row["verdict"] = "fits" if not r or "plan" in r else "does not fit" if r["status"].startswith("infeasible") else "undecided"
        if row["verdict"] != "fits":
            row["reason"] = r.get("reason", "")
            out.append(row)
        elif skipped:
            out.append(row)
    return out, len(todo)


def heat(c, limit, seconds):
    """Nodes whose real use goes over a share of what they have, the pods behind it, and whether moving pods would do."""
    from .series import propose_series
    hot = []
    for h in sorted(c.ready):
        vs = [v for v, g in c.at.items() if g == h]
        for r in ("cpu", "memory"):
            rows = {v: c.usage[v][r] for v in vs if v in c.usage}
            total = [sum(xs) for xs in zip(*rows.values())]
            top = max(total, default=0)
            if top > c.room[h][r]*limit:
                t = total.index(top)
                over = sorted(((xs[t]-c.need[v].get(r, 0), v) for v, xs in rows.items() if xs[t] > c.need[v].get(r, 0)), reverse=True)
                hot.append(dict(node=h, resource=r, share=round(top/c.room[h][r], 3) if c.room[h][r] else None, time_step=t,
                                requested=round(sum(c.need[v].get(r, 0) for v in vs)/c.room[h][r], 3) if c.room[h][r] else None,
                                over_request=[dict(pod=v, used=c.usage[v][r][t], requested=c.need[v].get(r, 0)) for _, v in over[:5]]))
    out = dict(nodes=hot, limit=float(limit), no_history=sorted(v for v, h in c.at.items() if h in c.ready and v not in c.usage))
    if hot:
        s, _ = c.snapshot(load=limit)
        r = propose_series(s, seconds, executable=True)
        out["moving_pods"] = "is enough" if "plan" in r else "is not enough" if r["status"].startswith("infeasible") else "undecided"
        if "plan" in r:
            out["moves"] = [dict(pod=x["vm"], to=x["to"]) for x in r["plan"]["steps"]]
        else:
            out["reason"] = r.get("reason", "")
    return out


def waiting(c, seconds):
    """Pods without a node: whether one has room, whether moving others would make room, or neither."""
    from .fit import fit
    out = []
    todo = [v for v, h in c.at.items() if h is None and not c.pods[v]["spec"].get("schedulingGates")]
    base, _ = c.snapshot() if todo else (None, None)
    for v in todo:
        s, skipped = c.snapshot(pods=[v])
        if v in skipped:
            out.append(dict(pod=v, verdict="not judged", reason=skipped[v]))
            continue
        vm = s["vms"].pop(v)
        if not vm["eligible"]:
            out.append(dict(pod=v, verdict="no node accepts it", reason="labels, taints or volumes rule out every node"))
            continue
        # fit() names the request itself, so say who it has to be apart from by nodes that have none of them.
        foes = {x for p in c.apart if v in p for x in p if x != v}
        vm["eligible"] = [h for h in vm["eligible"] if not any(c.at.get(u) == h for u in foes)]
        if not vm["eligible"]:
            out.append(dict(pod=v, verdict="no node accepts it", reason="every node that would has a pod that it must be apart from"))
            continue
        for u in foes & s["vms"].keys():
            s["vms"][u]["eligible"] = [s["vms"][u]["current"]]
        s["apart"] = [p for p in s["apart"] if v not in p]
        r = fit(s, vm, seconds/len(todo))
        out.append(dict(pod=v, verdict=r["verdict"]) | (dict(moves=[dict(pod=x["vm"], to=x["to"]) for x in r["plan"]["steps"] if x["vm"] != r["vm"]]) if "plan" in r else {}) |
                   (dict(reason=r["reason"]) if r.get("reason") else {}))
    return out


def audit(data, *, hosts=None, usage=None, limit="0.9", seconds=60):
    """The whole report. hosts is {node: physical host}, and usage {"namespace/pod": {"cpu": [cores], "memory": [bytes]}}."""
    limit = Fraction(str(limit))
    require(0 < limit <= 1, "bad limit")
    c = Cluster(data, hosts, usage)
    c.rules()
    lacks, tried = room_after(c, seconds/3)
    out = dict(nodes=len(c.nodes), not_ready=sorted(c.nodes.keys()-c.ready), pods=len(c.pods), losses=losses(c), room=lacks, failures_tried=tried,
               maintenance=blocked(c), pending=waiting(c, seconds/3), not_checked=[])
    say = out["not_checked"].append
    if usage is not None:
        out["heat"] = heat(c, limit, seconds/3)
        if out["heat"]["no_history"]:
            say("Pods without usage history are left out of the load of nodes, and count with their requests when pods are moved")
    else:
        say("Real load, as there is no usage history (--usage)")
    if c.gaps:
        out["short_history"] = c.gaps
        say(f"{len(c.gaps)} pods have usage data for less than half of the time steps. The other steps count as no use")
    if usage is not None:
        gone = len(rows_of(usage).keys()-c.pods.keys())
        if gone:
            say(f"{gone} pods in the usage history are not in the cluster now, such as those that a new version replaced. Their use is not counted, so past load can have been higher")
    if hosts is None:
        say("Which nodes share a physical host, as there is no map (--hosts). One failure may take down more than shown")
    if c.odd:
        out["kept_in_place"] = dict(sorted(c.odd.items()))
        say("Pods under kept_in_place have a rule that is not supported, so no answer here moves them")
    say("Preferences, priorities and preemption, and whether the scheduler finds a placement that exists. It places one pod at a time")
    say("The control plane's software, storage and networks")
    return out


def text(r):
    """The report for a person."""
    out = [f"{r['nodes']} nodes, {r['pods']} pods"+(f". Not ready: {', '.join(r['not_ready'])}" if r["not_ready"] else "")]

    def part(title, rows):
        out.append(f"\n{title}\n"+("\n".join("  "+x for x in rows) if rows else "  Nothing found"))
    part("ONE FAILURE TAKES OUT TOO MUCH", [f"{x['fails']} {x['name']} ({', '.join(x['nodes'])}): "+"; ".join(
        [f"all {y['of']} of {y['kind']} {y['name']}" for y in x["all_replicas"]]+[f"{y['lost']} of {y['of']} of {(y['kind']+' '+y['name']).strip()}, so no majority is left" for y in x["majority"]] +
        [f"budget {y['name']} needs {y['needs']} and {y['left']} are left" for y in x["budgets"]]) for x in r["losses"]])
    part(f"NO ROOM FOR THE PODS OF A LOST HOST OR NODE ({r['failures_tried']} tried, by requests)", [
        f"{x['fails']} {x['name']}: {x['verdict']}"+(f" ({x['reason']})" if x.get("reason") else "")+(f". Not judged: {', '.join(x['not_judged'])}" if x.get("not_judged") else "") for x in r["room"]])
    part("MAINTENANCE IS BLOCKED", [f"budget {x['name']} on {', '.join(x['nodes'])}: {x['why']}" for x in r["maintenance"]["budgets"]] +
         [f"pod {v} has two budgets, so it cannot be evicted" for v in r["maintenance"]["two_budgets"]])
    part("PENDING PODS", [f"{x['pod']}: {x['verdict']}"+(f", {len(x['moves'])} moves" if x.get("moves") else "")+(f" ({x['reason']})" if x.get("reason") else "") for x in r["pending"]])
    if "heat" in r:
        h = r["heat"]
        rows = [f"node {x['node']}: {x['resource']} reaches {x['share']:.0%} at time step {x['time_step']}, with {x['requested']:.0%} requested"+(
            f". Most over: {', '.join(y['pod'] for y in x['over_request'][:3])}" if x["over_request"] else "") for x in h["nodes"] if x["share"] is not None]
        if "moving_pods" in h:
            rows.append(f"Moving pods {h['moving_pods']}"+(f": {len(h['moves'])} moves" if "moves" in h else f" ({h['reason']})" if h.get("reason") else ""))
        part(f"REAL LOAD OVER {h['limit']:.0%} OF A NODE", rows)
    part("NOT CHECKED", r["not_checked"])
    return "\n".join(out)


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
        r = audit(load(args.cluster), hosts=args.hosts and load(args.hosts), usage=args.usage and load(args.usage), limit=args.limit, seconds=args.seconds)
        print(json.dumps(r, indent=1, sort_keys=True) if args.json else text(r))
    except (OSError, ValueError, RuntimeError) as e:
        print(f"{p.prog}: {e}", file=sys.stderr)
        sys.exit(2)


if __name__ == "__main__":
    main()
