"""The nodes and pods of a Kubernetes cluster with the scheduler's rules, fast enough for thousands of pods.

mask() says which nodes the scheduler could choose for a pod: requests, labels, taints, volumes, host ports, required pod affinity and
anti-affinity in any domain, and spread that is DoNotSchedule. It leaves out preferences, which only decide between those.
"""
import json
from random import Random

import numpy as np

HOSTNAME = "kubernetes.io/hostname"
MI = 2**20


class Board:
    def __init__(self, c):
        self.c = c
        self.names = sorted(c.nodes)
        self.index = {h: i for i, h in enumerate(self.names)}
        self.labels = [c.nodes[h]["metadata"].get("labels", {}) for h in self.names]
        self.open = np.array([h in c.ready for h in self.names])
        self.resources = sorted({r for row in c.need.values() for r in row} | {r for row in c.room.values() for r in row})
        self.need = {v: np.array([row.get(r, 0) for r in self.resources], dtype=np.int64) for v, row in c.need.items()}
        self.size = np.array([[c.room[h].get(r, 0) for r in self.resources] for h in self.names], dtype=np.int64)
        self.free = self.size.copy()
        self.keys, self.counts, self.carried, self.ports = {}, {}, {}, {}
        self.on = [set() for _ in self.names]
        self.spaces = {x["metadata"]["name"]: x["metadata"].get("labels", {}) for x in c.data.get("namespaces", ())}
        self.at, self.fixed, self.kinds = {}, {}, {}
        self.listed = np.ones(len(self.names), dtype=bool)      # Registered, whether ready or not. A spread counts those.
        self.read()
        for v, h in c.at.items():
            if h in self.index:
                self.put(v, self.index[h])

    def domain(self, key):
        """(The domain of each node by this label, or -1; how many there are)."""
        if key not in self.keys:
            seen = {}
            self.keys[key] = np.array([seen.setdefault(row[key], len(seen)) if key in row else -1 for row in self.labels]), seen
        ids, seen = self.keys[key]
        return ids, len(seen)

    def matcher(self, p, t):
        """A name for the pods that a term is about: (namespaces, or None for all, selector)."""
        from .kubernetes import chosen
        own, spaces = p["metadata"]["namespace"], set(t.get("namespaces") or ())
        if "namespaceSelector" in t and t["namespaceSelector"] is not None:
            if not t["namespaceSelector"]:
                spaces = None
            else:
                spaces |= {n for n, row in self.spaces.items() if chosen(t["namespaceSelector"], row | {"kubernetes.io/metadata.name": n})}
        elif not spaces:
            spaces = {own}
        what, labels = t.get("labelSelector"), p["metadata"].get("labels", {})
        more = [dict(key=k, operator=op, values=[labels[k]]) for op, name in (("In", "matchLabelKeys"), ("NotIn", "mismatchLabelKeys"))
                for k in t.get(name) or () if k in labels]
        if what is not None and more:
            what = what | dict(matchExpressions=[*what.get("matchExpressions", ()), *more])
        return json.dumps([spaces if spaces is None else sorted(spaces), what], sort_keys=True)

    def read(self):
        """Compile the rules of every pod, and find which selectors match it."""
        from .kubernetes import chosen
        c, compiled, selectors, joints = self.c, {}, {}, {}
        self.away, self.near, self.spread, self.held = {}, {}, {}, {}
        for v, p in c.pods.items():
            spec, rules = p["spec"], p["spec"].get("affinity") or {}
            sign = json.dumps([p["metadata"]["namespace"], p["metadata"].get("labels", {}), rules.get("podAntiAffinity"), rules.get("podAffinity"),
                               spec.get("topologySpreadConstraints")], sort_keys=True)
            if sign not in compiled:
                terms = lambda kind: tuple((self.matcher(p, t), t["topologyKey"]) for t in (rules.get(kind) or {}).get("requiredDuringSchedulingIgnoredDuringExecution") or ())
                spread = tuple((self.matcher(p, pick(t, "labelSelector", "matchLabelKeys")), t["topologyKey"], t["maxSkew"], t.get("minDomains") or 1,
                                t.get("nodeAffinityPolicy") or "Honor", t.get("nodeTaintsPolicy") or "Ignore")
                               for t in spec.get("topologySpreadConstraints") or () if t.get("whenUnsatisfiable", "DoNotSchedule") == "DoNotSchedule")
                near = terms("podAffinity")
                if len({m for m, _ in near}) > 1:       # Only pods that match all the terms count.
                    joint = "&"+json.dumps(sorted({m for m, _ in near}))
                    joints[joint] = frozenset(m for m, _ in near)
                    self.counts[joint] = np.zeros(len(self.names), dtype=np.int64)
                    near = tuple((joint, key) for _, key in near)
                compiled[sign] = terms("podAntiAffinity"), near, spread
            self.away[v], self.near[v], self.spread[v] = compiled[sign]
            self.held[v] = tuple(sorted({(x["hostPort"], x.get("protocol", "TCP")) for b in [*spec.get("containers", ()), *spec.get("initContainers", ())] for x in b.get("ports", ())}))
        for rows in (self.away, self.near, self.spread):
            for terms in set(rows.values()):
                for t in terms:
                    for m in joints.get(t[0], (t[0],)):
                        selectors.setdefault(m, None)
        by_space, everywhere = {}, []
        for m in selectors:
            spaces, what = json.loads(m)
            self.counts[m] = np.zeros(len(self.names), dtype=np.int64)
            for n in spaces if spaces is not None else ():
                by_space.setdefault(n, []).append((m, what))
            if spaces is None:
                everywhere.append((m, what))
        for t in {t for terms in self.away.values() for t in terms}:
            self.carried[t] = np.zeros(len(self.names), dtype=np.int64)
        for x in {x for xs in self.held.values() for x in xs}:
            self.ports[x] = np.zeros(len(self.names), dtype=np.int64)
        # Look a selector up by one label that it demands, as most have such a label.
        tables = {}
        for n in {p["metadata"]["namespace"] for p in c.pods.values()}:
            table, rest = {}, []
            for m, what in by_space.get(n, [])+everywhere:
                first = next(iter((what or {}).get("matchLabels", {}).items()), None)
                (table.setdefault(first, []) if first else rest).append((m, what))
            tables[n] = table, rest
        hits, self.hits, self.facing, self.members = {}, {}, {}, {}
        by_matcher = {}
        for t in self.carried:
            by_matcher.setdefault(t[0], []).append(t)
        for v, p in c.pods.items():
            n, labels = p["metadata"]["namespace"], p["metadata"].get("labels", {})
            sign = n, json.dumps(labels, sort_keys=True)
            if sign not in hits:
                table, rest = tables[n]
                found = frozenset(m for m, what in [*rest, *(x for item in labels.items() for x in table.get(item, ()))] if chosen(what, labels))
                found |= {j for j, ms in joints.items() if ms <= found}
                hits[sign] = found, tuple(sorted(t for m in found for t in by_matcher.get(m, ())))
            self.hits[v], self.facing[v] = hits[sign]       # facing: rules of others to be away from this pod.
            for m in self.hits[v]:
                self.members.setdefault(m, []).append(v)

    def static(self, v):
        """Nodes that take the pod by labels, taints and volumes."""
        if v not in self.kinds:
            spec = self.c.pods[v]["spec"]
            key = json.dumps([spec.get("nodeSelector"), (spec.get("affinity") or {}).get("nodeAffinity"), spec.get("tolerations"), self.c.binds[v]], sort_keys=True)
            if key not in self.fixed:
                self.fixed[key] = np.array([self.c.allows(v, h) for h in self.names])
            self.kinds[v] = key
        return self.fixed[self.kinds[v]] & self.open

    def counted(self, v, honor):
        """Nodes whose domains count for a spread of this pod."""
        spec = self.c.pods[v]["spec"]
        key = json.dumps(["spread", honor, spec.get("nodeSelector"), (spec.get("affinity") or {}).get("nodeAffinity"),
                          spec.get("tolerations") if honor[1] == "Honor" else None, sorted({t[1] for t in self.spread[v]})], sort_keys=True)
        if key not in self.fixed:
            keys = {t[1] for t in self.spread[v]}
            self.fixed[key] = np.array([all(k in row for k in keys) and (honor[0] != "Honor" or self.c.wants(v, h)) and (honor[1] != "Honor" or self.c.bears(v, h))
                                        for h, row in zip(self.names, self.labels)])
        out = self.fixed[key] & self.listed
        # A lost node is tainted.
        return out & self.open if honor[1] == "Honor" and not self.c.bears_all(v) else out

    def lose(self, nodes, registered=True):
        """Close these nodes and take their pods off. Return (those pods with their nodes, for back(); the nodes)."""
        nodes = [self.index[h] for h in nodes]
        there = set(nodes)
        off = [(v, i) for v, i in self.at.items() if i in there] if len(there) > 20 else [(v, i) for i in nodes for v in sorted(self.on[i])]
        for v, _ in off:
            self.take(v)
        was = self.open[nodes].copy()
        self.open[nodes] = False
        self.listed[nodes] = registered
        return off, nodes, was

    def back(self, lost):
        off, nodes, was = lost
        self.open[nodes] = was
        self.listed[nodes] = True
        for v, i in off:
            self.put(v, i)

    def put(self, v, i, sign=1):
        self.free[i] -= sign*self.need[v]
        for m in self.hits[v]:
            self.counts[m][i] += sign
        for t in self.away[v]:
            self.carried[t][i] += sign
        for x in self.held[v]:
            self.ports[x][i] += sign
        if sign > 0:
            self.at[v] = i
            self.on[i].add(v)
        else:
            del self.at[v]
            self.on[i].discard(v)

    def take(self, v):
        i = self.at[v]
        self.put(v, i, -1)
        return i

    def taken(self, row, key):
        """Nodes in a domain where the count is above 0. A node without the label is in none."""
        ids, n = self.domain(key)
        if n == len(ids) and (ids >= 0).all():
            return row > 0
        busy = np.zeros(n+1, dtype=bool)        # The last is for nodes without the label.
        busy[ids[(row > 0) & (ids >= 0)]] = True
        return busy[ids]

    def rules(self, v):
        """Nodes that take the pod by everything but its requests, as things stand."""
        ok = self.static(v).copy()
        for m, key in self.away[v]:
            ok &= ~self.taken(self.counts[m], key)
        for t in self.facing[v]:
            if self.carried[t].any():
                ok &= ~self.taken(self.carried[t], t[1])
        for x in self.held[v]:
            ok &= self.ports[x] == 0
        if self.near[v]:
            first = all(m in self.hits[v] and not self.counts[m].any() for m, _ in self.near[v])
            for m, key in self.near[v]:
                ok &= self.domain(key)[0] >= 0 if first else self.taken(self.counts[m], key)
        for m, key, skew, least, *honor in self.spread[v]:
            ids, n = self.domain(key)
            where = self.counted(v, honor)
            if not where.any():
                return where
            row = np.bincount(ids[where], weights=self.counts[m][where], minlength=n+1).astype(np.int64)
            there = np.zeros(n+1, dtype=bool)
            there[ids[where]] = True
            low = row[there].min() if there.sum() >= least else 0
            ok &= (ids >= 0) & (row[ids]+(m in self.hits[v])-low <= skew)
        return ok

    def room(self, v):
        need = self.need[v]
        asks = need > 0
        return (self.free[:, asks] >= need[asks]).all(axis=1)

    def mask(self, v):
        return self.rules(v) & self.room(v)

    def fill(self, pods, choose):
        """Place the pods in this order. Return those that got stuck. choose(v, nodes) picks one of the possible nodes."""
        stuck = []
        for v in pods:
            nodes = np.flatnonzero(self.mask(v))
            if len(nodes):
                self.put(v, choose(v, nodes))
            else:
                stuck.append(v)
        return stuck

    def even(self, rng):
        """Choose like the default scheduler without preferences: the node with the most left of CPU and memory together. Ties by lot."""
        at = [i for i, r in enumerate(self.resources) if r in ("cpu", "memory")]
        size = np.maximum(self.size[:, at], 1)

        def choose(v, nodes):
            score = ((self.free[nodes][:, at]-self.need[v][at])/size[nodes]).sum(axis=1)
            best = np.flatnonzero(score >= score.max()-.01)
            return int(nodes[best[rng.randrange(len(best))]])
        return choose

    def tight(self, v, nodes):
        """Choose the node where least is left."""
        need = self.need[v]
        asks = need > 0
        return int(nodes[(((self.free[nodes]-need)/np.maximum(self.size[nodes], 1))[:, asks]).min(axis=1).argmin()])

    def share(self, v):
        whole = np.maximum(self.size.sum(axis=0), 1)
        return float((self.need[v]/whole).max())

    def tries(self, pods, runs=6):
        """Place the pods in several orders and take them off again. Return (pods stuck, how it was done) for each, stopping once both outcomes were seen."""
        out = []
        for i in range(runs):
            rng = Random(i)
            order, name = sorted(pods, key=lambda v: (-self.share(v), v)), "the largest first"
            choose = self.even(rng)
            if i == 1:
                choose, name = self.tight, "the largest first, on the fullest node that takes each"
            elif i == 2:
                order, name = order[::-1], "the smallest first"
            elif i > 2:
                rng.shuffle(order)
                name = "a random order"
            stuck = self.fill(order, choose)
            for v in pods:
                if v in self.at:
                    self.take(v)
            out.append((stuck, name))
            if any(not s for s, _ in out) and any(s for s, _ in out):
                break
        return out


def pick(row, *keys):
    return {k: row[k] for k in keys if k in row}


def raise_prices(short, rest):
    """Prices for which what nodes have left is worth the most against what all others need. Best found by small steps, not proven best."""
    ratio = lambda y: float((short*y).min(axis=1).sum()/max(1e-9, (y*rest).sum()))
    y = 1/np.maximum(short.mean(axis=0), 1e-9)
    best = ratio(y)
    for step in 4., 2., 1.3, 1.1, 1.03:
        again = True
        while again:
            again = False
            for i in range(len(y)):
                for f in step, 1/step:
                    z = y.copy()
                    z[i] *= f
                    if (x := ratio(z)) > best*1.001:
                        y, best, again = z, x, True
    return y, best


class Rule:
    """A structure Rule of AnyOrder.lean: a domain takes the pod while it has few enough of the pods of some kind."""
    def __init__(self, ids, kind, n, now, slack, fixed, there=None):
        self.ids, self.kind, self.n, self.now, self.slack, self.fixed, self.there = ids, kind, n, now, slack, fixed, there

    def lows(self, now):
        """The values that the lowest domain can have, with what every domain then needs at least."""
        if self.fixed:
            yield 0, np.zeros(len(now), dtype=np.int64)
            return
        start = int(now.min())
        for low in range(start, start+self.n+1):
            base = np.maximum(low-now, 0)
            if base.sum() > self.n:
                return
            yield low, base

    def closed(self, now, sums, low, base, level):
        """The most that closed domains are worth then."""
        left = np.array([max(0, x-max(0, int(e))*level) for x, e in zip(sums, np.maximum(low+self.slack-now, 0)-base)], dtype=object)
        spare = 0 if self.fixed else min(left[now <= low], default=0)
        return max(0, (self.n-int(base.sum()))*level+int(left.sum())-spare)

    def bound(self, nodes, worth):
        """(Domains, a level for every low, the most that closed domains are worth) for these nodes."""
        domains = np.unique(self.ids[nodes]) if self.fixed or self.there is None else self.there
        at = {int(d): i for i, d in enumerate(domains)}
        sums = [0]*len(domains)
        for h, x in zip(nodes, worth):
            sums[at[int(self.ids[h])]] += int(x)
        now, levels, most = self.now[domains], [], 0
        ranked = sorted({x for x in sums if x}, reverse=True)
        tries = sorted({0, *(x//k for x in ranked[:3]+ranked[3::max(1, len(ranked)//8)] for k in {1, self.slack})} | ({ranked[self.n-1]} if self.n <= len(ranked) else set()))
        for low, base in self.lows(now):
            x, level = min((self.closed(now, sums, low, base, y), y) for y in tries)
            levels.append(level)
            most = max(most, x)
        return domains.tolist(), levels, most

    def check(self, domains, sums, levels, most):
        now = self.now[np.array(domains, dtype=int)]
        return self.slack > 0 and all(self.closed(now, sums, low, base, levels[i]) <= most for i, (low, base) in enumerate(self.lows(now)))


class Promise:
    """Whether each of the lost pods finds a node whatever the scheduler does with the others. See AnyOrder.lean for the argument.

    The board is without the lost pods. False means that this cannot tell, and not that a pod can get stuck.
    """
    def __init__(self, board, lost, others=()):
        """others are lost too and compete for the same nodes, but have rules that are not supported, so nothing is said about them."""
        self.b, self.judged = b, _ = board, list(lost)
        self.lost = lost = [*lost, *others]
        unit = np.array([MI if b.size[:, i].max(initial=0) > 2**32 else 1 for i in range(len(b.resources))])      # Rounded to the safe side.
        self.free = np.maximum(b.free, 0)//unit
        self.need = {v: -(-b.need[v]//unit) for v in lost}
        self.sum = sum(self.need.values()) if lost else 0
        self.many = {}      # How many lost pods match a selector, carry a rule or hold a port.
        for v in lost:
            for k in [*(("hit", m) for m in b.hits[v]), *(("rule", t) for t in b.away[v]), *(("port", x) for x in b.held[v])]:
                self.many[k] = self.many.get(k, 0)+1

    def rules(self, v):
        """What can close a domain to v: [Rule], as in AnyOrder.lean, for those rules that other lost pods can affect."""
        b, out = self.b, []
        own = {("hit", m) for m in b.hits[v]} | {("rule", t) for t in b.away[v]} | {("port", x) for x in b.held[v]}
        apart = {(key, ("hit", m)) for m, key in b.away[v]} | {(t[1], ("rule", t)) for t in b.facing[v]} | {(None, ("port", x)) for x in b.held[v]}
        for key, k in sorted(apart, key=str):
            n = self.many.get(k, 0)-(k in own)
            if n:
                ids = np.arange(len(b.names)) if key is None else b.domain(key)[0]
                out.append(Rule(ids, k, n, np.zeros(max(ids.max()+1, 1), dtype=np.int64), 1, True))
        for m, key, skew, least, *honor in b.spread[v]:
            n = self.many.get(("hit", m), 0)-(m in b.hits[v])
            if n:
                where = b.counted(v, honor)
                ids = np.where(where, b.domain(key)[0], -1)     # Pods on other nodes do not count.
                now = np.bincount(ids[where], weights=b.counts[m][where], minlength=1).astype(np.int64)
                there = np.unique(ids[where])
                out.append(Rule(ids, ("hit", m), n, now, skew+1-(m in b.hits[v]), len(there) < least, there))
        return out

    def kind(self, v):
        b = self.b
        b.static(v)
        return b.need[v].tobytes(), b.kinds[v], b.away[v], b.near[v], b.spread[v], b.hits[v], b.held[v]

    def certify(self, v):
        """(Prices by resource, nodes, [(Rule, domains, levels, most)]) that pass check(), or None."""
        b = self.b
        if v in b.c.unknown or any(not b.counts[m].any() for m, _ in b.near[v]):
            return None     # The first of its kind may go anywhere, and those after it have to follow.
        need, rest = self.need[v], self.sum-self.need[v]
        asks = np.flatnonzero(need)
        nodes = np.flatnonzero(b.rules(v) & (self.free[:, asks] >= need[asks]).all(axis=1))
        if not len(nodes):
            return None
        short = self.free[nodes][:, asks]+1-need[asks]
        foes = self.rules(v)
        y, best = raise_prices(short.astype(float), rest[asks].astype(float)) if rest[asks].any() else (np.ones(len(asks)), 2)
        if best <= 1:
            return None
        price = np.array([max(1, round(x)) for x in y/y.min()*1000], dtype=object)
        worth = (short.astype(object)*price).min(axis=1)
        order = np.argsort(-worth.astype(float), kind="stable")
        bill = sum(int(x)*int(z) for x, z in zip(price, rest[asks]))
        # A few of the nodes with most room are often enough, and make a short proof.
        sizes = [k for k in (8, 32, 128) if k < len(nodes)]+[len(nodes)]
        for few in sizes:
            part = order[:few]
            if int(worth[part].sum()) <= bill:
                continue
            rules = [(rule, *rule.bound(nodes[part], worth[part])) for rule in foes]
            found = dict(zip(asks.tolist(), map(int, price))), [int(nodes[i]) for i in part], rules
            if self.check(v, *found):
                return found
        return None

    def check(self, v, price, nodes, rules):
        """The test of AnyOrder.lean, in exact numbers."""
        need, rest = self.need[v], self.sum-self.need[v]
        worth = {h: min(y*(int(self.free[h, r])+1-int(need[r])) for r, y in price.items()) for h in nodes}
        bill = sum(y*int(rest[r]) for r, y in price.items())
        for rule, domains, levels, most in rules:
            sums = {int(d): 0 for d in domains}
            for h in nodes:
                if int(rule.ids[h]) not in sums:
                    return False
                sums[int(rule.ids[h])] += worth[h]
            if len(sums) != len(domains) or not rule.check(domains, [sums[int(d)] for d in domains], levels, most):
                return False
            bill += most
        return len(set(nodes)) == len(nodes) and min(worth.values()) >= 0 and bill < sum(worth.values())

    def all(self):
        """The lost pods for which there is no promise."""
        done, out = {}, []
        for v in self.judged:
            k = self.kind(v)
            if k not in done:
                done[k] = self.certify(v) is not None
            if not done[k]:
                out.append(v)
        return out

    def source(self):
        """A Lean file that proves it for every lost pod, or None. It takes the figures and the nodes that suit each pod as given."""
        from .proof import library
        b, certs = self.b, {}
        for v in self.judged:
            k = self.kind(v)
            certs[k] = certs.get(k) or self.certify(v)
            if certs[k] is None:
                return None
        used = sorted({h for _, nodes, _ in certs.values() for h in nodes})
        rest = sorted(set(range(len(b.names)))-set(used))       # They have a number too, as a pod that lands there can close a domain.
        maps = {}
        at, pid = {h: i for i, h in enumerate(used)}, {v: i for i, v in enumerate(self.lost)}
        nums = lambda xs: "["+", ".join(str(int(x)) for x in xs)+"]"
        table = lambda rows: "["+",\n  ".join(nums(row) for row in rows)+"]"
        out = [library("AnyOrder"), f"""
namespace Cluster
open AnyOrder
-- Resources: {', '.join(json.dumps(r) for r in b.resources)}
-- Nodes: {', '.join(json.dumps(b.names[h]) for h in used+rest)}
-- Pods: {', '.join(json.dumps(v) for v in self.lost)}
def free : List (List Nat) := {table(self.free[h] for h in used)}
def need : List (List Nat) := {table(self.need[v] for v in self.lost)}
def problem : Problem where
  free h r := (free.getD h []).getD r 0
  need p r := (need.getD p []).getD r 0
  pods := List.range {len(self.lost)}
  resources := List.range {len(b.resources)}
"""]
        for v, i in ((v, pid[v]) for v in self.judged):
            price, nodes, rules = certs[self.kind(v)]
            texts, flag = [], lambda x: "true" if x else "false"
            for rule, domains, levels, most in rules:
                foes = [pid[u] for u in self.lost if u != v and rule.kind in {*(("hit", m) for m in b.hits[u]), *(("rule", t) for t in b.away[u]), *(("port", x) for x in b.held[u])}]
                ids = nums(rule.ids[h]+1 for h in used+rest)
                if ids not in maps:
                    maps[ids] = f"domain{len(maps)}"
                    out.append(f"def {maps[ids]} : List Nat := {ids}\n")
                now = nums([0, *rule.now])
                texts.append(f"⟨fun h => {maps[ids]}.getD h 0, {nums(foes)}, {nums(d+1 for d in domains)}, fun d => {now}.getD d 0, {rule.slack}, {flag(rule.fixed)}, "
                             f"{min((int(rule.now[d]) for d in domains), default=0)}, {nums(levels)}, {most}⟩")
            prices = nums(price.get(r, 0) for r in range(len(b.resources)))
            here = nums(at[h] for h in nodes)
            out.append(f"def rules{i} : List Rule := [{', '.join(texts)}]\n\n"
                       f"theorem pod{i} (at_ : Nat → Option Nat) (waits : at_ {i} = none) : ∃ h ∈ {here}, problem.Accepts at_ {i} h rules{i} :=\n"
                       f"  never_stuck problem (fun r => {prices}.getD r 0) {i} {here} rules{i} (by decide +kernel) at_ waits\n")
        return "\n".join(out)+"\nend Cluster\n"

