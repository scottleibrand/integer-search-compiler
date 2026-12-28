"""Offline final-state placement. No solver or cluster access needed for check()."""
from fractions import Fraction
import hashlib
import json
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON key")
    return result


def read(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f, object_pairs_hook=unique)


def digest(obj):
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(raw.encode()).hexdigest()


def name(x):
    return isinstance(x, str) and bool(x.strip())


def names(xs, allowed):
    return (type(xs) is list and all(name(x) and x in allowed for x in xs)
            and len(xs) == len(set(xs)))


def number(x):
    require((type(x) is int and x >= 0) or
            (name(x) and re.fullmatch(r"[0-9]+(?:[.][0-9]+)?", x)),
            "use nonnegative integers or exact decimal strings")
    return Fraction(x)


def fields(obj, required, optional=()):
    require(type(obj) is dict and set(required) <= obj.keys() <= set(required) | set(optional),
            f"expected {required}, optional {optional}")


class Model:
    def __init__(self, snapshot):
        fields(snapshot, ["hosts", "vms"], ["service_caps", "apart", "offline", "retire"])
        hosts, vms = snapshot["hosts"], snapshot["vms"]
        require(type(hosts) is dict and hosts and all(map(name, hosts)), "invalid hosts")
        require(type(vms) is dict and all(map(name, vms)), "invalid VMs")
        first = next(iter(hosts.values()))
        require(type(first) is dict and first and all(map(name, first)), "invalid resources")
        self.resources = sorted(first)

        def vector(row):
            fields(row, self.resources)
            return {r: number(row[r]) for r in self.resources}

        self.capacity = {h: vector(row) for h, row in hosts.items()}
        self.offline = snapshot.get("offline", [])
        require(names(self.offline, hosts), "invalid offline list")
        self.hosts = sorted(set(hosts) - set(self.offline))
        self.retire = snapshot.get("retire", 0)
        require(type(self.retire) is int and 0 <= self.retire <= len(self.hosts), "invalid retire")
        self.vms = sorted(vms)
        self.demand, self.current, self.service, self.allowed = {}, {}, {}, {}
        for v, row in vms.items():
            fields(row, ["demand", "service"], ["current", "eligible"])
            self.demand[v] = vector(row["demand"])
            self.service[v] = row["service"]
            require(name(self.service[v]), "invalid service")
            src = row.get("current")
            require(src is None or (name(src) and src in hosts), "invalid current host")
            self.current[v] = src
            eligible = row.get("eligible", list(hosts))
            require(names(eligible, hosts), "invalid eligible list")
            self.allowed[v] = sorted(set(eligible) & set(self.hosts))
        self.caps = snapshot.get("service_caps", {})
        require(type(self.caps) is dict and all(name(k) and type(n) is int and n >= 0
                for k, n in self.caps.items()), "invalid service caps")
        self.apart = snapshot.get("apart", [])
        require(type(self.apart) is list and all(names(pair, vms) and len(pair) == 2
                for pair in self.apart), "invalid apart pairs")


def check(snapshot, plan):
    m = Model(snapshot)
    fields(plan, ["assign", "retired"])
    a, retired = plan["assign"], plan["retired"]
    require(names(retired, m.hosts) and len(retired) == m.retire, "wrong retired hosts")
    fields(a, m.vms)
    loads = {h: dict.fromkeys(m.resources, Fraction(0)) for h in m.hosts}
    counts = {}
    moves = 0
    for v in m.vms:
        h = a[v]
        require(h in m.allowed[v] and h not in retired, f"{v}: forbidden destination")
        moves += m.current[v] is not None and m.current[v] != h
        service = m.service[v]
        k = (h, service)
        counts[k] = counts.get(k, 0) + 1
        require(counts[k] <= m.caps.get(service, len(a)), f"{h}: {service} cap")
        for r, x in m.demand[v].items():
            loads[h][r] += x
            require(loads[h][r] <= m.capacity[h][r], f"{h}: {r} capacity")
    for v, u in m.apart:
        require(a[v] != a[u], f"{v} and {u} must be apart")
    peak = max((x / m.capacity[h][r] for h in loads for r, x in loads[h].items()
                if m.capacity[h][r]), default=Fraction(0))
    return dict(schema=1, status="feasible", snapshot_sha256=digest(snapshot),
                plan_sha256=digest(plan), moves=moves, peak=str(peak),
                loads={h: {r: str(x) for r, x in row.items()} for h, row in loads.items()})
