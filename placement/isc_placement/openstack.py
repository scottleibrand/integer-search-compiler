"""Read an OpenStack cloud into a snapshot, and print the commands for a plan. Changes nothing.

`collect` needs openstacksdk and an administrator's credentials, and only sends GET requests to Nova and Placement.
Capacity, overcommitment and what each server takes come from Placement, as the scheduler sees them.
"""
import math
from fractions import Fraction

from . import require
from .importing import Notes, field, finish, main

# Extra specs that do not restrict the hosts of a server.
HARMLESS = ("quota:", "hw_rng:", "hw_video:", "hw:watchdog_action", "hw:boot_menu", "hw:cpu_sockets", "hw:cpu_cores", "hw:cpu_threads",
            "hw:cpu_max_", "os:")
SCOPE = "aggregate_instance_extra_specs:"
OPERATORS = {"=", "<in>", "<all-in>", "<or>", "==", "!=", ">=", "<=", "s==", "s!=", "s<", "s<=", "s>", "s>="}


def connect():
    """get(service, path) for the cloud in the usual environment variables or clouds.yaml."""
    import openstack
    cloud = openstack.connect()

    def get(service, path):
        # Newer versions tell which servers are bound to a zone. Older clouds answer 406 to them.
        for version in ("2.96", "2.79") if service == "compute" else ("1.29",):
            r = getattr(cloud, service).get(path, microversion=version)
            if r.status_code != 406:
                break
        if r.status_code != 200:
            raise RuntimeError(f"GET {path}: {r.status_code} {r.text[:200]}")
        return r.json()
    return get


def pages(get, path, key):
    out, mark = [], ""
    while True:
        page = get("compute", path+("&" if "?" in path else "?")+"limit=500"+mark)
        out += page[key]
        if not page[key] or not page.get(key+"_links"):
            return out
        mark = f"&marker={page[key][-1]['id']}"


def collect(get=None):
    get = get or connect()
    out = dict(servers=pages(get, "/servers/detail?all_tenants=1", "servers"), hypervisors=pages(get, "/os-hypervisors/detail", "hypervisors"),
               aggregates=get("compute", "/os-aggregates")["aggregates"], server_groups=[], providers=[])
    while True:
        page = get("compute", f"/os-server-groups?all_projects=True&limit=500&offset={len(out['server_groups'])}")["server_groups"]
        out["server_groups"] += page
        if not page:
            break
    for p in get("placement", "/resource_providers")["resource_providers"]:
        base = f"/resource_providers/{p['uuid']}"
        out["providers"].append(dict(uuid=p["uuid"], name=p["name"], parent=p.get("parent_provider_uuid"),
                                     inventories=get("placement", base+"/inventories")["inventories"],
                                     allocations=get("placement", base+"/allocations")["allocations"]))
    return out


def convert(cloud, *, drain=()):
    """(snapshot, notes). A server that the model cannot move faithfully stays on its host."""
    notes = Notes()
    for k in ("servers", "hypervisors", "aggregates", "server_groups", "providers"):
        require(k in cloud, f"the cloud data has no {k}")
    roots = {p["name"]: p for p in cloud["providers"] if p.get("parent") is None}
    name, open_, down, seen = {}, set(), set(), set()      # Nova names a host by its service, Placement by its hypervisor.
    for x in cloud["hypervisors"]:
        h = field(field(x, "service", dict, "a hypervisor"), "host", str, "the service of a hypervisor")
        require(h not in seen, f"host {h} has several hypervisors, such as bare metal. Leave it out of the data")
        seen.add(h)
        if x.get("state") != "up":
            down.add(h)
            continue
        require(field(x, "hypervisor_hostname", str, h) in roots, f"Placement has no provider for host {h}")
        name[h] = x["hypervisor_hostname"]
        if x.get("status") == "enabled":
            open_.add(h)
        else:
            notes.add("Disabled, so nothing moves there", h)
    require(name, "no host is up")
    if down:
        notes.add("Down, so left out with their servers", *down)
    require(set(drain) <= name.keys(), "drain names a host that is not up")

    zone, meta = dict.fromkeys(name, "nova"), {h: [] for h in name}
    for a in cloud["aggregates"]:
        for h in a["hosts"]:
            if h in name:
                meta[h].append(a.get("metadata", {}))
                zone[h] = a.get("availability_zone") or zone[h]
    odd = {k for rows in meta.values() for row in rows for k in row if k != "availability_zone" and not k.startswith("filter_tenant_id")}

    def values(h, k):
        return {x.strip() for row in meta[h] if k in row for x in row[k].split(",")}

    def lets_in(h, tenant):
        """Hosts in aggregates with filter_tenant_id take servers of the projects that any of these names, and no others."""
        named = {x.strip() for row in meta[h] for k, t in row.items() if k.startswith("filter_tenant_id") for x in t.split(",")}
        return not named or tenant in named

    classes, largest = {}, {}
    for h, n in name.items():
        for r, x in roots[n]["inventories"].items():
            what = f"{r} of {h}"
            largest[h, r] = field(x, "max_unit", int, what)
            classes.setdefault(r, {})[h] = math.floor((field(x, "total", int, what)-field(x, "reserved", int, what)) *
                                                      Fraction(str(field(x, "allocation_ratio", (int, float), what))))
    hosts = {h: {r: max(0, row.get(h, 0)) for r, row in classes.items()} for h in name}
    servers, fixed = {}, {}
    for x in cloud["servers"]:
        v = field(x, "id", str, "a server")
        require("OS-EXT-SRV-ATTR:host" in x, "servers do not name their host. Collect as an administrator")
        h = x["OS-EXT-SRV-ATTR:host"]
        if h is None or h in down:
            continue        # Shelved, not scheduled yet, or on a host that is down.
        require(h in name, f"server {v} is on unknown host {h}")
        servers[v] = x
        if x.get("OS-EXT-STS:task_state") is not None:
            fixed[v] = "is in the middle of a task"
        elif x.get("OS-EXT-STS:vm_state") not in ("active", "paused"):
            fixed[v] = "is not running, so it cannot move live"

    used, taken = {v: {} for v in servers}, {}
    for p in cloud["providers"]:
        for v, x in p["allocations"].items():
            mine = v in servers and name[servers[v]["OS-EXT-SRV-ATTR:host"]] == p["name"]
            if p.get("parent") is not None:
                if v in servers:
                    fixed.setdefault(v, "uses a device or a NUMA node of its host")
            elif mine:
                used[v] = x["resources"]
            elif p["name"] in name.values():
                # A migration under way or a leftover. It keeps its room.
                h = next(h for h, n in name.items() if n == p["name"])
                for r, d in x["resources"].items():
                    taken[h, r] = taken.get((h, r), 0)+d
                notes.add("Hold resources without running there, such as during a migration. That room is not used", v)
                if v in servers:
                    fixed.setdefault(v, "is in the middle of a task")
    for (h, r), d in taken.items():
        hosts[h][r] = max(0, hosts[h][r]-d)

    vms = {}
    for v, x in servers.items():
        h = x["OS-EXT-SRV-ATTR:host"]
        require(used[v], f"Placement has no allocation for server {v} on {h}. Run nova-manage placement heal_allocations")
        demand = {r: used[v].get(r, 0) for r in classes}
        require(used[v].keys() <= classes.keys(), f"server {v} uses a resource that host {h} does not offer")
        good = {g for g in open_ if all(d <= largest.get((g, r), 0) for r, d in used[v].items()) and lets_in(g, x.get("tenant_id"))}
        if "pinned_availability_zone" not in x:
            notes.add("Every server stays in its availability zone, as this version of Nova does not tell which ones have to")
            good = {g for g in good if zone[g] == zone[h]}
        elif x["pinned_availability_zone"] is not None:
            good = {g for g in good if zone[g] == x["pinned_availability_zone"]}
        flavor = field(x, "flavor", dict, f"server {v}")
        if "extra_specs" not in flavor:
            fixed.setdefault(v, "has a flavor whose extra specs are not shown")
        for k, want in flavor.get("extra_specs", {}).items():
            if k.startswith(SCOPE):
                if want.split()[:1] and want.split()[0] in OPERATORS:
                    fixed.setdefault(v, f"has extra spec {k}, with a comparison that is not supported")
                good = {g for g in good if want in values(g, k[len(SCOPE):])}
                odd.discard(k[len(SCOPE):])
            elif not k.startswith(HARMLESS):
                fixed.setdefault(v, f"has extra spec {k}, which may tie it to some hosts")
        vms[v] = dict(service=v, current=h, demand=demand, eligible=good | {h})
    caps = {}
    for g in cloud["server_groups"]:
        vs = [v for v in g.get("members", ()) if v in vms]
        policy = g["policy"] if "policy" in g else (g.get("policies") or [None])[0]
        if policy == "anti-affinity":
            caps[g["id"]] = (g.get("rules") or {}).get("max_server_per_host", 1)
            for v in vs:
                vms[v]["service"] = g["id"]
        elif policy == "affinity":
            if len(vs) > 1:
                for v in vs:
                    fixed.setdefault(v, "has to share a host with others")
        elif policy in ("soft-affinity", "soft-anti-affinity"):
            if vs:
                notes.add("In a group with a soft policy, which the plan ignores", *vs)
        else:
            raise ValueError(f"server group {g.get('id')} has unknown policy {policy}")
    for v, why in fixed.items():
        notes.add(f"Stay where they are, as each {why}", v)
        vms[v]["eligible"] = {vms[v]["current"]}
    late = [v for v in fixed if vms[v]["current"] in drain]
    if late:
        notes.add("Have to leave a host but cannot move, so there will be no plan", *late)
    for x in vms.values():
        x["eligible"] = sorted(x["eligible"])
    if odd:
        notes.add("Aggregates have metadata that some scheduler filters use. The plan ignores it", *odd)
    notes.add("Actual load, CPU models, ports with SR-IOV and any filters of your own are not checked. Nova checks its rules again at each move")
    used_caps = {g: n for g, n in caps.items() if any(x["service"] == g for x in vms.values())}
    return finish(hosts, vms, drain, service_caps=used_caps), notes.lines()


def line(v, h):
    return ["openstack", "--os-compute-api-version", "2.30", "server", "migrate", "--live-migration", "--host", h, "--wait", v]


if __name__ == "__main__":
    main("openstack", collect, convert, line)
