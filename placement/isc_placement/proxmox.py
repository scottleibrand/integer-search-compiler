"""Read a Proxmox VE cluster into a snapshot, and print the commands for a plan. Changes nothing.

Run `collect` on a node of the cluster. It only sends GET requests, through pvesh.
"""
import json
import re
import subprocess
from fractions import Fraction
from itertools import combinations

from . import require
from .importing import Notes, field, finish, main

DISK = re.compile(r"(?:ide|sata|scsi|virtio|efidisk|tpmstate|unused)\d+")
SHARED = {"nfs", "cifs", "cephfs", "rbd", "iscsi", "iscsidirect", "glusterfs", "zfs"}     # "zfs" is ZFS over iSCSI, not a local pool.
MB = 2**20


def pvesh(path):
    done = subprocess.run(["pvesh", "get", path, "--output-format", "json"], capture_output=True, text=True)
    if done.returncode:
        raise RuntimeError(f"pvesh get {path}: {done.stderr.strip()}")
    return json.loads(done.stdout)


def collect(get=pvesh):
    out = dict(resources=get("/cluster/resources"), storage=get("/storage"), ha_resources=get("/cluster/ha/resources"))
    try:
        out["ha_rules"] = get("/cluster/ha/rules")      # From Proxmox VE 9.
    except RuntimeError:
        out["ha_groups"] = get("/cluster/ha/groups")
    out["configs"] = {str(x["vmid"]): get(f"/nodes/{x['node']}/qemu/{x['vmid']}/config") for x in out["resources"]
                      if x.get("type") == "qemu" and x.get("status") == "running"}
    return out


def split(text):
    return [x.strip() for x in re.split(r"[,; ]+", text) if x.strip()]


def stuck(config, shared):
    """Why a VM cannot move while it runs, or None."""
    for k, x in sorted(config.items()):
        if k == "lock":
            return "locked"
        if re.fullmatch(r"hostpci\d+", k) or re.fullmatch(r"usb\d+", k) and "spice" not in str(x):
            return "uses a device of its host"
        if k == "affinity":
            return "is pinned to CPUs of its host"
        if DISK.fullmatch(k):
            volume = str(x).split(",")[0].removeprefix("file=")
            if volume in ("none", "cdrom"):
                if volume == "cdrom":
                    return "uses a device of its host"
                continue
            if ":" not in volume or volume.split(":")[0] not in shared:
                return "has a disk or image on storage that is not shared"
    return None


def convert(cluster, *, drain=(), cpu_ratio="4", reserve_mb=2048):
    """(snapshot, notes). A guest that the model cannot move faithfully stays on its node."""
    notes, ratio = Notes(), Fraction(str(cpu_ratio))
    require(ratio > 0 and int(reserve_mb) >= 0, "bad cpu_ratio or reserve_mb")
    for k in ("resources", "storage", "ha_resources", "configs"):
        require(k in cluster, f"the cluster data has no {k}")
    require("ha_rules" in cluster or "ha_groups" in cluster, "the cluster data has neither ha_rules nor ha_groups")
    hosts, down = {}, set()
    for x in cluster["resources"]:
        if x.get("type") == "node":
            h = field(x, "node", str, "a node")
            if x.get("status") != "online":
                down.add(h)
                continue
            ram = field(x, "maxmem", int, f"node {h}")//MB-int(reserve_mb)
            require(ram > 0, f"node {h} has no memory left after the reserve")
            hosts[h] = dict(cpu=int(field(x, "maxcpu", (int, float), f"node {h}")*ratio), ram=ram)
    require(hosts, "no node is online")
    if down:
        notes.add("Not online, so left out with their guests", *down)
    require(set(drain) <= hosts.keys(), "drain names a node that is not online")
    storage = {}
    for x in cluster["storage"]:
        name = field(x, "storage", str, "a storage")
        if str(x.get("shared", 0)) == "1" or x.get("type") in SHARED:
            storage[name] = set(split(x["nodes"])) if x.get("nodes") else set(hosts)
    vms, fixed = {}, set()
    for x in cluster["resources"]:
        if x.get("type") not in ("qemu", "lxc") or str(x.get("template", 0)) == "1":
            continue
        v, h = str(field(x, "vmid", (int, str), "a guest")), field(x, "node", str, "a guest")
        if h in down:
            continue
        if x.get("status") != "running":
            notes.add("Not running, so they count for nothing. Their node may lack the room to start them", v)
            continue
        require(h in hosts, f"guest {v} is on unknown node {h}")
        row = vms[v] = dict(service=v, current=h, demand=dict(cpu=str(Fraction(str(field(x, "maxcpu", (int, float), f"guest {v}")))),
                                                              ram=-(-field(x, "maxmem", int, f"guest {v}")//MB)))
        require("/" not in row["demand"]["cpu"], f"guest {v}: unexpected maxcpu")
        if x["type"] == "lxc":
            notes.add("Stay where they are, as a container has to restart to move", v)
            fixed.add(v)
            continue
        require(v in cluster["configs"], f"the cluster data has no config of guest {v}")
        config = cluster["configs"][v]
        why = stuck(config, storage)
        if why:
            notes.add(f"Stay where they are, as each {why}", v)
            fixed.add(v)
            continue
        good = set(hosts)
        for k, disk in config.items():
            volume = str(disk).split(",")[0].removeprefix("file=")
            if DISK.fullmatch(k) and volume != "none":
                good &= storage[volume.split(":")[0]]
        row["eligible"] = good
        if str(config.get("cpu", "")).split(",")[0].removeprefix("cputype=") == "host":
            notes.add("Have CPU type host. They can only move between nodes with the same kind of CPU, which is not checked", v)
    managed = {str(field(x, "sid", str, "an HA resource")).split(":")[-1]: x for x in cluster["ha_resources"]}

    def members(text):
        return [v for v in (sid.split(":")[-1] for sid in split(text)) if v in vms and v in managed]

    def only(vs, nodes):
        for v in vs:
            if v not in fixed:
                vms[v]["eligible"] &= nodes
    apart = set()
    for x in cluster.get("ha_groups") or ():
        nodes = {n.split(":")[0] for n in split(field(x, "nodes", str, "an HA group"))}
        vs = [v for v, y in managed.items() if v in vms and y.get("group") == x.get("group")]
        if str(x.get("restricted", 0)) == "1":
            only(vs, nodes)
        elif vs:
            notes.add("Prefer some nodes. The plan ignores that, and Proxmox may move them back", *vs)
    for x in cluster.get("ha_rules") or ():
        if str(x.get("disable", 0)) == "1":
            continue
        what = f"HA rule {x.get('rule')}"
        kind, vs = field(x, "type", str, what), members(field(x, "resources", str, what))
        if kind == "node-affinity":
            nodes = {n.split(":")[0] for n in split(field(x, "nodes", str, what))}
            require(x.get("affinity", "positive") in ("positive", "negative"), f"{what}: unknown affinity")
            if x.get("affinity") == "negative":
                nodes = set(hosts)-nodes
            if str(x.get("strict", 0)) == "1":
                only(vs, nodes)
            elif vs:
                notes.add("Prefer some nodes. The plan ignores that, and Proxmox may move them back", *vs)
        elif kind == "resource-affinity":
            if field(x, "affinity", str, what) == "negative":
                apart |= {tuple(sorted(p)) for p in combinations(vs, 2)}
            else:
                require(x["affinity"] == "positive", f"{what}: unknown affinity")
                if len(vs) > 1:
                    notes.add("Stay where they are, as they have to share a node with others", *vs)
                    fixed |= set(vs)
        else:
            raise ValueError(f"{what} has unknown type {kind}")
    for v, row in vms.items():
        row["eligible"] = [row["current"]] if v in fixed else sorted(row["eligible"] | {row["current"]})
    late = [v for v in fixed if vms[v]["current"] in drain]
    if late:
        notes.add("Have to leave a node but cannot move, so there will be no plan", *late)
    notes.add(f"Every node offers {cpu_ratio} virtual CPUs per CPU thread (--cpu-ratio) and keeps {reserve_mb} MB of memory free (--reserve-mb)")
    notes.add("Actual load, network and disk space are not checked")
    return finish(hosts, vms, drain, apart=[list(p) for p in sorted(apart)]), notes.lines()


def line(v, h):
    return ["qm", "migrate", v, h, "--online"]


if __name__ == "__main__":
    main("proxmox", collect, convert, line, extra=[
        ("--cpu-ratio", dict(default="4", help="virtual CPUs per CPU thread (default 4)")),
        ("--reserve-mb", dict(type=int, default=2048, help="memory each node keeps for itself (default 2048)"))])
