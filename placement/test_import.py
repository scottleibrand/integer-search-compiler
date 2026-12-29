"""The importers on made-up clusters. The simulators here know the raw data only, not the package's snapshot."""
import copy
import importlib.util
import json
import math
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from random import Random

from isc_placement import check, openstack, proxmox
from isc_placement.importing import moves, script

HAS_SOLVER = importlib.util.find_spec("ortools")
GB = 2**30


def pve(g):
    """A cluster as the Proxmox API shows it."""
    nodes = [f"pve{i}" for i in range(1, g.randint(3, 5))]
    out = dict(resources=[dict(id=f"node/{n}", type="node", node=n, status="online", maxcpu=8, cpu=.1, maxmem=33*GB, mem=GB) for n in nodes],
               storage=[dict(storage="local", type="dir", content="iso"), dict(storage="ceph", type="rbd", content="images"),
                        dict(storage="san", type="lvm", shared=1, content="images", nodes=",".join(nodes[:2]))],
               ha_resources=[], configs={})
    free, vmid = {n: 31*GB for n in nodes}, 100
    for _ in range(g.randint(3, 9)):
        n, ram = g.choice(nodes), g.choice([4, 8, 12])*GB
        kind, status = g.choice(["qemu"]*7+["lxc"]), g.choice(["running"]*9+["stopped"])
        if status == "running" and free[n] < ram:
            continue
        free[n] -= ram*(status == "running")
        out["resources"].append(dict(id=f"{kind}/{vmid}", type=kind, vmid=vmid, name=f"vm{vmid}", node=n, status=status,
                                     maxcpu=g.choice([1, 2, 4]), maxmem=ram, template=0))
        store = g.choice(["ceph"]*6+["local"]+["san"]*(n in nodes[:2]))
        out["configs"][str(vmid)] = dict(scsi0=f"{store}:vm-{vmid}-disk-0,size=32G", ide2=g.choice(["none,media=cdrom", "ceph:vm-1-cloudinit,media=cdrom"]),
                                         net0="virtio=AA,bridge=vmbr0", memory=ram//2**20) | g.choice([{}]*9+[dict(hostpci0="0000:01:00.0")])
        if g.random() < .7:
            out["ha_resources"].append(dict(sid=f"vm:{vmid}", type="vm", state="started"))
        vmid += 1
    ids = [str(x["vmid"]) for x in out["resources"] if x["type"] != "node"]
    rules = out["ha_rules"] = []
    for i in range(g.randint(0, 3)):
        if len(ids) < 2:
            break
        vs = ",".join(f"vm:{v}" for v in g.sample(ids, 2))
        rules.append(g.choice([dict(type="resource-affinity", affinity="negative", resources=vs), dict(type="resource-affinity", affinity="positive", resources=vs),
                               dict(type="node-affinity", resources=vs, nodes=f"{nodes[0]}:2,{nodes[1]}", strict=1),
                               dict(type="node-affinity", resources=vs, nodes=nodes[0], strict=0),
                               dict(type="resource-affinity", affinity="negative", resources=vs, disable=1)]) | dict(rule=f"r{i}"))
    return out


def pve_moves(cluster, steps):
    """Carry out migrations as Proxmox would, and fail where it could not or where a rule breaks."""
    at = {str(x["vmid"]): x["node"] for x in cluster["resources"] if x["type"] in ("qemu", "lxc")}
    row = {str(x["vmid"]): x for x in cluster["resources"] if x["type"] in ("qemu", "lxc")}
    managed = {x["sid"][3:] for x in cluster["ha_resources"]}
    for v, src, dst in steps:
        assert at[v] == src and row[v]["type"] == "qemu" and row[v]["status"] == "running", v
        config = cluster["configs"][v]
        assert "hostpci0" not in config and config["scsi0"].split(":")[0] != "local", config
        assert not config["scsi0"].startswith("san") or dst in cluster["storage"][2]["nodes"].split(","), v
        at[v] = dst
        assert sum(row[u]["maxmem"] for u in at if at[u] == dst and row[u]["status"] == "running") <= 31*GB, dst
        for rule in cluster["ha_rules"]:
            vs = [x[3:] for x in rule["resources"].split(",") if x[3:] in managed and row[x[3:]]["status"] == "running"]
            if v not in vs or rule.get("disable"):
                continue
            if rule["type"] == "node-affinity" and rule["strict"]:
                assert dst in [n.split(":")[0] for n in rule["nodes"].split(",")], rule
            elif rule["type"] == "resource-affinity" and len(vs) == 2:
                assert (at[vs[0]] == at[vs[1]]) == (rule["affinity"] == "positive"), rule


def nova(g):
    """A cloud as Nova and Placement show it."""
    hs = [f"cmp{i}" for i in range(g.randint(3, 5))]
    inventory = lambda total, ratio, reserved=0: dict(total=total, reserved=reserved, allocation_ratio=ratio, max_unit=total, min_unit=1, step_size=1)
    out = dict(servers=[], server_groups=[], hypervisors=[], providers=[], aggregates=[
        dict(id=1, name="z1", availability_zone="z1", hosts=hs[:-1], metadata=dict(availability_zone="z1")),
        dict(id=2, name="fast", availability_zone=None, hosts=hs[:2], metadata=dict(ssd="true")),
        dict(id=3, name="own", availability_zone=None, hosts=hs[1:2], metadata=dict(filter_tenant_id="p1,p3"))])
    for i, h in enumerate(hs):
        out["hypervisors"].append(dict(id=str(i), hypervisor_hostname=h+".example", state="up", status=g.choice(["enabled"]*6+["disabled"]),
                                       service=dict(host=h, id=str(i), disabled_reason=None)))
        out["providers"].append(dict(uuid=f"rp{i}", name=h+".example", parent=None, allocations={}, inventories=dict(
            VCPU=inventory(8, 2.0), MEMORY_MB=inventory(17000, 1.0, 1000))))
    out["providers"].append(dict(uuid="ceph", name="ceph", parent=None, allocations={}, inventories=dict(DISK_GB=inventory(9999, 1.0))))
    for i in range(g.randint(3, 10)):
        h = g.randrange(len(hs))
        need = dict(VCPU=g.choice([1, 2, 4]), MEMORY_MB=g.choice([2048, 4096, 8192]))
        used = out["providers"][h]["allocations"]
        if sum(x["resources"]["MEMORY_MB"] for x in used.values())+need["MEMORY_MB"] > 16000:
            continue
        used[f"s{i}"] = dict(resources=need)
        out["providers"][-1]["allocations"][f"s{i}"] = dict(resources=dict(DISK_GB=10))
        out["servers"].append({"id": f"s{i}", "name": f"web {i}", "tenant_id": g.choice(["p1", "p2"]), "OS-EXT-SRV-ATTR:host": hs[h],
                               "OS-EXT-STS:vm_state": g.choice(["active"]*8+["stopped"]), "OS-EXT-STS:task_state": None,
                               "pinned_availability_zone": g.choice([None, None, "z1"]),
                               "flavor": dict(vcpus=1, ram=1, extra_specs=g.choice([{}]*6+[{"aggregate_instance_extra_specs:ssd": "true"},
                                              {"hw:cpu_policy": "dedicated"}, {"quota:cpu_shares": "10"}]))})
    ids = [x["id"] for x in out["servers"]]
    if len(ids) > 3:
        g.shuffle(ids)
        out["server_groups"] = [dict(id="g1", name="a", policy="anti-affinity", rules=dict(max_server_per_host=g.randint(1, 2)), members=ids[:3]),
                                dict(id="g2", name="b", policy=g.choice(["affinity", "soft-affinity"]), rules={}, members=ids[3:5]+["gone"])]
    if g.random() < .2:
        out["providers"][0]["allocations"]["a-migration"] = dict(resources=dict(VCPU=1, MEMORY_MB=1024))
    return out


def nova_moves(cloud, steps):
    """Live-migrate as the default scheduler filters would let it. A server claims its room on the new host first."""
    row, host = {x["id"]: x for x in cloud["servers"]}, {x["hypervisor_hostname"]: x["service"]["host"] for x in cloud["hypervisors"]}
    pools = {host[p["name"]]: p for p in copy.deepcopy(cloud["providers"]) if p["name"] in host}
    enabled = {x["service"]["host"] for x in cloud["hypervisors"] if x["status"] == "enabled"}
    at = {v: x["OS-EXT-SRV-ATTR:host"] for v, x in row.items()}
    for v, src, dst in steps:
        x = row[v]
        assert at[v] == src and x["OS-EXT-STS:vm_state"] == "active" and dst in enabled, v
        need = pools[src]["allocations"][v]["resources"]
        for r, d in need.items():
            i = pools[dst]["inventories"][r]
            used = sum(a["resources"].get(r, 0) for a in pools[dst]["allocations"].values())
            assert used+d <= math.floor((i["total"]-i["reserved"])*i["allocation_ratio"]) and d <= i["max_unit"], (v, r)
        groups = [a for a in cloud["aggregates"] if dst in a["hosts"]]
        assert x["pinned_availability_zone"] in (None, *(a["metadata"].get("availability_zone") for a in groups)), v
        own = [a["metadata"]["filter_tenant_id"].split(",") for a in groups if "filter_tenant_id" in a["metadata"]]
        assert not own or any(x["tenant_id"] in o for o in own), v
        specs = x["flavor"]["extra_specs"]
        assert "hw:cpu_policy" not in specs, v
        assert "aggregate_instance_extra_specs:ssd" not in specs or any("ssd" in a["metadata"] for a in groups), v
        pools[dst]["allocations"][v] = pools[src]["allocations"].pop(v)
        at[v] = dst
        for s in cloud["server_groups"]:
            if v in s["members"] and s["policy"] == "anti-affinity":
                assert sum(at.get(u) == dst for u in s["members"]) <= s["rules"]["max_server_per_host"], s
            assert v not in s["members"] or s["policy"] != "affinity" or len([u for u in s["members"] if u in at]) < 2, s


class Convert(unittest.TestCase):
    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_plans_work_on_the_platform(self):
        from isc_placement.solve import propose
        g, seen = Random(1), Counter()
        for make, module, run in ((pve, proxmox, pve_moves), (nova, openstack, nova_moves)):
            for i in range(300):
                cluster = make(g)
                nodes = [x["node"] for x in cluster["resources"] if x["type"] == "node"] if make is pve else [x["service"]["host"] for x in cluster["hypervisors"]]
                before = copy.deepcopy(cluster)
                s, notes = module.convert(cluster, drain=[g.choice(nodes)] if i % 2 else [])
                self.assertEqual(cluster, before)
                self.assertTrue(all(isinstance(x, str) for x in notes))
                if not s["vms"]:
                    continue
                r = propose(s | (dict(retire=1) if i % 2 == 0 else {}), 5, executable=True)
                if "plan" not in r:
                    seen[make.__name__, "none"] += 1
                    continue
                run(cluster, moves(s, r))
                seen[make.__name__, "moves"] += len(moves(s, r))
                if i % 2:
                    self.assertFalse(set(r["plan"]["assign"].values()) & set(s["offline"]))
        for k in ("pve", "nova"):
            self.assertGreater(seen[k, "moves"], 100, seen)

    def test_proxmox_notes(self):
        g = Random(3)
        c = pve(g)
        c["resources"] = [x for x in c["resources"] if x["type"] == "node"][:2]
        c["resources"].append(dict(type="node", node="pve9", status="offline"))
        vm = lambda i, **x: dict(type="qemu", vmid=i, node="pve1", status="running", maxcpu=2, maxmem=GB+1, template=0) | x
        c["resources"] += [vm(1), vm(2), vm(3), vm(4, type="lxc"), vm(5, status="stopped"), vm(6, node="pve9"), vm(7, template=1), vm(8)]
        c["configs"] = {"1": dict(scsi0="ceph:a"), "2": dict(scsi0="local:a"), "3": dict(scsi0="ceph:a", ide2="local:iso/x.iso,media=cdrom"),
                        "8": dict(virtio0="san:a", cpu="host,flags=+aes")}
        c["ha_rules"], c["ha_resources"] = [], []
        s, notes = proxmox.convert(c, drain=["pve2"], cpu_ratio="1.5", reserve_mb=1024)
        self.assertEqual(s["hosts"], dict(pve1=dict(cpu=12, ram=32*1024), pve2=dict(cpu=12, ram=32*1024)))
        self.assertEqual({v: x["eligible"] for v, x in s["vms"].items()}, {
            "1": ["pve1", "pve2"], "2": ["pve1"], "3": ["pve1"], "4": ["pve1"], "8": ["pve1", "pve2"]})
        self.assertEqual((s["vms"]["1"]["demand"], s["offline"]), (dict(cpu="2", ram=1025), ["pve2"]))
        text = "\n".join(notes)
        for part in ("storage that is not shared: 2, 3", "container has to restart to move: 4", "Not running, so they count for nothing. Their node may lack the room to start them: 5",
                     "Not online, so left out with their guests: pve9", "CPU type host"):
            self.assertIn(part, text)
        for change in (dict(ha_rules=[dict(type="new-kind", rule="x", resources="vm:1")]), dict(configs={}), dict(storage=None)):
            with self.assertRaises((ValueError, TypeError)):
                proxmox.convert(c | change)
        with self.assertRaises(ValueError):
            proxmox.convert({k: x for k, x in c.items() if k != "ha_rules"})

    def test_old_ha_groups(self):
        c = pve(Random(3))
        nodes = [x["node"] for x in c["resources"] if x["type"] == "node"]
        c["resources"] = [x for x in c["resources"] if x["type"] == "node"]+[
            dict(type="qemu", vmid=i, node=nodes[0], status="running", maxcpu=1, maxmem=GB) for i in (1, 2)]
        c["configs"] = {"1": {}, "2": {}}
        del c["ha_rules"]
        c |= dict(ha_groups=[dict(group="a", nodes=f"{nodes[1]}:3", restricted=1), dict(group="b", nodes=nodes[1])],
                  ha_resources=[dict(sid="vm:1", group="a"), dict(sid="vm:2", group="b")])
        s, notes = proxmox.convert(c)
        self.assertEqual(s["vms"]["1"]["eligible"], nodes[:2])
        self.assertEqual(s["vms"]["2"]["eligible"], nodes)
        self.assertTrue(any("Prefer some nodes" in x for x in notes))

    def test_collect(self):
        """Only the documented paths, with paging and the older HA groups."""
        c, asked = pve(Random(5)), []
        def get(path):
            asked.append(path)
            if path == "/cluster/ha/rules":
                raise RuntimeError("no such path")
            if path.endswith("/config"):
                return c["configs"][path.split("/")[4]]
            return {"/cluster/resources": c["resources"], "/storage": c["storage"], "/cluster/ha/resources": c["ha_resources"], "/cluster/ha/groups": []}[path]
        proxmox.convert(proxmox.collect(get))
        self.assertIn("/cluster/ha/groups", asked)
        cloud = nova(Random(5))
        def get(service, path):
            asked.append(path)
            if service == "placement":
                parts = path.split("/")
                if len(parts) == 2:
                    return dict(resource_providers=[dict(uuid=p["uuid"], name=p["name"], parent_provider_uuid=p["parent"]) for p in cloud["providers"]])
                return {parts[3]: next(p for p in cloud["providers"] if p["uuid"] == parts[2])[parts[3]]}
            key = {"/servers/detail": "servers", "/os-hypervisors/detail": "hypervisors", "/os-aggregates": "aggregates", "/os-server-groups": "server_groups"}[path.split("?")[0]]
            rows = cloud[key]
            if key == "aggregates":
                return {key: rows}
            if key == "server_groups":
                return {key: rows[int(path.split("offset=")[1]):][:1]}
            i = next((i+1 for i, x in enumerate(rows) if path.endswith("marker="+x["id"])), 0)
            return {key: rows[i:i+2]} | ({key+"_links": [dict(rel="next")]} if i+2 < len(rows) else {})
        self.assertEqual(openstack.collect(get), cloud)

    def test_openstack_notes(self):
        cloud = nova(Random(5))
        s = cloud["servers"][0]
        v, h = s["id"], s["OS-EXT-SRV-ATTR:host"]
        alone = cloud | dict(servers=[s], server_groups=[], hypervisors=[x | dict(status="enabled") for x in cloud["hypervisors"]])
        def fixed(**x):
            got, notes = openstack.convert(alone | dict(servers=[s | {"OS-EXT-STS:vm_state": "active", "flavor": dict(extra_specs={})} | x]))
            return got["vms"][v]["eligible"] == [h], "\n".join(notes)
        self.assertFalse(fixed()[0])
        for x, why in (({"OS-EXT-STS:vm_state": "stopped"}, "not running"), ({"OS-EXT-STS:task_state": "resizing"}, "middle of a task"),
                       (dict(flavor={}), "not shown"), (dict(flavor=dict(extra_specs={"trait:HW_CPU_X86_AVX": "required"})), "trait:HW"),
                       (dict(flavor=dict(extra_specs={openstack.SCOPE+"ssd": "s== true"})), "comparison")):
            stays, text = fixed(**x)
            self.assertTrue(stays, x)
            self.assertIn(why, text)
        child = alone | dict(providers=alone["providers"]+[dict(uuid="gpu", name="gpu", parent="rp0", inventories={}, allocations={v: dict(resources=dict(VGPU=1))})])
        self.assertEqual(openstack.convert(child)[0]["vms"][v]["eligible"], [h])
        for bad in (dict(server_groups=[dict(id="x", policy="odd", members=[])]), dict(providers=[]), dict(servers=[{"id": "x"}])):
            with self.assertRaises(ValueError):
                openstack.convert(alone | bad)

    def test_commands(self):
        s = dict(hosts={}, vms={"100": dict(current="a"), "new one": {}})
        plan = dict(steps=[dict(vm="100", to="b; reboot"), dict(vm="new one", to="a\nreboot")])
        out = script(s, plan, proxmox.line)
        self.assertIn("qm migrate 100 'b; reboot' --online\n", out)
        self.assertIn("set -e", out)
        self.assertEqual([x for x in out.splitlines() if not x.startswith("#")][1:], ["qm migrate 100 'b; reboot' --online"])
        self.assertIn("--live-migration --host b --wait 100", " ".join(openstack.line("100", "b")))
        with self.assertRaisesRegex(ValueError, "executable"):
            script(s, dict(assign={}), proxmox.line)

    @unittest.skipUnless(HAS_SOLVER, "requires solve extra")
    def test_command_line(self):
        run = lambda *args: subprocess.run([sys.executable, "-m", *args], capture_output=True, text=True)
        for name, make in (("proxmox", pve), ("openstack", nova)):
            with tempfile.TemporaryDirectory() as d:
                d = Path(d)
                (d/"raw.json").write_text(json.dumps(make(Random(7))))
                r = run("isc_placement."+name, "convert", str(d/"raw.json"))
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertIn("not checked", r.stderr)
                (d/"s.json").write_text(r.stdout)
                r = run("isc_placement", str(d/"s.json"), "--spare", "--seconds", "10")
                self.assertEqual(r.returncode, 0, r.stderr)
                (d/"r.json").write_text(r.stdout)
                r = run("isc_placement."+name, "commands", str(d/"s.json"), str(d/"r.json"))
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertTrue(r.stdout.startswith("#!/bin/sh"))


if __name__ == "__main__":
    unittest.main()
