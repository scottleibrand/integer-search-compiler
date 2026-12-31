# Offline placement replay

[Public packing benchmarks and Lean replay](BENCHMARKS.md) cover 20–500 items. The [larger sweep](vectorpack/README.md) proves 309 minima and improves 323 published heuristic counts.

Start with the [synthetic snapshot](examples/snapshot.json) and [candidate plan](examples/plan.json).
From this directory, Python 3.10+ works without dependencies.

```sh
python -m isc_placement examples/snapshot.json examples/plan.json
python -m unittest
# Optional installation from this directory
pip install .
isc-placement examples/snapshot.json examples/plan.json
```

Call `isc_placement.check(snapshot, plan)` with dictionaries. Expect one move and
peak utilization 15/16. A rejected candidate raises ValueError (CLI exits 2).
It says nothing about other possible plans. Use `read(path)` to reject duplicate JSON keys.

* Hosts map IDs to residual capacities. Subtract unmanaged reservations first.
  Every demand must have the exact same resource keys. Use integers or unsigned
  decimal strings in consistent units per resource. JSON floats are rejected.
* Each VM has a service, demand and optional current host (absent or null means
  new, no move). Optional eligible lists default to all hosts. Empty means none.
* Optional service_caps apply per host. Missing services have no cap. Each apart
  pair forbids colocation. `domain_caps` spreads a service over racks, power feeds
  or zones, see [below](#failure-domains). Offline hosts cannot receive VMs. The plan names
  exactly retire additional distinct online hosts to remove (default zero).
* Assign every required VM exactly once, except for removed pool members.
  By default peak is the maximum load/capacity over all
  resource-host pairs. Zero capacity permits zero usage only, contributing zero.
  A positive starting load on a zero-capacity resource must leave even under
  `no_worse`. Otherwise its utilization has no finite value.
* `"existing_violations": "no_worse"` (default `"forbid"`) tolerates hosts that
  start over a capacity or service cap. Such a host may keep or lose what it has,
  but receives nothing that uses that resource or service, even if departures
  bring it back under. This also rules out leaving and returning to the same
  over-limit host with a demand for that resource or service. An apart pair
  that already shares a host may stay there, but may not reunite after separating.
  The receipt lists each starting violation and its final value.
* `"forbidden_assignments": [{"p":"b","q":"a"}]` rejects final assignments where
  every listed VM is on its listed host. Each row excludes one combination.
  These exclusions do not restrict intermediate steps.
* `"move_cost"` on a VM is a nonnegative integer, default 1. `"max_moves"` on the
  snapshot limits the number of moved VMs. Placing a new VM is not a move.
  `"max_moves_by_service": {"control": 1}` also limits one service. To move such
  VMs only if nothing else works, give them a `move_cost` above the sum of all
  other costs. That still ranks below placing optional VMs. To rule them out
  even then, search with a limit of 0 first and raise it if VMs are left over.
* `"departure_credit": {"cpu": 0}` keeps a departing VM's load of that resource on
  the host it leaves, and counts arrivals in full. The default is 1. A decimal
  string such as `"0.5"` frees that share of the load. Limits, peak
  and reported loads all use this figure. Retiring a host clears it. In a sequence, a VM that
  leaves and returns counts twice. Detours also leave load at intermediate
  hosts, and the receipt counts that load. This option cannot be combined with `pools`.
* `"objective": {"peak_resources": ["cpu"], "peak_over": "changed_hosts"}` limits
  which utilizations the peak covers. The default is every resource on
  `"all_hosts"`. A changed host gains or loses a VM, or holds a pool member whose
  demand changes. The receipt then adds `overall_peak`.
* A new VM may be `"optional": true` with an integer `"priority"` (default 0).
  Placing one VM beats placing any number with lower priority. With equal
  priorities the most VMs are placed, whatever their size. Placing VMs
  comes before saving moves. Set `max_moves` to 0 to leave existing VMs alone.
  The receipt lists `unplaced`. `blocked` checks one extra arrival per declared
  eligible host. An alternative or time-limited plan can omit a VM that fits.
* `"pools": {"web": {"remove": 2, "redistribute": "equal"}}` removes that many placed
  VMs of service `web`. The pool's total demand, new members included, is split equally among
  the members that stay. `"proportional"` splits it by the declared demand of each survivor.
  With `["equal", "proportional"]` the plan must fit both ways, the peak is the higher
  one, and the receipt adds `loads_by_split` and `peak_by_split`. With several pools, all use the
  same way at a time. The search tries every choice of removed VMs for
  proportional pools and refuses more than 500. `explain` does not support them.
  The plan lists `removed`. Removal is not a move. `steps` do not work with pools.
* `"soft_limits": {"b": {"cpu": 60}}` sets a lower limit, in the units of the
  capacity, that a step may exceed only to relieve a hotter host. See
  [below](#soft-limits).
* `"end_limits": {"b": {"cpu": 82}}` sets the most that a host may carry once the plan is done.
* `"end_percentiles"` sets end limits that some time steps may exceed, such as a 95th percentile over business hours. `"targets"` lists hosts that should meet their end limits if they can, and
  `"existing_end_violations": "no_worse"` lets hosts stay over them. See [below](#percentiles-and-targets).
* `"arrival_limits": {"b": {"ram": 126}}` sets the most that a host may carry right after a VM moves to it, so capacity minus 2 keeps 2 free after any arrival or exchange. See
  [room for moves](#room-for-moves).
* `"host_failure": {"takeover": {"gw": ["nic"]}}` requires that any one host may fail once the plan is done. See
  [surviving a host failure](#surviving-a-host-failure).
  Moves may go over it, up to the capacity. See [below](#end-limits).
* The receipt contains exact rational strings and SHA-256 identifiers for sorted
  compact Python JSON. Recompute it for comparison. It is unsigned. Keep inputs
  and outputs private, including host IDs in errors and receipts.

## Checking the input

A snapshot can be valid and still wrong, and then every plan and proof is about the wrong numbers.

```sh
python -m isc_placement snapshot.json --check-input
```

This makes no plan. `valid` is false, with the `error` and exit code 1, if the snapshot is refused. `warnings` lists what is allowed but looks like a mistake.
Each has a `kind`, the `resource`, a `note`, the `count` and up to ten `places`, the worst first:

| Kind | What it means |
| --- | --- |
| `zero_limit` | a capacity or limit of 0 for something that is in use |
| `capacity_differs`, `never_fits`, `far_over_capacity`, `limit_above_capacity` | likely mixed units: a host 10 times larger or smaller than usual, a VM larger than any host, a load over 1.5 times the capacity, an end limit above the capacity |
| `zero_samples`, `no_load`, `few_steps`, `no_host_load` | likely missing data: readings of 0 in a load that is never near 0, nothing but 0, a percentile over few time steps, a host without `host_load` |
| `stuck`, `flat`, `spike`, `same_series` | readings that are likely not real: one value for a long stretch or at all times, a lone peak 5 times above the rest, two with the same series |
| `overcounted`, `unexplained` | the VMs add up to clearly more than their host has, or explain less than half of it |

Searches with a time series, `--curve` and `--headroom` put the same list in their result as `input_warnings`, if there are any. Warnings change no number and stop nothing.
A warning can be about something real, and a wrong number that looks like the others gives none. The checks of whole series need numpy, which comes with the `solve` extra.
In Python, use `inspect(snapshot)` from `isc_placement.inputs`. The places name hosts and VMs, so take them out before you share them.

## Reading a Proxmox or OpenStack cluster

These read a cluster into a snapshot. They only read, and only print the commands for a plan. They have been tested on made-up data in the
documented formats, but not on a live cluster yet. Try them on one that does not matter, and please report what goes wrong.

```sh
python -m isc_placement.proxmox collect > cluster.json        # On a Proxmox node. Uses pvesh.
python -m isc_placement.proxmox convert cluster.json > snapshot.json
isc-placement snapshot.json --spare --seconds 60 > result.json   # Or --fit, or --executable with a balance.
python -m isc_placement.proxmox commands snapshot.json result.json
```

For OpenStack, put `openstack` in place of `proxmox`. `collect` then needs `openstacksdk` and an administrator's credentials, and
takes capacity, overcommitment and what each server uses from Placement. `convert --drain HOST` makes every VM leave a host.

A VM that the snapshot cannot describe faithfully stays where it is, and the notes on stderr say why. Examples are local
disks, passthrough devices, containers, dedicated CPUs, and VMs that have to stay together. Read the notes: they also say what is not checked, such as
actual load. An answer that a VM does not fit holds with those VMs in place. On Proxmox every node keeps `--reserve-mb` of memory
and offers `--cpu-ratio` virtual CPUs per thread. Set both to what you accept.

| | Kept as rules |
|---|---|
| Proxmox | memory, virtual CPUs, storage each node can reach, HA rules or restricted HA groups |
| OpenStack | every resource class of Placement, anti-affinity groups, zones, aggregates by extra specs or project, disabled hosts |

The cluster file has the names and settings of your VMs. Keep it private.

## Auditing a Kubernetes cluster

This reads a cluster and reports what could go wrong. It changes nothing, and does not replace the scheduler. It has been tested on
made-up clusters in the format of the API, but not on a live one yet.

```sh
python -m isc_placement.kubernetes collect > cluster.json     # Runs `kubectl get` only.
python -m isc_placement.kubernetes audit cluster.json --hosts hosts.json --usage usage.json
```

`collect` leaves out environment variables, commands, images and annotations. The file still has the names and labels of your pods and nodes, so keep it private.
The two extra files are optional, and the report says what it could not check without them:

* `hosts.json` says which physical host each node is on: `{"node-1": "kvm-7", "node-2": "kvm-7"}`.
* `usage.json` comes from the cluster's Prometheus: after `kubectl port-forward` to it, run `python -m isc_placement.kubernetes usage http://localhost:9090 > usage.json`.
  It reads the container metrics of cAdvisor and keeps the highest value of each pod in every five minutes, where CPU is an average over four samples, for `--days` and `--step`. `--scrape` is the
  time between samples. Prometheus forgets, so save the file and pass it to the next run with `--add` to look back further.
* You can also write `usage.json` yourself. It has the real use of each pod: `{"namespace/pod": {"cpu": [0.2, 1.4], "memory": [1e9, 2e9]}}`, in cores and bytes. All lists have the same length and time steps.
  Use the highest value of each step. An average hides the peaks. `null` stands for no data.
* A pod can also have `"requests": {"cpu": 0.5, "memory": 1e9}`. They override what the audit works out from `cluster.json`, one resource at a time, so give what the scheduler
  reserves in all: the sum over the containers, or the most that init containers need if that is more, plus sidecars and the pod's `overhead`. The audit works out just that, so leave
  `requests` out unless you know better. `kube_pod_container_resource_requests` leaves out init containers and overhead, and the sum of it would be too low for some pods.
* The export has the form `{"start": 1767225600, "step": 300, "pods": {...}, "nodes": {"node-1": {"cpu": [...], "memory": [...]}}}`. `start` is the end of the first step in seconds since 1970 UTC, and
  lets the report give dates. `nodes` has the highest use of all pods of a node together. A step hides when in it each pod had its peak, so adding up the pods can say too much.
  Without `nodes` the audit has to do that, and says "at most". System processes outside of pods are in neither. If you write the file yourself, use the queries at `NODE_CPU` and
  `NODE_MEMORY` in `isc_placement/kubernetes.py`. The totals about double the time of an export.

| Part | What it finds |
|---|---|
| One failure takes out too much | a node, physical host or zone with all replicas of a workload, most members of a StatefulSet, static pod or the control plane, or more than a disruption budget allows. Where a node is also a host or zone of its own, it is listed once. A budget has one line with all failures that break it |
| No room for the pods of a lost host | whether they have room elsewhere by their requests, if all others stay. A pod that fits nowhere even alone is named, with its request, the most that is free on a node, and the moves of others that would make room, with a lower bound on how many it takes. Those make room for that one pod, before the other lost pods are placed. Up to 400,000 pods times nodes, the solver looks on in the time that is left. The rest is judged without it |
| Pinned pods | those that may run on no node but the ones that fail, such as a storage daemon with a `nodeSelector` for its node. They are listed once, and the rest is judged without them |
| Room, but the scheduler may miss it | an order in which some lost pods get stuck, or pods for which there is no proof that this cannot happen |
| Maintenance is blocked | budgets that never allow an eviction, or not now, with the ready and required pods, and pods with two budgets. A pod can be not ready on purpose, such as at its limit of connections, so this need not be an outage |
| Pending pods | whether one fits now, after moving others, or not at all |
| Real load over `--limit` of a node | the pods that use more than they request, and whether moving pods is enough or the cluster is too small |

**In any order.** The scheduler places one pod at a time and never looks back, so room alone is not enough. For each lost node or host, the audit tries to prove that every lost pod
finds a node whatever the order and whichever of the possible nodes the scheduler picks for the others. The proof counts what others would have to use up to close
every node to a pod, so it is easier in large clusters with some room. `python -m isc_placement.kubernetes prove cluster.json NODE...` prints it as a Lean file. The file takes the free
amounts, the requests, the zones and the nodes that suit each pod as given. The proof assumes that no other pod arrives, leaves or grows in the meantime.
Without a proof, the audit tries a few orders and names one that fails, if there is one.

The rules are requests, node labels, taints, volumes, host ports, required affinity and anti-affinity in any domain, and spread that is `DoNotSchedule`. A lost node stays registered
until someone deletes it, and a required spread then counts it as an empty place. Pods can wait for that reason alone, and the audit says so. `nodeTaintsPolicy: Honor` avoids it.

"Does not fit" is proven. Whether moving pods cools a node is judged with the highest use of each pod in a step added up, so "is not enough" may be too strict. "Is not enough" and "full" hold with the pods under `kept_in_place` where they are: those with a required spread, rules about zones or being near others, or
claims for devices. Pods without a controller, static pods and those of a DaemonSet stay too. To move a pod is to restart it, and the report does not check whether budgets allow that.
Preferences, priorities and preemption are ignored.

**Large clusters.** With 1,000 nodes, 30,000 pods and 500 physical hosts, all made up, the audit without usage took about 25 seconds. From 400,000 pods times nodes on, the solver no longer gets
the whole cluster. Pending pods and hot nodes then get an answer from single moves alone, or "undecided". Usage files get large, so use `--step 3600` for more than about 5,000 pods.

**Pods that were replaced.** A new version gives the pods of a Deployment new names. The history of an old pod counts for a pod of the same workload that has no data for that time, one for one.
So past load is on the nodes of today's pods. The report says how many old pods were used and how many no pod took over from.

## Failure domains

A rack, a power feed or a zone can take several hosts down at once. Name the domain
of every host, then cap how many VMs of a service each domain may hold:

```json
"domains": {"rack": {"h1": "r1", "h2": "r1", "h3": "r2"},
            "power": {"h1": "A", "h2": "B", "h3": "A"}},
"domain_caps": {"rack": {"web": 1}, "power": {"web": 2}}
```

Every cap holds in the final state and after each step. A swap counts as one step, and
moves within a domain are always allowed. VMs on offline hosts count toward no domain. Under
`no_worse`, a domain that starts over its cap may keep the VMs it has and shift them
between its hosts, but takes in no others of that service. `explain` never raises
these caps. If one of them is what makes a plan impossible, it reports no plan.

## Order of moves

`check` alone covers the final state. `check_sequence(snapshot, steps)` also tests
every arrival, with the source still holding the VM until the destination has it.

```python
steps = [{"vm": "p", "to": "b"}, {"swap": ["q", "r"]}]
```

A step is a move, a placement of a new VM, or a declared swap, whose two VMs change
places at once. Limits are tested on the hosts that receive a VM. The end state
must pass `check`. A plan with a `steps` key gets the same test from `check`.
`order(snapshot, plan)` finds steps that move each VM once, directly, or returns
None if no such order exists. It does not try swaps or a stop on a third host.

### Soft limits

A step that leaves its destination above a soft limit is allowed only if, with
loads as of that step and each divided by its own host's capacity:

* the destination ends below where the source started
* the source ends below where it started
* the destination ends strictly below its hard ceiling

The ceiling defaults to capacity. For example, set `"soft_limits": {"b": {"cpu": 60}}`
and `"hard_limits": {"b": {"cpu": 80}}` on a host with capacity 100. An arrival
to 75 from a source at 78% can qualify. An arrival to 80 cannot. These ceilings
apply only to the exception above a soft limit. They do not change the capacity
used for utilization, the final-state limits or the peak objective.

Each VM is compared with its own source, one step at a time. A new VM or one
from an offline host has no known source load, so it gets no exception. A step
that adds nothing to a resource already above its soft limit is judged too.
Departures count as `departure_credit` says. A swap is one step for both hosts.
`check` can judge this only if the plan has `steps`, as `soft_limits_checked`
in the receipt says. `propose` always returns steps when soft limits are set.

### End limits

Capacity applies after every step and at the end. To let a host get a little busier on
the way but not in the result, set its capacity to what it may reach and its end limit
to where it has to finish. For a host that starts at 82, this allows one more point
during the moves:

```json
"hosts": {"a": {"cpu": 83}},
"end_limits": {"a": {"cpu": 82}}
```

A lower end limit requires relief. The only exceptions are those [below](#percentiles-and-targets). Under `existing_violations`, `no_worse`, a host that starts
above its end limit has to finish at or below it. With partial `departure_credit`, what a
VM leaves behind at a temporary stop counts. Utilization and the peak objective still
divide by capacity. `explain` can raise an end limit and reports it as `end_limit`.
Lean replay and the proofs that no plan is possible cover these limits too.

If a plan is split into nights, no stopping point before the last leaves a host above both its end limit and
its starting load. A plan that is cut off within a night can still leave a host over its end limit, up to its capacity.

### Percentiles and targets

```json
"end_percentiles": {"a": {"cpu": {"limit": 35, "percentile": 95, "steps": [54, 55, 56, 57]}}},
"targets": ["a", "b"],
"existing_end_violations": "no_worse"
```

* `end_percentiles` needs a time series. `steps` are the time steps that count, from 0, such as those in business hours. Without it all count. The percentile goes by nearest rank: with 200 steps, the 95th is
  the 190th from the lowest, so 10 may be over the limit. Give `may_exceed`, the number of steps that may be over, instead of `percentile` to choose that yourself. Prometheus and others interpolate between two ranks,
  which can be a little higher. `"interpolate": true` next to `percentile` does exactly that. It counts once the plan is done, not during the moves. The receipt has the percentile before and after.
  A resource can also have a list of these instead of one, and all of them count. For the highest of the daily percentiles, give one per day with the `steps` of that day. One over all days together can hide a bad day.
  Leave out the time steps for which a host has no data. Under `no_worse`, and for a target that is missed, none of them gets worse.
  The search knows these limits exactly, so `infeasible_unverified` means that the solver found no plan to exist, and not only that a stricter limit fails.
* `targets` are hosts whose end limits and percentiles are a goal and not a must. As many as possible are met, and only then the usual goal counts: the fewest moves, or the balance with its price of moves. One that
  is missed ends no worse than it starts. The receipt has `met` and `unmet`. The objective `targets` counts the missed ones, and `at_least` is how many every plan misses. It counts the VMs that have to leave each target whatever comes in, and what the solver adds to that. The `at_least` of the cost has that too.
  Both can stay low, so more time can help.
  `--bound` gives the bounds from what has to leave each target alone, for each number of targets met, and with `--lean` a proof of them. They hold for any plan, whatever arrives and in any order.
  With a balance objective that proof goes to a second file, whose name ends in `-targets`.
  On full sites the search looks for chains, in which each VM goes where the one before it left. Meeting every target can then take many moves. Use `max_moves` or `--curve` to see what fewer moves can do.
* `existing_end_violations` set to `no_worse` lets every host that starts over an end limit or percentile stay there, but not get worse. Without it, each host has to meet its limits, also one that no move touches.
* `targets` do not work with optional VMs, `retire`, pools or soft limits, and `end_percentiles` not with the last three or `departure_credit`. `--fit`, `--new-hosts` and `how_many()` leave targets as they are.

### Room for moves

Some hypervisors need free memory or disk on a host that receives a moved VM. An arrival
limit keeps it free after every such move, including both sides of an exchange and
temporary stops:

```json
"hosts": {"b": {"ram": 128}},
"arrival_limits": {"b": {"ram": 126}}
```

The limit counts only resources that the arriving VM uses. New VMs, which have no
current host, may fill the host up to its capacity, so orders place them after the moves. A host may start above its limit, and
then it takes no moved VM until enough others have left. Searches return steps when this limit is set. Checking a final
state alone does not test it, and `arrival_limits_checked` in the receipt says whether it was tested. Lean replay needs steps for it.
Arrival limits do not work with `pools`.

### Surviving a host failure

With `host_failure`, every plan has to leave a fleet in which any one host can fail:

```json
"host_failure": {
  "takeover": {"gw": ["nic", "cpu"]},
  "down": ["batch"],
  "limits": {"b": {"nic": 25}}
}
```

* If a host with a `gw` VM fails, the other `gw` VMs take on equal parts of its `nic` and `cpu` load where they
  run. The VM does not start elsewhere. If none is left to take over, the plan is refused.
* VMs of services in `down` stay down. So do all that are not listed, with `"others": "down"`. `restart` then lists
  the exceptions.
* Every other VM has to start on another host, and there must be room for all of them together. Eligibility, service caps,
  `apart` and domain caps apply to them. The plan's `recovery` says where each one starts. A plan without it is checked by a
  search, which can miss a way in a hard case and then says that it found none.
* `limits` replaces the capacity of a host during a failure, higher or lower. Without it capacity applies.
* `hosts` lists the hosts that may fail. Without it that is every online host that the plan does not retire.

Hosts have to meet all limits then, even if `no_worse` excuses them otherwise. `forbidden_assignments`, end limits, arrival limits and
limits on moves do not apply after a failure. For each host that may fail the receipt names where VMs `restart`, which stay
`down`, and the `tightest` resource, the one with the highest load relative to its limit.

This judges the fleet at the end of the plan. It does not check a failure during the moves or between nights, nor two
failures at once. It does not work with `pools` or `explain`. Lean replay covers it, except for temporary stops with
partial `departure_credit`. Proofs that no plan exists or that none is better leave it out and say so.

With time series, takeover is judged at each time step, with what the lost VM used then. A VM starts on
the same host at every step. Load in `host_load` that no VM explains goes down with its host.

### Finding an order

For a fixed assignment, moves sharing a host form connected components.
An arrival sees only the state of its destination, and a move changes only
its two endpoints. After checking global constraints, the planner searches
each component separately with one shared branch budget. A timeout is
inconclusive. When a group of moves block each other, `propose` first
looks for a blocked pair, then drops unnecessary assignments. For conflicts
with up to 12 candidate assignments it also checks smaller subsets while
time remains. Larger conflicts and early stops can yield a sufficient set
without establishing that it is the smallest. The solver can exclude that
set across plans because extra arrivals cannot clear a capacity, separation
or service conflict. With soft limits an arrival can help by making a source
hotter, so other failures rule out one assignment at a time. After the first
failure it also looks for plans that split into a few rounds of moves, each of
which fits in any order. With optional VMs these plans get most of the time, because they place as
many as an order allows, while the fullest layouts often have no order. It then adds
one more optional VM at a time to the best plan. Each layout is ordered as soon as it is found, and an
order search gets only part of the remaining time. If a layout has no
order, the planner keeps the moves that still make room for new VMs. If time runs
out it returns the best plan with an order, with `"stopped": "time limit"` and a `reason`.
`seconds` in the result says how long each stage took, and the `total`. If a layout placed more optional VMs than the plan
does, but no order was found for it, `fits_without_order` gives that layout.
Then look at swaps or a stop on a third host before adding capacity. [Components.lean](Components.lean) proves the equivalence for
independent transitions. The Python partition and host model remain trusted.

Run `python bench_order.py` to try synthetic disjoint exchanges. For comparison,
run the same script on stdin in the `placement` directory of revision
`37124af`. These are medians of five runs on one Linux guest with Python 3.12
and OR-Tools 9.15, using the default 20,000-branch budget.

| Workload | Before | Separate components |
| --- | ---: | ---: |
| 9 exchanges, last pair blocked | 35.2 ms, impossible | 0.70 ms, impossible |
| 15 exchanges, last pair blocked | 310 ms, budget exhausted | 1.00 ms, impossible |
| Same 15 exchanges, full search with `executable=True` | 318 ms, unknown | 5.07 ms, no direct order |
| 600 exchanges with room to move | 300 ms, 1,200 moves | 101 ms, 1,200 moves |

Here “impossible” concerns only a direct order for the specified assignment.
The solver's no-order response remains `infeasible_unverified`. A single
connected component can still take exponential time.

With a supplied plan, `--executable` requires explicit steps. The receipt's
`moves` and optional `cost` compare the starting and final hosts.
`sequence_moves` and `sequence_cost` count every relocation in the steps,
including detours and both legs of swaps. The first placement of a new VM is
free. A move limit applies to the entire sequence. Swaps assume the platform
can exchange the VMs atomically. Ordinary live migration may need extra space.

The checker does not cover live inventory changes, failure domains beyond the
specified rules, or the accuracy of demand estimates. Use for offline evaluation.
There are no cluster or network calls. OpenAI Codex wrote the initial prototype
and tests. Claude Code extended the model and solver in
[PR #3](https://github.com/scottleibrand/integer-search-compiler/pull/3).
OpenAI Codex reviewed the changes and added further checks.

### Temporary stops

Two VMs may each need the room that the other one takes. With `propose(..., extra_moves=2)`
(CLI `--executable --extra-moves 2`), a VM may stop at another host on the way if the layout has
no direct order. The stops may add up to that many moves. A stop on the way to another
host adds one. A VM that would otherwise stay adds two, as it leaves and comes back.

Every step still has to meet every limit, and a VM only stops where it is eligible. So it could
stay there if the plan ended early. `forbidden_assignments` covers the end of the
plan alone, and a stop can be on a host that it lists. Extra moves count toward `max_moves` and
`max_moves_by_service`. The planner uses a layout with stops only if it places more VMs or
costs less in total, extra moves included, than the best plan without. It adds to the result:

* `temporary`: each stop with its `vm` and `host`, and the numbers of the steps where it `arrives` and `leaves`
* `extra_moves`: how many moves the stops add
* `fewest_extra_moves`: whether the search ruled out fewer for this layout, with one stop per VM

`detour(snapshot, plan, extra, seconds)` in `isc_placement.detours` finds the steps for a layout of your
own. If the plan makes one extra move, `--lean` also proves that no order of single
moves carries out the same layout without one. The claim for more extra moves rests on the
search. [Tests](test_detours.py) compare it with every possible walk on small fleets.

### Loads that vary over time

A host's peak does not fall by a VM's own peak when that VM leaves, unless both come at
the same time. To plan with the real relief, give a series in place of one number:

```json
"hosts": {"h1": {"cpu": 81, "ram": 512}, "h2": {"cpu": 70, "ram": 512}},
"host_load": {"h1": {"cpu": [62, 80, 71]}},
"vms": {"scan": {"service": "scan", "current": "h1", "demand": {"cpu": [9, 1, 2], "ram": 16}}}
```

Entry *t* of every list is the same moment, and all lists have the same length. Every
limit then holds at every time step, after every move. The VM `scan` peaks at 9 but frees only 1
at the host's busiest time. Limits such as capacity and `end_limits` stay single numbers.

* A VM that has a host needs a series for each resource that has one. A new VM may
  have one number, which then counts at all times.
* `host_load` is optional. Load that the listed VMs do not explain stays on the host. If the VMs
  add up to more than the host's measured load, the sum of the VMs counts, and the result
  lists the largest gap under `overcounted`. `host_load` does not work with `retire`.
* A reading that is negative or not exact is refused, never changed. The message names the host or VM, the resource, the time step (from 0)
  and the value, for the first ten. Take the names out before you share it. A tiny negative one is likely noise that you can set to 0, but a gap is not a 0.
* Use the same clock and sampling interval for hosts and VMs. Peaks shorter than an interval do not show in averages.
  A series says what happened, so leave room for growth.

The CLI notices the lists by itself. In Python, use `propose_series`, `check_series` and `nightly_series` from
`isc_placement.series`. The search uses only the time steps that matter
(`time_steps_used`), then checks its plan at all of them. In the receipt, `peaks` replaces `loads`. For each changed
host it has the highest load at the `start`, `during` the moves and at the `end`, each with its time step, counted from 0.
The time limit covers the whole call, from reading the lists to the receipt. `seconds` gives the time of every stage:
`reading` the lists, `preparing` the model, `layouts`, `ordering`, `failures` (with `host_failure`), `checking` at every
time step, the `receipt` and the `total`. If time runs out you get the best plan that passed at every time step, or
"unknown" if none that changes anything did. `plans_checked` counts those that did.
On synthetic fleets with 1,441 time steps, any host allowed to fail and a limit of 60 seconds, calls took 59 seconds with
12 hosts and 150 VMs, and 52 with 40 hosts and 600 VMs. They placed 2 and 3 of 6 memory increases,
not proven to be the most. Checks of the whole history took under 2 seconds, and the receipt up to 6.
Expect to pass the limit by a second or so on a busy computer. CP-SAT itself sometimes ends late. Then
the call goes on without it, with the best layout that it had reported, and `solver_overruns` counts how often
that happened. Such a search ends in the background, so a script may take longer to exit than the call took. `soft_limits`, `hard_limits` and `pools` need
a slower check of every time step.

`--lean` writes one file per 24 time steps (`plan.lean`, `plan-2.lean` and so on), listed as `lean_files`. All of
them together cover the plan. How `host_load` turns into load that stays is computed by
Python and visible in the source. If no plan exists, one file for the steps used is enough. `--explain`,
`--optimal` and `--nights` with `--lean` do not support series yet.

### Does one more VM fit?

`--fit requests.json` takes VMs as `{"name": {"service": "db", "demand": {"cpu": 8, "ram": 64}}}` and judges each on its own
against the snapshot, in up to `--seconds` each. In Python it is `fit(snapshot, vm)` or `fit_many` in `isc_placement.fit`. The `verdict` is one of:

* `fits_now`: with the `hosts` that have room, best first. The plan uses the first. If the snapshot has a [balance](#evening-out-the-load), such as
  the guests to keep room for, the host with the best score comes first, and otherwise the one that leaves the lowest peak.
* `fits_after_moves`: with a plan in a working order. `lowest_cost` says whether no plan has a lower move cost, which is the number of moves
  unless VMs have a `move_cost`. If not, `cost_at_least` is a bound.
* `full`: no arrangement of the VMs has room for it. `reason` says what is short. `certified` means that this package checked it without
  the solver. Otherwise only the solver says so.
* `no_order`: an arrangement fits, but no order of direct moves leads to it. `--extra-moves` allows temporary stops.
* `undecided`: time ran out.
* `not_now`: no host has room as things stand, and `fit(..., direct=True)` asked for no more than that. It is quick, so it can replay a
  history of requests, to see which goal would have let most of each type in.

Every other VM needs a current host, and the current placement may not break a rule unless `existing_violations` is `no_worse`.
All limits count, with time series at every step. A `balance` does not affect which moves are made, and `retire` and `pools` are not supported.
With `--lean` each verdict gets Lean files where Lean can show it: always for a plan, and for the others if a short proof is found.

### How many fit, and how many new hosts?

Give a request of `--fit` a `count` to ask how many copies fit, in one run: `{"service": "k8s", "demand": {...}, "count": 5}`. In Python it is
`how_many(snapshot, vm, 5)` in `isc_placement.several`. `now` fit as things stand, and `rows` has the moves and a plan for each number above that, up to
`most`. No more than `at_most` can fit. If the two are equal then `proven` is true, and `reason` says what is short. The `verdict` can also be `some_fit`.

`--new-hosts FILE`, or `new_hosts(snapshot, requests, host)`, finds the fewest new hosts with which every request fits. The file is

```json
{"host": {"capacity": {"cpu": 128, "ram": 512}},
 "requests": {"k8s": {"service": "k8s", "demand": {"cpu": 16, "ram": 128}, "count": 8}}}
```

It returns the number of `hosts`, with a plan. No fewer than `at_least` can do. VMs that are there already may move, also to the new hosts, which can save a host. Set `max_moves`
to 0 in the snapshot to see the number without that. A VM with an `eligible` list does not use the new hosts, except a request that lists `"new"`.
If the snapshot has `end_limits`, `arrival_limits` or `domains`, `host` has to say what they are for a new host. An explicit `hosts` list in
`host_failure` gets the new ones too. The answer is only as good as the list of VMs to come.

Both ignore a `balance`, and neither supports `retire` or `pools`. With `--lean` the plan gets a proof, and so does the claim that one more VM, or one host less, is
impossible, if a short one is found.

### How many hosts can be switched off?

`--spare`, or `spare(snapshot)` in `isc_placement.spare`, looks for the most hosts that can be emptied. It returns how many (`hosts`), which (`retired`), and the
plan with the fewest moves it found, in a working order. No plan can empty more than `at_most`. If the two are equal then `proven` is true, and
`certified` means that this was checked without the solver. Hosts that are empty already count too. With `--lean` the plan gets a proof, and so does
the claim that one more is impossible, if a short one is found. It takes no `retire`, `pools` or guests.

### Why there is no plan

An infeasible result has a `reason`. If higher limits would help, `raise_limits` lists them by host and resource, with the time
step for [time series](#loads-that-vary-over-time). They come from the search behind `--explain`, in the time
that is left. The reason says so if there was none, and whether fewer limits might do.

If the current placement is over a limit already, `starts_over` lists the host, resource, load, limit and worst time step, and the reason names the first three. This leaves out limits
that `existing_violations` lets it exceed.

If a layout fits but no order was found for it, `fits_without_order` has the layout, the `steps` that can be carried out,
and then for each `blocked` move what is in its way (`why`) and how much of each resource its host lacks (`short`).
With a [balance](#evening-out-the-load) this can come next to a plan that has an order but scores worse. With time
series it is only known to fit at the `time_steps_used`.

### Evening out the load

By default the search makes the fewest moves, and looks at the peak only among plans that cost the same.
To move VMs for the sake of balance, say what to even out and how much one move has to gain:

```json
"objective": {
  "balance": {"cpu": {"target": "0.6"}, "ram": {"weight": "0.5"}},
  "min_gain": "0.01"
}
```

The score of a resource is the share of capacity used on the fullest host. With a `target` it also counts
how far each host is above that share, added up over all hosts. Without one, a host that cannot
get any cooler hides whatever happens on the others. The scores add up, each times its `weight` (default 1).

The search places as many optional VMs as it can, then minimizes the score plus `min_gain` times the
move cost, then the move cost. So a plan has to lower the score by at least 0.01 per move here, which is one percent of a host's
capacity, or nothing moves. That holds for the plan as a whole, not for each move. With 0, any gain is enough. `max_moves` also limits a plan. To see what
more moves would buy, run the search with a few values of either. All other rules apply as before, including limits
after every move, end limits and `host_failure`. A lower share on one host never excuses a broken limit on another.

* `balance` in the receipt has the score at the `start` and `end`, the `price` of the moves, and the `value`, which is
  `end` plus `price`. For each resource it has the peak and its host, and with a target the hosts that are above it and by how much in total.
  A new VM raises the score, so `start` and `end` compare best without any.
* A target is a goal, not a limit: the search returns the best plan it finds even if some hosts stay above it. To care
  more about the fullest hosts, give one resource several entries, such as `"cpu70": {"of": ["cpu"], "target": "0.7"}`
  next to `"cpu50": {"of": ["cpu"], "target": "0.5"}`. Then what is above 70% counts twice.
* `objectives` lists `balance` where it otherwise has `peak`. Its bound `at_least` says how much better any plan could be. If the search itself has no good bound, it comes from a
  relaxation in which VMs can be split. That gets looser with more moves, so a gap need not mean that a better plan exists. `--bound` gives that bound alone. Its `at_least` counts the `min_gain` of the moves, as `value` does,
  and `without_move_cost` does not, as the `score` in a `--curve`. With `--lean` it writes a file that proves it for the loads at the time steps it uses.
  Checking that took 20 to 60 s for 34 hosts with 476 VMs. `accept` is only asked about plans that hold at every time step.
* `many_hosts_jump` warns of stretches of time in which at least half of the hosts are far above their load at the 12 steps before and after. Something that runs everywhere at once looks like that, but so do missing samples: CPU as 1
  minus the idle rate gets too high without them. Such a step can decide the whole result, so check it. Each has its worst `time_step`, the `first` and `last` one that stand out, and on how many of the other `days` it was
  much the same at that time (`same_on`). Those on most days come last, as they are likely real. Then most hosts come first. It lists 10 at most, and can miss stretches of more than 12 steps. `--curve` and `--headroom` have it too.
  A search of a large fleet rarely proves its plan best.
* If time runs out before the search finds anything better than no moves, the status is `unknown`. "feasible"
  with no moves and `proven_optimal` means that no plan is worth its moves.
* With [time series](#loads-that-vary-over-time), the highest share of a host at any time step counts, also for the target.
  `"of": ["read", "write"]` does the same for several resources: the highest of them counts.
* The `peak` in a receipt still covers `peak_resources`. `balance` does not work with `pools` or `peak_over`.

On synthetic fleets with 1,441 time steps, a target of 0.5 and a limit of 60 seconds, the highest CPU share fell from 91% to
49% with 29 moves (11 hosts, 229 VMs), and from 91% to 51% with 61 moves (40 hosts, 600 VMs). The value of the first plan
was within 4% of the bound. The second had no bound.

To keep hosts usable for new VMs, describe a typical one:

```json
"balance": {"room": {"guest": {"cpu": 4, "ram": 16, "disk": 100}, "weight": "0.01"}}
```

A host that is full on memory has no room for it, however much CPU is free. The score is the number of whole guests that
the load of each host takes the place of, added up over all hosts. So with this weight a move that makes
room for one more guest is worth 0.01, as much as one percent of a host in the entries above, and can stand next to them.
The receipt has the `guests` that fit at the `start` and `end`, in total and `by_host`. It counts capacity and end limits, with
time series at the busiest step of each resource. It leaves out service caps, arrival limits and the room that a `host_failure` needs.
A guest does not work with `retire`. Several guests can have an entry each.

The last slots for a large VM can count for more than the others: `"keep": 1, "keep_weight": "0.5"` adds 0.5 to the score for each guest that fits
less than 1 on all hosts together. The receipt lists how many are `short`. This is a goal too, not a limit.

`--curve N`, or `propose_curve` in `isc_placement.curve`, shares the time over searches with a limit of 1, 2, ... N moves and
returns a row for each number of moves that buys something. If a host starts over a limit, so that few moves are not enough, it says in `reason` how many moves a plan takes, if it finds one. A row has its plan, the score, and the `gain` over the row before.
Up to a fifth of the time goes to `at_least`, the bound for each number of moves, before the searches start. If a row has none, or one far below the score, give it more time.
`min_gain` does not limit the rows. It only decides which number of moves is `best`.

A search with a balance starts from the best plan of a quick one: the best single move again and again, and then the same with many plans kept
side by side, at every time step. It also tries exchanges of two VMs, where the first arrives before the other leaves. Between the two, the end limit of that host does not count, but its
capacity and arrival limit do. So it does not end worse than that, by the score you set, if the quick search had time to finish. To compare with a method of your own, compare
`value` in the receipt, as a plan with a lower busiest host can have a worse score. For the busiest host and nothing else, name one resource without a `target`.

`--lean` proves the shares of every host before and after the plan, the scores, and that the plan pays for its moves
if it does. With time series each file has the shares at its own steps, and shows that they are at or below the
highest ones overall. `--optimal` cannot prove yet that no plan has a better balance.

### When nearly every host is full

`takers` in a result with a balance says how many `hosts`, of how many, can take any VM right now, and how many `vms` have such a host. End limits are left out, as they count only once the
plan is done. If no host can, no plan of single moves exists. A search for a plan in steps then stops at once and returns the placement as it is, `proven_optimal`, with that reason.
It spends at most 3 seconds more on a better layout that would need a swap in one step or more room on the way, and lists what blocks it under `fits_without_order`. `--curve` leaves that out.
This test is exact and looks at every time step, but Lean does not check it.

If there are few takers, room on the way decides. On made-up sites where every host was above its target, a capacity one point above the current peak, with an
end limit at that peak, was enough for exchanges. Without that point nothing could move.

How much has to go before every host is at or below a limit:

```sh
python -m isc_placement snapshot.json --headroom headroom.json --seconds 60
```

`headroom.json` is `{"limits": {"cpu": 70}, "host": {"capacity": {"cpu": 100, "ram": 512}, "limits": {"cpu": 70}}}`. Both parts are optional. An amount can also be `{host: amount}`.
Without `limits`, the targets of the balance count, as a share of the `capacity` in the snapshot. So if you lowered or raised a capacity to steer the search, give `limits`.

* `must_leave` is the load of all hosts together less all limits together, at the worst time step. No plan can do with less.
* `if_nothing_moves` adds up how far each host is over at its own worst step. If that much leaves the right hosts, none of the others has to move.
* With `host`, `new_hosts` is how many of those are enough, with the plan. `at_least` is a proven lower bound, and `proven` says whether the two are equal. The moves have to keep every limit on the way.
  VMs that may go to more than one host may use the new ones. If time runs out, `new_hosts` may be more than needed, and the answer is between the two.
* `cannot_reach` lists hosts where the VMs that may not leave (`eligible` names one host) are over the limit alone, and by how much. Such a host only has to get down to those VMs. All other numbers are for the rest,
  so the amount in `over` comes on top.

In Python it is `headroom(snapshot, limits, host)` in `isc_placement.several`.

### Exchanges that cool busy hosts

Moves between hosts are planned together, so exchanges among three or more hosts need no option.
Suppose a VM needs more memory on a busy host. Enter its new demand and list only its
current host as eligible. If hosts run above your usual CPU limit, `no_worse` lets nothing onto
them that uses CPU. To allow exchanges that leave a host no busier, keep the default
`"existing_violations": "forbid"` and set that host's CPU capacity to its present load, or
lower to require relief. Then a small VM can arrive once a larger one has left. If that
rules out every order, allow slightly more on the way with an [end limit](#end-limits). The other
hosts keep the usual limit. With `"objective": {"peak_resources": ["cpu"], "peak_over":
"changed_hosts"}`, ties in move cost go to the plan with the lowest load over capacity among the
hosts it touches. Give every VM `"move_cost": 0` and set `max_moves` to put that first.
Without [series](#loads-that-vary-over-time), loads add up as if all peaks came at once. That can overstate how much a departure frees.

## Nightly batches

`nightly(snapshot, plan, spec)` in `isc_placement.nights` splits a plan into nights that
run one move at a time. The spec says how long moves take and how long each night is:

```json
{"minutes": 16, "minutes_by_vm": {"db1": 83}, "window": 480, "arrivals_per_host": 1}
```

* `minutes` applies to every move of an existing VM. `minutes_by_vm` overrides it. Placing
  a new VM takes no time unless listed there. A swap takes the time of both VMs.
* `window` is the minutes per night, or a list with one entry per night. Use a list
  if weekends are longer, or to skip a night with 0. The plan has to finish within the list.
* `arrivals_per_host` (optional) limits how many VMs a host may receive in one night.
  `{"h7": 1}` limits only that host.

Each night in the result has its `steps`, `minutes`, the `state` it ends in, and `stop`. If
`stop` is true, you can end the plan there. No rule is broken further than at the start,
and the state beats the previous stop on the first of these that differs:

1. `must_leave`: VMs on hosts that are offline or that they may not use
2. `hosts_to_empty`: hosts being retired that still hold VMs
3. `violations`: exceeded limits, broken separations and forbidden combinations
4. `unplaced`: new VMs without a host, required ones first and then by priority
5. `balance`: load over capacity of every host and resource, highest first

`improves` names the one that decided. The last night always ends the plan. If its
`improves` is null, the plan was already as good or better at the previous stop. Nights that
have to go together, because stopping between them would leave you no better off, are
listed in `together`, as in `[[2, 3]]`.

The search tries every order of the steps that keeps each VM's own steps in order. It wants as few nights as possible
that need another one after them, and then as few nights as possible. `fewest` says
whether it finished. If not, you get the best split found in `seconds` (default 10). A plan
with swaps keeps the order of its `steps`. A night can end with a VM at a [temporary stop](#temporary-stops). A sudden loss
of capacity between nights is not foreseen, so take a new snapshot and plan again before
each night. Moves run one at a time, so two VMs of a redundant pair never move together,
except in a swap. Plan each site on its own if sites run in parallel. Bandwidth is not modeled.

```sh
isc-placement snapshot.json plan.json --nights nights.json --lean nights.lean
```

Leave out the plan to search for one first. The `nights` key of the output holds the result.
`check_nights(snapshot, plan, spec, nights)` checks a split of your own. With `--lean`,
Lean replays the plan and proves `Scheduled`: each night fits its window and its arrivals, and
every stop is as good as described above. If no nights have to go together and the moves
cannot fit into fewer nights by time alone, it also proves `fewest` for every possible
order, and `proved_fewest` says so. Otherwise `fewest` is the search's own claim. [Tests](test_nights.py)
compare it with every order and every split of small plans.

In synthetic tests with 160 VMs on 20 hosts, plans of 16 to 24 moves that drained or
retired hosts or made room for new VMs took 1 to 4 seconds to split. One case
stopped at its limit of 20 seconds without proof that its two nights were the fewest. Lean took
3 minutes for 30 moves among 600 VMs, about half of it for the plan itself.

## Search and private replay

Use a virtual environment. The optional solver was tested with OR-Tools
9.15.6755. No PyPI release is required. Omit the plan argument to search.

```sh
python -m pip install '.[solve]'
isc-placement examples/snapshot.json --seconds 5
isc-placement examples/shortage.json
python -m unittest -v
```

For private historical cases, convert the **same** pre-decision inventory
and policy into one snapshot. Check the original plan if present, then call
`from isc_placement.solve import propose` and `propose(snapshot, seconds=5)`.
Save the returned JSON locally. The nested `plan` alone can be passed to
`check`. For a new outage add the host to offline, adjust retire if needed,
and solve again from scratch. No production data should be committed here.
Report aggregate counts of previously missed feasible plans, invalid proposals,
unknowns, wall time, moves and peak changes. Confirm operational constraints
with the planner owner before drawing conclusions from a replay.

| Option of `propose` (CLI) | Effect |
| --- | --- |
| `workers=N` (`--workers`) | CP-SAT threads, default 1 |
| `peak_scale=N` (`--peak-scale`) | compare utilization in steps of 1/N, rounded up per VM |
| `executable=True` (`--executable`) | return `plan["steps"]`, and skip plans without a direct order |
| `start=[plan, ...]` | with `targets` and a time series: go on from plans you have, such as one for each target. Each needs its `steps`. The result says in `start` which targets each meets, or why it cannot be used. Combining them is up to the search, so a plan for one target can be of use for others |
| `accept=f` | call `f(plan, receipt)` on each finished plan, and go on searching if it returns False |

With `accept=f`, the callback gets a copy of the checked plan, including
`steps` automatically except for final-only pool plans. With time series it sees one resource for each time step that the search uses, and with
`propose_curve` it judges every plan but the one that changes nothing. Return `True` to accept.
On `False` the solver tries other direct orders within a budget, then considers
other assignments and retirement choices. If that order search runs out of
time or work, the result loses any optimality or impossibility claim.
`rejected_by_accept` counts rejected plans after order retries.

For an order-independent conflict, return a nonempty part of the assignment
such as `{"x": "a", "y": "a"}`. This rules out every plan containing it,
regardless of steps and retirements. Use this only for a rule that holds across
the entire search. Callbacks should be deterministic, fast and free of side
effects. A callback may run multiple times and its runtime cannot be interrupted.

`proven_optimal` is true only if the solver finished and nothing was rounded.
`objectives` lists `unplaced` (if any VM is optional), `cost` and `peak` in order (or [`balance`](#evening-out-the-load) and `cost`), each
with the plan's `value`, a bound `at_least` that no plan can beat, and `proven`
when they are equal. `unplaced` is a score weighted by priority, which equals the number left
out when priorities are equal. An `at_least` of null means unknown. It is null after
an unproven objective, because later bounds assume the earlier ones are met.
These are solver claims. Use [`--optimal`](#when-a-plan-is-the-best-one) for a Lean proof.

If every addition is optional and there are no pool removals or retirements,
a positive time budget can yield a checked, unchanged plan even if model
construction times out. This fallback must pass the same exclusions and
callback as any other plan. The time budget covers search. Checking inputs
and the final witness can add wall time.

`propose_many(snapshot, limit=20)` yields distinct assignments. `seconds`
applies to each one. They are in objective order when each search reaches
`OPTIMAL`. A time-limited search can miss a better plan.

`explain(snapshot)` (CLI `--explain`) tries to raise as few capacities, service caps
and move limits as possible to place the required VMs. It never relaxes eligibility,
apart pairs, domain caps, retirement or forbidden assignments. A limit that `no_worse` protects
can be raised too, but the raise must then cover the load the host starts with.
Optional VMs may be omitted even when they fit. The receipt checks the plan against
the revised snapshot and lists any unplaced VMs. A service cap is one limit shared
across hosts. The `fewest` flag is a solver claim. With `--lean`,
`proved_fewest` says whether [Lean confirms it](#when-explain-names-the-fewest-limits). If `fewest` is false, the result is
the best found and `fewest_at_least` is a lower bound. Before building a solver
model, the search tries each eligible destination for a required addition with
residents fixed. It takes the cheapest option for each addition in turn. This
greedy pass skips pools, retirements and forced moves. The solver then looks for
a plan that raises nothing, and only then tries to improve the repair, including by
moving existing VMs. `raise_needed` is "no" if nothing has to be raised, "yes" if
something does and "unknown" if time ran out before either was shown. Do not add
capacity on "unknown" alone. If you have a plan for the same snapshot, pass it as
`explain(snapshot, plan=plan)` (CLI: plan argument) to skip the search.

The choice of limits ignores soft limits and the order of moves. `order` then says whether the
plan has a direct order under the raised limits: "found" (its `steps` are in the
plan), "none" or "unknown". It is absent with pools. "feasible" with "none" means that this plan fits but
cannot be reached by direct moves.

Among minimum-count repairs the solver tries to minimize the sum of relative
increases. A zero limit uses one integer model unit as the denominator. The
`relative_mode` field reports `exact` when the common scale fits, `millionths`
when each ratio is rounded up to one part per million, or `skipped` when the
tie break cannot run. `relative_optimal` applies only to that mode. An increase
with no finite decimal expansion rounds up to nine decimal places. For replay,
add the reported increment exactly to the original limit. The receipt uses
decimal strings for the revised capacities and hashes that revised snapshot.

The backend jointly chooses removals and destinations. It places the most optional VMs,
then minimizes total move cost (the number of moves by default), then the peak,
in separate passes.

Limits are always exact. Utilization uses an exact common denominator if one fits
CP-SAT, else steps of 1/1,000,000, or coarser if the weights of a balance need it. `peak_exact` says which. With rounding,
each VM contributes less than one extra step per resource plus at most
one more for a retained share. The peak lower bound subtracts this possible
rounding error even after the solver reaches `OPTIMAL`. The receipt's peak
is exact either way.
`solver_bounds` can include a weighted unplaced score, a cost bound and a
peak bound in solver units, each conditional on preceding goals.
`order_timeouts` counts inconclusive order searches
among the assignments skipped in `rejected_without_order`. In that case
the result cannot claim optimality and omits any bounds from later searches.
The previous top-level `score`, `scale` and `solver_lower_bound` fields are
replaced by `solver_bounds`, `peak_scale` and `peak_exact`.

Search first keeps every VM that can stay, so only new and displaced VMs are
variables. If that fails it frees the VMs on hosts over a limit and on
the emptiest hosts, then all VMs. An answer from the first step already has the
least move cost. Later answers may be reported as FEASIBLE when time runs out.

Setup consumes budget but is not interruptible. The remaining time goes to CP-SAT.
Import, checking and proof generation are outside the search limit. Use an
external process deadline for hard limits.

Seconds with one worker and a 5-second limit on a Linux cloud guest, synthetic
hosts with two resources and 40 capped services:

| Case | 600 VMs, 60 hosts | 1,200 VMs, 60 hosts |
| --- | --- | --- |
| One new VM, nothing needs to move | 0.5, optimal | 0.6, optimal |
| Some hosts start over a service cap | 5, least moves proved | 5, least moves proved |
| New VM fits only after a move | 5, least moves proved | 5, least moves proved |
| Retire 2 hosts | 5, least moves proved | 5, least moves proved |

| Status | Meaning |
| --- | --- |
| feasible | A witness passed the independent Python check. Solver status and bounds are advisory. OPTIMAL covers every goal, up to rounding if `peak_exact` is false. |
| infeasible | No plan exists, shown without trusting CP-SAT. `shortage` names a pool of VMs that even the largest possible capacities or service slots cannot hold. Otherwise `certificate` holds a [case split](#when-no-plan-exists), [independent evidence](#independent-bounds-and-certificates), a [weighted host count](#weighted-host-count-certificates) or, with `executable`, `no_direct_order`: plans exist, but none has a direct order. |
| infeasible_unverified | CP-SAT proved that no plan exists, but none of the independent checks could confirm it. `reason` is "no executable order" if plans exist and the solver found no direct order for any. |
| unknown | Time ran out before an answer, as `reason` says. Try longer. If optional VMs are left out and the search found nothing better than changing nothing, that is not reported as a plan. It is in `unchanged` instead, with its receipt. With a balance and a place for every VM, it is a plan with no moves, with status `feasible` and `proven_optimal` false. `objectives` then has the best score that is not ruled out as `at_least`. |

The shortage scan checks the full online pool and each distinct eligibility
list. It misses some combinations and does not claim a smallest relaxation.
The [shortage example](examples/shortage.json) needs two API slots with only
one available. Relaxing that cap alone may still leave resource shortages.

## Independent bounds and certificates

Run the [checker](isc_placement/certify.py) without installing a solver.
Keep the snapshot, plan and unsigned JSON certificate together privately.

```sh
python -m isc_placement.certify examples/snapshot.json examples/plan.json --lean Bounds.lean > evidence.json
python -m isc_placement.certify examples/snapshot.json examples/plan.json --verify evidence.json
lean Bounds.lean
python -m isc_placement.certify examples/shortage.json
```

Pass any solver's plan to `certify(snapshot, plan)` in `isc_placement.certify`.
The sample needs one move from an offline host, so its cost is minimal.
Its peak of 15/16 exceeds the proven floor of 25/32, leaving peak optimality
open. A false `minimum_cost`, `minimum_moves` or `optimal` means inconclusive.
`optimal` requires all optional jobs placed and both cost and exact peak
matching unconditional lower bounds. These apply to the final assignment.
With no plan, expect a concrete contradiction or `unknown`. `propose` runs
the same check when its search finds no plan or runs out of time, which can
add a few seconds beyond its limit on thousands of VMs. Verification recomputes the evidence.

Four passes eliminate destinations that cannot fit even with only already
forced residents. Each singleton fixes a destination and prevents its host
from retiring. Jobs that could be omitted or removed are ignored for these
bounds. Count each unavoidable migration once, then charge the cheapest
remaining hosts that must retire. For threshold t and k retirements, the
retirement cost is at least k × t minus the sum of positive shortfalls
below t across eligible hosts. Choosing the kth smallest weight attains the
sum of the k smallest weights. A separate calculation uses unit move costs.
The peak floor uses forced loads and aggregate capacity across the largest
remaining hosts. Changed-host-only objectives conservatively use zero.

[Bounds.lean](isc_placement/Bounds.lean) proves the retirement inequality.
`--lean` replays the numeric lower bounds when available. Python supplies
the forced sets and weights and checks the other inequalities, including
destination elimination. An early contradiction can precede the retirement
calculation, in which case omit `--lean`.

On 1,500 synthetic snapshots, 684 already had shortage witnesses. This
checker explained 164 of 198 further solver-only failures. The [case split
below](#when-no-plan-exists) proves all 198.
Of 618 feasible plans it established minimum cost for 570 and the full
objective for 131. Reproduce with OR-Tools 9.15 and assertions enabled.
The test enumerates every feasible final assignment and checks all bounds.

```sh
python -c 'from test_options import run, Random; print(run(Random(20261228), 1500))'
```

### Replaying the operational policy checks

Run these in the `placement` directory with assertions enabled. All inputs
are synthetic. The first command compares small instances against exhaustive
enumeration. The second checks every combination of removals from two
pools, one requiring proportional shares and one requiring both splits.

```sh
python -c 'from test_options import Random, run; print(run(Random(29012), 2000, new=True))'
python -c 'from test_options import Random, mixed_pools; print(mixed_pools(Random(20516), 320))'
python bench_repair.py
```

On Linux with Python 3.12 and OR-Tools 9.12, all 2,000 general cases agreed.
The mixed-pool sweep matched the independent calculations for all 220 feasible
and 100 infeasible cases, including the feasible plans' minimum cost and peak.

The last command tests whether an explanation survives a short search budget.
It adds 24 requests to 600 residents on 60 hosts. To compare with the earlier
solver, copy `bench_repair.py` into the `placement` directory of revision
`5bc7616` and run it there. With a 0.2-second budget, three runs there gave
`unknown`. Three runs at `f800531` produced rechecked zero-move repairs in
0.251–0.260 seconds wall time. Each raised three limits and left the minimum
unproved. The deadline covers search, with validation adding time. Results
depend on machine load. With a 0.12-second budget two of five additional runs
still returned `unknown`.

## Optional Lean replay

Replay of a plan covers every rule in this file. The kernel recomputes partial
departure credit, `max_moves_by_service`, soft and hard limits on each step,
and the shares of a shrinking pool. With `["equal", "proportional"]` each split
gets its own case and theorem, and its peak appears in `peak_by_split`. Supply
steps whenever soft limits are set.

Each file starts with `fleet`, your snapshot with names replaced by numbers in
sorted order and amounts as fractions. Every theorem is about `fleet`. Lean
itself converts amounts to whole units and works out credit, service counts, soft limits
and pool shares ([Snapshot.lean](isc_placement/Snapshot.lean)), and rejects
a file in which Python did that differently.

A proof about all plans leaves out soft limits, because they judge single
moves. The file says so. For proportional pools the search first counts each
survivor at its own load, which its share never falls below. If that is not
enough, it writes one proof for each choice of removed VMs, with exact shares, up to
256 choices. [Cover.lean](isc_placement/Cover.lean) proves that such cases cover
every plan. With `["equal", "proportional"]` it tries each way alone, then one
case holding both, which finds conflicts that need the two ways at once. With
`peak_over: "changed_hosts"`, a pool member that declares no demand can still
leave the best peak unproved.

Tested with Lean 4.35.0 and 4.38.0-rc2. Use fresh output paths. Generation and verification
are separate. Only run Lean on locally generated, trusted source files.

```sh
isc-placement examples/snapshot.json examples/plan.json --lean Plan.lean
lean Plan.lean
isc-placement examples/shortage.json --lean Shortage.lean
lean Shortage.lean
```

The [Lean checker](isc_placement/Placement.lean) proves the Boolean decision
agrees with eligibility, retirement, separation and limit predicates, and
checks the exact move count and peak via cross multiplication and a tight
witness. It also proves the integer priority identity, the move-cost complement,
and exactness when each utilization fits the scale. For rounded peaks it proves
the error bound above, conditional on the rounded ordering of the plans.

Plan replay includes every VM. Zero as a destination marks an omitted optional
VM or a removed pool member. Lean checks those permissions, removal counts,
equal shares, changed hosts, original violations, forbidden combinations,
move limits and weighted costs. With explicit steps it replays the arrivals,
including atomic swaps, retained loads and detour costs, and checks the final
assignment. Without steps it checks only the final placement. It verifies the
selected peak, not the additional `overall_peak` diagnostic. See
[altered-plan tests](test_replay.py) for examples rejected by the kernel.

### When a plan is the best one

Add `--optimal` to prove more than validity. The `proved_best` field lists
the objectives proved in order: `unplaced`, `cost`, `peak`. All three give the
theorem `optimal`, and the first two give `leastCost`. Each says that no
choice of destinations, removals and retired hosts scores better under the
same `Fits` and `Score` rules as plan replay. A plan with detours or swaps
is compared by its final assignment. A shorter list means that the search
found no proof, not that a better plan exists.

If the best placement has no order of moves, a costlier plan may still be the best
you can carry out. When the plan has steps that move each VM once, the search
then tries to prove it best among plans with such an order. The output says so in
`proved_best_among`. Plans that need a swap or a stop on a third host are not
compared in that case.

```sh
isc-placement examples/snapshot.json examples/plan.json --lean Plan.lean --optimal
```

[Optimal.lean](isc_placement/Optimal.lean) assumes a better plan and refutes
it with the same case splits as below, plus one stronger rule. It puts a
nonnegative price on each limit, the move cost and the retired hosts, adds
up the cheapest option for every VM, and finds that the total exceeds what
the limits allow. OR-Tools suggests prices if installed. Lean recomputes the
whole sum in integers. [Tests](test_optimal.py) compare every claim with
exhaustive enumeration. Lean checking times on one four-core
Linux guest, with several running at once, for synthetic fleets of 600 VMs on 60 hosts:

| Proof | Seconds |
| --- | --- |
| Replay of a plan with soft limits and half departure credit | 59 |
| A plan is best on all three objectives | 101 |
| The same with half departure credit | 145 |
| `explain` names the fewest limits, half departure credit | 151 |

### When no plan exists

Without a plan, `--lean` proves `NoPlan` for the entire snapshot. For every
choice of destinations, omitted VMs, removed pool members and retired hosts,
the same `Fits` rules used for plan replay fail. [Refute.lean](isc_placement/Refute.lean)
checks a script of case splits. Each branch ends in one conflict: a host
limit, an apart pair, a domain cap, a forbidden combination, a pool size, too few hosts,
too many retained loads, the move limit, or total demand for a set of hosts.
The [search](isc_placement/refute.py) that writes the script is untrusted and
drops VMs that play no part in the conflict. [Tests](test_refute.py) require
Lean to reject each script after a limit is relaxed or a step is removed.

With `--executable`, plans may exist while none has a direct order. `--lean`
then writes `NoOrder`: no plan can be reached by moving each VM once, in any
order. Swaps and stops on a third host are not ruled out. The conflict is a set of
VMs of which none can move first, or a chain of such dead ends.

If the search runs out of steps, replay falls back to a
narrower statement about one pool. A shortage replay proves that the supplied
total cannot fit the supplied vector of upper bounds, and a weighted replay
proves a host count for the relaxed problem. The theorem name shows which
you have: `impossible`, `impossibleDistribution` or `hostBound`.

### When explain names the fewest limits

`--explain --lean` replays the plan under the raised limits. If the search
succeeds, it also proves `Fewest`: raising fewer limits, however far, never
allows a plan. [Fewest.lean](isc_placement/Fewest.lean) starts from a proof that
no plan exists, notes the limits that it uses, and repeats the proof with each of
them lifted. The tie break by relative increase stays a solver claim, and soft
limits and the order of moves are ignored as they are in `explain`.
[Tests](test_rules.py) compare these claims and those about order with enumeration.

Python is trusted to write `fleet`: parsing the JSON, numbering the names, filling in
defaults, turning priorities into weights, and the hashes. For `explain` it is
also trusted to write the snapshot with raised limits as a second `fleet`.
Lean does not verify CP-SAT, or that the input captures the operator's intended
constraints. On one four-core Linux guest with Lean 4.35.0, synthetic refutations of
600 and 1,200 VMs took 20 to 70 seconds to check. About 10 of those go to
the library that each file includes.
Large replays may hit kernel resource limits. Treat a failed replay as
unverified. Generated Lean files contain private numeric inventory data.

The test suite compares solver results with exhaustive assignment and
retirement enumeration using the Python checker on 60 seeded small cases.
[test_options.py](test_options.py) does the same for every option above, with a
separate statement of the rules and every order of the moves.
It also exercises a synthetic 40-host, five-removal case with one VM on
each host, timeout handling, conflicting policies and falsified proof input.
Run with both extras (OR-Tools and Lean on PATH) to avoid skipped tests.

For a longer randomized comparison from the same directory, run
`python -c 'from test_options import run, Random; print(run(Random(20261228), 13887))'`.
The final-state oracle restates the constraints independently. The move-order
comparison enumerates permutations and calls the same step checker as the
SDK. Use Python with assertions enabled.

## Weighted host-count certificates

Three VMs needing 2.6 units each have total demand 7.8. Two hosts of
capacity 5 have room in aggregate, but no pair fits together.

```python
from isc_placement.packing import weighted, verify, replay

snapshot = dict(hosts={h: {"ram": 5} for h in "abc"}, retire=1,
                vms={v: dict(service="demo", demand={"ram": "2.6"}) for v in "xyz"})
evidence = weighted(snapshot, {"x": 1, "y": 1, "z": 1})
assert evidence["status"] == "infeasible"
assert evidence["minimum_hosts_lower"] == 3
verify(snapshot, evidence)
source = replay(snapshot, evidence)  # standalone Lean file
```

Any nonnegative integer prices work. With the solve extra installed, try
`packing.suggest(snapshot, ids=...)` on a small mandatory subset to get LP
prices. The LP time limit covers solving only. The checker recomputes the
maximum price of any single-host subset in integer arithmetic. A zero maximum
with positive demand means no number of these hosts suffices. Otherwise the
total price divided by that maximum, rounded up, bounds hosts required.

Positive-price VMs must be mandatory and outside shrinking pools. The checker
uses their union of eligible hosts and the largest effective limit for each
resource in that union. It ignores other VMs and policies. These relaxations
can weaken a bound. An `unknown` result gives no assurance of feasibility.
The count allows for retirements outside the pool first. Exact decimal
demands are scaled independently per resource.

Enumeration can be exponential. The default budgets are 100,000 attempted
extensions for proposals and 2,000,000 for checking. Exhaustion raises
`TimeoutError`. Select a smaller subset or explicitly increase `budget`.
The Lean replay proves the host lower bound for the normalized relaxation.
Python supplies the mapping from the snapshot and the comparison with the
available slots. Lean has separate resource limits.

For a one-host gap, `packing.paired(snapshot, first, second)` checks two
integer price maps with the same keys. At the first bound of k hosts, total
unused first price is fixed. No host may leave more than this total unused.
Recompute the second-price maximum over just those single-host patterns.
If their combined second-price capacity falls short, k is impossible.
`packing.paired_replay(snapshot, evidence)` emits a kernel proof for a strict
improvement. Both price maps can come from untrusted searches.

To search for both maps automatically, use
`isc_placement.packing.suggest_pair(snapshot, ids=None, max_pairs=100, seconds=10)`
with the solve extra. It tries pairs of VMs in sorted order. One LP prices
patterns that separate the pair. A second LP gives a bonus to patterns
containing both. The checker discards the pair assumption and rechecks
the returned prices against all single-host subsets. The function returns
a checked improving infeasibility certificate or `None`. LP discovery has
a soft time budget after enumeration. As with `suggest`, start with a small
restricted pool. For a proposal set that permits only pairs AB, BC, AC and
DE, EF, DF plus singletons, ordinary fractional packing needs three hosts.
The paired checker detects that each triangle needs two whole hosts.
