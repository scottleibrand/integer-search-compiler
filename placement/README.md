# Offline placement replay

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
  pair forbids colocation. Offline hosts cannot receive VMs. The plan names
  exactly retire additional distinct online hosts to remove (default zero).
* Assign every VM exactly once. Peak is the maximum load/capacity over all
  resource-host pairs. Zero capacity permits zero usage only, contributing zero.
* The receipt contains exact rational strings and SHA-256 identifiers for sorted
  compact Python JSON. Recompute it for comparison. It is unsigned. Keep inputs
  and outputs private, including host IDs in errors and receipts.

This Python checker evaluates the final state only. It does not check migration
order, transient headroom, live inventory changes, failure domains beyond the
specified rules, or the accuracy of demand estimates. Use for offline evaluation.
There are no cluster or network calls. OpenAI Codex wrote this prototype and tests.
