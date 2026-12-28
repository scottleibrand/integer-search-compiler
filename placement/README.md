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

The backend jointly chooses removals and destinations. It minimizes moves
first, then the maximum utilization over **all** modeled resources. For a
CPU-only objective with other hard limits the model will need an extension.
Resource ratios use a common exact denominator D. The score is
moves × (D + 1) + D × peak. Excessive denominators or invalid CP-SAT
models raise an error instead of silently rounding. The solver is single
worker. Setup consumes budget but is not interruptible. The remaining
time goes to CP-SAT. Import, checking and proof generation are outside
the search limit. Use an external process deadline for hard limits.

| Status | Meaning |
| --- | --- |
| feasible | A witness passed the independent Python check. Compare score to the solver's floating-point lower bound when present. Solver status and bound are advisory. |
| infeasible | A direct shortage was found. For VMs restricted to a pool, even keeping the largest possible capacities or maximum service slots is insufficient. |
| unknown | No checked answer. This includes solver-only INFEASIBLE without a supported shortage explanation. |

The shortage scan checks the full online pool and each distinct eligibility
list. It misses some combinations and does not claim a smallest relaxation.
The [shortage example](examples/shortage.json) needs two API slots with only
one available. Relaxing that cap alone may still leave resource shortages.

## Optional Lean replay

Use Lean 4.38.0-rc2. Use fresh output paths. Generation and verification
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
witness. It also proves the integer objective respects lexicographic order.
Plan replay uses kernel reduction over numeric data and one destination per
VM. Shortage replay proves that the supplied total cannot fit the supplied
vector of upper bounds. Python is trusted to extract the pool, translate
resource units, construct complete rows and service dimensions, assign IDs
and attach hashes. Lean does not verify JSON parsing, CP-SAT, global
optimality, or that the input captures the operator's intended constraints.
Large replays may hit kernel resource limits. Treat a failed replay as
unverified. Generated Lean files contain private numeric inventory data.

The test suite compares solver results with exhaustive assignment and
retirement enumeration using the Python checker on 60 seeded small cases.
It also exercises a synthetic 40-host, five-removal case with one VM on
each host, timeout handling, conflicting policies and falsified proof input.
Run with both extras (OR-Tools and Lean on PATH) to avoid skipped tests.
