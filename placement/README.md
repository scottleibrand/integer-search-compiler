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
* `"existing_violations": "no_worse"` (default `"forbid"`) tolerates hosts that
  start over a capacity or service cap. Such a host may keep or lose what it has,
  but receives nothing that uses that resource or service, even if departures
  bring it back under. An apart pair that already shares a host may stay there.
  The receipt lists each starting violation and its final value.
* `"forbidden_assignments": [{"p":"b","q":"a"}]` rejects plans where every listed
  VM is on its listed host. Each row is one forbidden combination.
* `"move_cost"` on a VM is a nonnegative integer, default 1. `"max_moves"` on the
  snapshot limits the number of moved VMs. Placing a new VM is not a move.
* `"departure_credit": {"cpu": 0}` keeps a departing VM's load of that resource on
  the host it leaves, and counts arrivals in full. The default is 1. Limits, peak
  and reported loads all use this figure. Retiring a host clears it. In a sequence, a VM that
  leaves and returns counts twice. It cannot be combined with `pools`.
* `"objective": {"peak_resources": ["cpu"], "peak_over": "changed_hosts"}` limits
  which utilizations the peak covers. The default is every resource on
  `"all_hosts"`. A changed host gains or loses a VM, or holds a pool member whose
  demand changes. The receipt then adds `overall_peak`.
* A new VM may be `"optional": true` with an integer `"priority"` (default 0).
  Placing one VM beats placing any number with lower priority, and placing VMs
  comes before saving moves. Set `max_moves` to 0 to leave existing VMs alone.
  The receipt lists `unplaced`. `propose` adds `blocked`, the reason per host.
* `"pools": {"web": {"remove": 2, "redistribute": "equal"}}` removes that many placed
  VMs of service `web`. The pool's total demand, new members included, is split equally among
  the members that stay. The plan lists `removed`. Removal is not a move.
  Other splits are not supported, nor are `steps` with pools.
* The receipt contains exact rational strings and SHA-256 identifiers for sorted
  compact Python JSON. Recompute it for comparison. It is unsigned. Keep inputs
  and outputs private, including host IDs in errors and receipts.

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

The checker does not cover live inventory changes, failure domains beyond the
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

| Option of `propose` (CLI) | Effect |
| --- | --- |
| `workers=N` (`--workers`) | CP-SAT threads, default 1 |
| `peak_scale=N` (`--peak-scale`) | compare utilization in steps of 1/N, rounded up per VM |
| `executable=True` (`--executable`) | return `plan["steps"]`, and skip plans without a direct order |

`propose_many(snapshot, limit=20)` yields plans best first, each with a different
assignment. `seconds` applies to each one.

`explain(snapshot)` (CLI `--explain`) finds the fewest capacities, service caps and
move limits to raise so that a plan exists, then the least total relative increase.
Its plan is checked against the raised limits. That no fewer would do is the solver's
claim, marked by `fewest`. It never relaxes eligibility, apart pairs, retirement,
forbidden assignments or a host already excused by `no_worse`.

The backend jointly chooses removals and destinations. It places the most optional VMs,
then minimizes total move cost (the number of moves by default), then the peak,
in separate passes.

Limits are always exact. Utilization uses an exact common denominator if one fits
CP-SAT, else steps of 1/1,000,000. `peak_exact` says which. When it is false,
the chosen peak can exceed the best one by up to (number of VMs)/`peak_scale`.
The receipt's peak is exact either way. `solver_bounds` gives lower bounds
on the cost and on the peak in the solver's rounded units.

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
| New VM fits only after a move | 5, not proved | 5, not proved |
| Retire 2 hosts | 5, not proved | 5, not proved |

| Status | Meaning |
| --- | --- |
| feasible | A witness passed the independent Python check. Solver status and bounds are advisory. OPTIMAL covers every goal, up to rounding if `peak_exact` is false. |
| infeasible | A direct shortage was found. For VMs restricted to a pool, even keeping the largest possible capacities or maximum service slots is insufficient. |
| infeasible_unverified | CP-SAT proved that no plan exists, but no direct shortage explains it and nothing independent checked the claim. `reason` is "no executable order" if plans exist and none has a direct order. |
| unknown | Time ran out before an answer. Try longer. |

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
It covers the VMs that end up placed, with Python trusted to share out pool demand and
select the measured hosts. It does not check `max_moves`, `move_cost`,
`forbidden_assignments`, `steps`, or which VMs were left out, and
replay refuses a plan that keeps an existing violation.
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
[test_options.py](test_options.py) does the same for every option above, with a
separate statement of the rules and every order of the moves.
It also exercises a synthetic 40-host, five-removal case with one VM on
each host, timeout handling, conflicting policies and falsified proof input.
Run with both extras (OR-Tools and Lean on PATH) to avoid skipped tests.
