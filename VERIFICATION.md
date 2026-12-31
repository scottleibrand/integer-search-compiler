# What the Lean checker certifies

The core compiler can emit Lean source alongside a plan. The checker verifies mathematical rules and checks concrete choices made by the planner against those rules. The input to this process is the extracted problem, such as a list of local factors, a scan specification or an interval trace. Core compiler plans can run without Lean.

For example, a [batch](finite/BATCH.md) can turn 78 separate optimization problems into one pass over 864,000 assignments. The checker can validate the rearrangement by examining the local tables and small lists of adjustments. It does not have to enumerate 864,000 assignments or trust a performance heuristic.

See [the ecosystem review and two-solver replay](VERIFIED-OPTIMIZATION.md) for how a caller can reuse a proof across independently written implementations.

## Python through VeriPy

The [standalone VeriPy example](examples/veripy/README.md) checks a
guarded shortcut and a sorting algorithm against the same generated
Python loop model. It includes a changed comparison that invalidates the
proof and a repair. The translator remains trusted. A separate proposed
CLI patch checks whether a named function still has a specification.

## Emitted Python

[Emit.lean](isc/Emit.lean) models the loops accepted by `isc emit` and proves
the crossing, series and pair-count identities. For each function the
[emitter](isc/emit.py) generates a theorem equating the loop with the
expression it prints, for all integers. [Tests](emit_test.py) require Lean to
reject damaged rewrites. The Python reader, type checks, miss value, `sorted`
and `bisect` remain trusted. [Usage](SDK.md#emit-plain-python).

## Exact two-sample rank queries

[RankExact](isc/RankExact.lean) exposes the executable Lean functions and
proofs. The [periodic kernel](examples/shift/Blue.lean) proves interpolation
on residue classes, finite-support corrections and exact crossing recovery
for any proposed rank. The [interval model](examples/shift/Interval.lean)
connects the returned indices to the sorted pairwise differences. See the
[trial and replay commands](examples/shift/README.md) for the separate
two-tail bound and assumptions. These proofs apply to the assembled Lean
implementation. The existing Python and native count backends have their
own verification boundaries.

## Runtime discovery

[Runtime.lean](isc/Runtime.lean) proves that choosing among guarded sound
backends preserves the reference through fallback, that sufficient cache
keys permit reuse, and that the modeled selector minimizes measured cost.
The last claim is about a supplied list of costs. Timing accuracy and future
performance are empirical.

[Classification grids](isc/Sweep.lean) model inclusive cutoffs on a common
ordered alphabet. The Grid namespace proves counts from per-class partitions
and a comparison matrix, and verifies an arbitrary bucket guess using its
two neighbors with exact repair. It proves packed histogram prefixes and
restoration of requested rows with ties and duplicates. The [integration
tests](grid_test.py) cover sklearn bindings, labels, metric evaluation and
fallback. These implementation steps and NumPy execution are outside Lean.

[Pair translation](isc/pair_source.py) emits a typed pair-loop predicate
and a proposed normalization to the shared integer kernel. The generated
Lean theorems `translated`, `port`, `sortedPort`, `histogramPort` and
`sharedPort` check all integer inputs for that expression. The sorting
and histogram routes require permutations or multiplicities representing
their input lists. The model also proves the prefix and weight identities.
The [tests](runtime_test.py) include changing the proposed sign and requiring
Lean to reject it. Missing Lean or failed proof leaves the original route.

The AST extractor, operational equivalence of Python loops to the typed
source model, live binding checks, caches, serialization, library functions
and actual Python/C++ execution are trusted or tested. A successful replay
of sampled inputs adds differential evidence only. Other routes inherit
their existing mathematical guarantees. [Usage and limits](examples/runtime/README.md).

## Placement plans

The [placement checker](placement/README.md#optional-lean-replay) has its own
proofs, none of which need Mathlib.

| Model | What Lean establishes | Evidence specific to a snapshot |
|---|---|---|
| [Placement](placement/isc_placement/Placement.lean) | The executable checker accepts exactly the plans that satisfy every final-state rule with the stated moves, cost and peak. Steps are replayed under capacity, soft and hard limits and domain caps | One plan per way of sharing pools, with its explicit steps if given |
| [Snapshot](placement/isc_placement/Snapshot.lean) | Amounts, departure credit, service counts, domains, soft limits, end limits, arrival limits and pool shares follow from the snapshot as stated | The snapshot with numbers for names, and units that make every amount whole |
| [Refute](placement/isc_placement/Refute.lean) | An accepted script rules out every destination and every choice of retired hosts | One script per case |
| [Cover](placement/isc_placement/Cover.lean) | Every plan of the snapshot, in any units, is a plan of some searched case, with the same cost and no higher peak | The cases, one per choice of removed VMs if proportional shares need it. A case can hold two ways of sharing |
| [Optimal](placement/isc_placement/Optimal.lean) | No plan leaves less weight unplaced, or ties and costs less, or ties again with a lower peak. If needed, only among plans with a direct order of moves. Or no plan has such an order | One script per objective and case |
| [Fewest](placement/isc_placement/Fewest.lean) | Raising fewer limits than stated, however far, never allows a plan | One refutation per set of lifted limits and case |
| [Detour](placement/isc_placement/Detour.lean) | No order of single moves carries out this layout without an extra move | A few VMs that block each other |
| [Failure](placement/isc_placement/Failure.lean) | If any one of the listed hosts fails after the plan, every VM that has to start again has a place, and all rules and limits hold with the load that others take over | Where VMs start again after each failure |
| [Balance](placement/isc_placement/Balance.lean) | The highest share of each host, or the guests it has no room for, before and after a plan that passes every rule, and the balance scores that follow | The shares, as exact fractions |
| [Nights](placement/isc_placement/Nights.lean) | Each night fits its window and arrival limits. Every stop breaks no rule further than the start did and has less left to do than the last stop. No order fits into fewer nights, if time alone rules that out | The steps of each night, the stops and one load per stop |
| [Bounds](placement/isc_placement/Bounds.lean) | A threshold bounds the weight of any set of retired hosts from below | Resident and forced weights supplied by Python |
| [Packing](placement/isc_placement/Packing.lean) | Item prices bound the number of identical hosts from below | Prices and normalized demands |
| [AnyOrder](placement/isc_placement/AnyOrder.lean) | Pods that look for a node one at a time: whatever nodes the others got, in any order, some node still takes this one by its requests, its rules to be apart and its spread rules | Kubernetes `prove`. Free amounts, requests, zones and the nodes that suit each pod by labels, taints and volumes are input. The audit itself does the same test in Python, and does not run Lean |
| [Relaxed](placement/isc_placement/Relaxed.lean) | No plan with up to so many moves has a balance score, prices of moves included, below a bound | `--bound --lean`. Loads, limits and capacities at the priced time steps are input. Leaving out other steps, rules and hosts' limits can only lower the bound. Room for guests counts by whole guests, as in the score |
| [Percentile](placement/isc_placement/Percentile.lean) | If few enough time steps of a host end above one level, and fewer above a second, the percentile is within the limit, by nearest rank or interpolated between two | `--lean` with `end_percentiles`. The loads at the start and of the VMs that move are input. For a target that is missed, the limit is the percentile it starts at. That no plan meets more targets, or that no plan exists because of percentiles, is the solver's claim, not a proof, except for what Leaving proves |
| [Leaving](placement/isc_placement/Leaving.lean) | A host meets its end limits and percentiles only if VMs that cost so much leave it, whatever arrives, or never. For each number of targets met, a plan costs at least so much. No plan, or none with so many moves, meets more than so many | `--bound --lean` with `targets`. The loads of the targets at the start, what each VM that can leave them frees, move costs and limits are input. So is that arrivals never lower a load. Of a limit that holds at every time step, only some steps are listed, which can only lower the bounds. The search uses its own computation of these bounds and does not run Lean. What the solver adds is not proved |
| [Components](placement/Components.lean) | Independent groups of moves can be ordered separately | None. The Python partition is trusted |

The first nine share one numbered statement of the snapshot. Python is trusted to
write it from the JSON, including defaults and priority weights. Not covered by Lean: claims
where the search finds no script (for one, some peaks over changed hosts when a pool shares in two
ways and a member declares no demand), the effect of soft limits on claims about all plans, swaps when no direct
order exists, that two or more extra moves are the fewest, that as few nights as possible need another after them, or the fewest nights where
time alone does not decide it, that no plan has a better balance beyond what `--bound` proves, that a snapshot describes a Proxmox or OpenStack cluster faithfully, anything in the Kubernetes audit but what `prove` prints, that no VM can move at all (`takers`), how much load `--headroom` says has to go and its bound on new hosts, the relative-increase tie break of `--explain`, callbacks, and the
destination elimination in [certify](placement/isc_placement/certify.py). For [time series](placement/README.md#loads-that-vary-over-time),
Python also turns each time step into a resource and `host_load` into load that stays, and one Lean file covers only its
own time steps. Those rely on CP-SAT or Python
and are compared with exhaustive enumeration in the tests.

## Shared weighted counts

[Weighted.lean](finite/Weighted.lean) proves that each nonnegative vector
of the required length and weighted sum occurs exactly once for positive
weights. It proves the binary recurrence, lookup for all positions of the
final window and a bit-width bound. The [planner](finite/weighted.py)
chooses between this and other methods. That choice, the concrete arrays,
native execution and application adapters remain outside the proof.

## Guarded SDK checks

The [SDK](SDK.md) supports three kinds of checks. Choose the one that matches the code you run.

* **Guarded rules.** The [worker](SDK.md#trust-and-failure-modes) executes Lean definitions checked against a mathematical model. The proof applies when the guard holds. The Python matcher, its normalization of source code, argument conversion and communication with the worker remain trusted. Building a fresh worker requires Lean.
* **Application and answer checks.** A [site receipt](SDK.md#check-proposals-batch-calls-and-pin-the-application) detects changes in code, bindings and worker identity. The revision label is supplied by the caller. Separately, the [rank cutoff checker](isc/rules/rank_limit/Check.lean) can validate a proposed first crossing without trusting the proposer.
* **Shared requests.** The generated `shared_answers` theorem equates the entire list of parsed results with independent dispatch, including refusals. [Each lookup](isc/Sharing.lean) requires the same key and enough table entries. [Shift corrections](isc/RankCorrection.lean) let the worker reuse a table even where the counts differ. The Python call bindings, parsing, diagnostic counters and [separate native kernel](finite/rank_queries.py) retain their own testing requirements.
* **Bounded submultisets.** The [delegation checker](examples/multisets/README.md) tests a deterministic integer identity for every proposed polynomial. An optional Lean replay certifies specific coefficient tables and claimed answers, including answers recovered after changing capacities. The performance heuristic and Python source guards remain outside the proof.
* **Native implementations.** The [statistics adapters](examples/sites/README.md) and [grouped threshold adapter](examples/sweep/README.md) combine algebraic proofs with comparisons against reference implementations. The [x86-64 experiment](pilot/README.md) checks one carry loop against a machine model. Its scope excludes production dispatch and other kernels.

The rest of this guide covers **core compiler plans**. For plugin proofs, worker caching and fallback behavior, see the [SDK guide](SDK.md).

## Check your own plan

Append these lines to the [batch example](finite/BATCH.md#try-it) after selecting `method='shared'`. Use the path to your Lean 4.35.0 executable.

~~~python
from pathlib import Path
from check_lean import verify

verify(batch, lean="/path/to/lean")
Path("BatchProof.lean").write_text(batch.certificate())
~~~

Run `lean -DwarningAsError=true BatchProof.lean` independently. A shared plan's certificate embeds its tables. Treat the file as you would the input data. For trusted programs only, [verify](check_lean.py) generates the proof files in a temporary directory, checks each one, and returns their number. A missing checker, empty list, timeout or rejected obligation raises an error. Run it before relying on a plan. An ordinary call to `minimum()` does not trigger verification. Native and shared solvers break ties by original rank. The standalone Python elimination solver can return a different optimum in elimination order.

* For a finite search or an open native session, pass the object to `verify`. The default checks scored execution. Use `scoring=False` for feasibility, counts or the first feasible witness. For native sessions use the same `merge` setting as execution. Recheck after an edit, a rebind or a change of reduction.
* For a mixed batch, `verify` checks shared groups and separate plans. Use `batch.certificates()` to save all files. The checker shares the model source across separate native plans, preserves each distinct set of obligations in its own namespace, and skips byte-identical copies within a chunk. An all-shared certificate covers both score directions and feasibility.
* For a bounded recurrence, verify the result of [`certify`](kernels/bounds.py) or use `emit.py --bounds ... --lean /path/to/lean`. Large traces split into several files. Keep all of them. Checked emission requires input bounds, which can be singleton intervals for fixed inputs.
* For [products](PRODUCTS.md), pass a bound plan or threshold result and the same Mathlib option as for scalar projections. The proof checks the residual integer sides after cancellation. General search certificates check the growth comparisons and boundary signs separately. The [likelihood example](Likelihood.lean) also proves the entire threshold for the specified problem.
* For a scalar `Program` or a divisibility scan, pass `mathlib="/path/to/mathlib"` as well. On scan plans add `period=True` to include the full-period calculation and use the same `valid` mask as the computation. The command below checks a scan before writing output.

~~~sh
python3 -B emit.py loops/search.py out/scan --upper 1600 --lean /path/to/lean --mathlib /path/to/mathlib
~~~

## Coverage

| Transformation | What Lean establishes | Evidence specific to a plan |
|---|---|---|
| [Affine paths](Parametric.lean) | Integer ranges, capped payments, challenger bounds, price reuse, Add1 stopping and first-hit grids | All recorded affine conditions over a segment, assuming complete extraction |
| [Rational products](Products.lean) | Signed powers, factorial gaps, outward rounding, power and sum bounds, monotonicity and strict thresholds | Residual product inequalities, including growth and boundary queries |
| [Integer projections](Projection.lean) | Reduction through signed arithmetic, positive constant division, absolute value, low-bit masks, capped valuations and exact demands | Expression trees, merged input requirements and prime conditions for each query |
| [Divisibility scans](loops/Scan.lean) | Modular dot products, reciprocal reduction, power-of-two suffixes and bitwise union | Byte weights, checked 24-bit prefix bounds when selected, reciprocals, bias, every live lookup bit including collisions, and direct suffix assumptions |
| [Complete periods](finite/Period.lean) and [coverage](finite/Coverage.lean) | Unique simultaneous residue, affine root classes and multiplicities, row commutation and the compressed regular-row recurrence | Pairwise coprimality, root or absence for each active target, weights and totals |
| [Bounded kernels](kernels/Bounds.lean) and [families](kernels/Family.lean) | Unsigned interval arithmetic, guard conditions, capped runs of columns, rolling history, and safe reuse given sufficient dependencies | Local operation bounds, input read intervals and history lags from the analyzer |
| [Grid](finite/Grid.lean) and [optimum](finite/Optimum.lean) | Mixed-radix inverse, prefix splitting, worker bounds, empty results, optimum, ties and earliest rank | Domain sizes, split points and width checks |
| [Grouping](finite/Grouping.lean) | Replacing equal incident slices by the earliest representative with its multiplicity preserves a reduction | Signature partition, representatives and counts. Native plans export the partition from the implementation |
| [Elimination](finite/Elimination.lean) | Local joins and reductions agree with exhaustive elimination in any permutation | Reconstruct each step from input scopes. Check its references, remaining axes, all eliminated variables and the final scalar join |
| [Sparse updates](finite/Dependencies.lean) and [edit streams](finite/Incremental.lean) | Cold results are independent of prior contents. Reusing a valid cache is exact when all local keys and incoming tables agree. Propagation by whole-table equality is sound | The same instruction list used to generate sparse code is checked for forward references, repeated outputs and missing conditioning axes |
| [Packed inequalities](finite/Packed.lean) | Separable subtotals, threshold sweep, intersection and bit-plane selection retaining every tie | Left and right term partitions and the split point for applicable rules |
| [Related searches](finite/Batch.lean) and [physical offsets](finite/Scatter.lean) | A bin with a uniform cost change or rejection suffices. Worker reductions compose. Projected keys are in range and distinct regions are disjoint | Correspondence between input factors and numbered tables, repeated terms, common gates, query scopes, allocated regions and actual filtered offsets and signed adjustments recomputed from local tables |

## Trust boundary

These certificates are useful for detecting a bad transformation even when a small test set happens to pass. **A successful check is a statement about the supplied plan under its hypotheses.** It does not certify the numerical output of a native run. There is no single proof connecting every input program to every backend.

1. The frontend and exporter supply the problem. They are responsible for faithful parsing, input values, factor identities, complete incident slices and the association between names, indices and table contents. A wrong problem supplied consistently can pass its checks. A caller-provided `direct` function remains the caller's responsibility.
2. The interval analyzer still establishes the origin of branch facts, reachability and completeness of the trace. The cache theorem needs every observable input in the key. The native tests exercise actual invalidation flags, mode switches and recovery after failed solves.
3. The arithmetic proofs assume that execution implements the specified operations. Packed mask construction and sorting, exceptional period row assembly, histogram witness reconstruction, native memory accesses, thread coverage and emitted C++ or device code still have executable checks. The plan certificates do not authenticate compiled binaries or cached libraries.

## Replay

Use Lean **4.35.0** and a built checkout of [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The first command checks the standard-library models and examples with a C++20 compiler. The second adds the Mathlib proofs and the [pinned public research inputs](https://github.com/scottleibrand/squarefree-remainders/tree/5f2c287da05faae72e0ac2b982b825dd97e15c3c). It reads that revision with Git and runs trusted reference code. Both work on CPU.

~~~sh
python3 -B check_lean.py --lean /path/to/lean --examples
python3 -B check_lean.py --lean /path/to/lean --mathlib /path/to/mathlib --examples --repo ../squarefree-remainders
~~~

The full fixture replay includes all seven streams in the [batch benchmark](finite/BATCH.md). The 138 questions left separate use 86 distinct plan checks. Two sets of inputs can yield the same check when the data changes but the checked grouping and schedule stay the same. This says nothing about whether their numerical answers agree.

The [replay log](verification-mac.txt) lists the checked models, emitted certificates, expected failures and reported axioms. Lean runs with warnings fatal, two threads and a 2,304 MiB limit per invocation. Concrete checks use kernel reduction. Invalid examples include a changed lookup bit, insufficient history, a wrong class size, a missing factor, an omitted projection axis and a corrupted cost adjustment. The runner requires Lean to reject each false check. Use [standalone.py](standalone.py) for differential execution tests and [the batch benchmark](finite/BATCH.md#measured-results) for timing measurements.
