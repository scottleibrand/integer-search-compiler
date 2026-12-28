---
name: guarded-integer-optimization
description: Profile integer workloads, find matching Lean-verified SDK plugins, measure net benefit, and retain exact fallback.
---

# Optimize a measured integer hotspot

Use the checkout containing this file. Read SDK.md and run `python -m isc catalog`.
The SDK needs CPython, Lean 4.35 and a C compiler. Use an isolated environment
with the checkout root on PYTHONPATH to import isc into another project.

1. Use an existing trusted profile or capture a representative run. Pass
   source paths and `--profile app.prof` to `python -m isc scan`. Identify
   the largest avoidable wall time, including costs from callers and I/O.
2. Preserve the original function. Compare its exact semantics with the
   proposed source.py and Model.lean, especially signed inputs, endpoint
   inclusivity, duplicates, error handling, overflow and mutability. Never
   silently replace floating-point operations with exact arithmetic.
3. Use Suite(only=[name], strict=True) in a context manager. Wrap the live
   callable and test try_fast against exhaustive small and random cases,
   including a declined input. Assert that the fallback executed. Export
   the proof and receipt via `python -m isc check --only NAME --export DIR`.
4. Benchmark matched calls with isc.assess against the strongest available
   practical control. Include the worker build, conversion, call volume,
   guard hit rate and end-to-end runtime. Use try_fast with an independent
   oracle for large queries. Avoid unbounded fallback on infeasible sizes.
5. If no built-in rule matches, inspect the explicit backend catalog. For a
   new algorithm with an existing model use a replaces plugin. Review new
   models separately. Never widen the matcher to force a hit. Load trusted
   plugins only. Add an incorrect rewrite test and run python sdk_test.py.
6. Recommend adoption only when the measured benefit or verification value
   justifies it. Report what Lean proved, remaining trusted code, fallback
   behavior, speed against the best control, and any regression.

For repeated calls, look for `shared_intermediate` in scan output. Compare
`suite.try_many(calls, report=stats)` and `share=False` for the same inputs.
Check order, duplicates, refusals, changed keys, different widths and breaks
in the mathematical bound. Check against a prepared library control too.
See [SDK.md](../../SDK.md#sharing-intermediate-results) for the proof interface.

If exact matches are rare, rerun the scanner with `--opportunities`.
A `review_only` finding is a lead for inspection, never a proof of
equivalence. Check the real class and call site. Preserve ordering, duplicate
coordinates and object semantics. Compare a direct library call before
writing a new plugin. See the [SageMath trial](../../examples/sage/README.md).

For changing bounded sums or SymPy nC batches, keep distinct inputs together.
The [multiset planner](../../examples/multisets/README.md) can infer a
common reference even without an edit log. Inspect its report. Compare
against caching by sorted capacities and, when available, updating a known
base directly. Include independent verification time when pricing delegation.

For a trusted Python fixture with repeated calls, use
[runtime discovery](../../examples/runtime/README.md). Import any target
libraries first. Scope the current-thread observer to the application.
Inspect report, reuse hints and declines. Never auto-enable a review-only
lead. Tune only pure, tractable calls. Supply expected batches and check
whether the observed cache temperature matches deployment. Inspect losing
routes and startup costs. Release snapshots, compare the selected plan on
fresh inputs and test changed bindings, guard failure and fallback.
For a [scikit-learn threshold grid](../../examples/grid/README.md) use
`plan.wrap(tuner)` before fitting and compare complete held-out validation
runs. Clear the trace promptly to release training labels and scores.
Include the per-function Lean certificate for supported pair expressions
and distinguish model proofs from measured Python/native behavior.
