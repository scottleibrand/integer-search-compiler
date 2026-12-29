# Larger public packing certificates

The two pinned benchmark tables have 704 rows with more than 20 items and
`OPT = -1`. We attempted 701, skipping three whose listed
bounds already met. The [results](results.json) contain our prices and
assignments in original file order. They cover all 309 matched lower and
upper bounds we established plus 194 additional strict improvements.
No result is claimed here for the other 201 rows.

| Items | Checked rows | Exact minima | Better than best_overall | Stronger than LB |
|---:|---:|---:|---:|---:|
| 40 | 70 | 70 | 7 | 9 |
| 60 | 67 | 67 | 21 | 9 |
| 120 | 73 | 58 | 36 | 0 |
| 250 | 138 | 63 | 113 | 0 |
| 500 | 155 | 51 | 146 | 0 |
| Total | 503 | 309 | 323 | 18 |

132 previously nonzero gaps closed. The other 177 exact rows already
had matching lower bounds and heuristic counts. Across 323 improvements
the total reduction is 688 bins, counting independent instances. These
are benchmark scores, not fleet savings or a speed comparison. For example,
New class1_500_3_8 drops from 188 bins to 178. Its lower bound is still 164.

## Replay

From `placement/`, use Python 3.10+ with no solver. Choose a fresh
directory for Lean source. Each row prints case, published LB, published
best, checked lower bound and checked upper bound.

```sh
python3 bench_large.py --lean /tmp/packing
# Example of an entire proof for one instance
lean -j1 -s 64000 /tmp/packing/New_class6_40_10_2.lean
```

For offline use, pass `--archives DIR` with the two archives from
[Vectorpack](https://github.com/Vectorpack/Benchmark_instances/tree/6e701472da35e08609fa2e1f34aee1c4cdf2c85d/multi_dimensions)
and the two [summary files](https://github.com/Vectorpack/experiments_vector_paper/tree/381d09e3340a0598c33ea671545a6b9f87d46837/results_data)
named `New.csv` and `Panigrahy.csv` locally (upstream suffix
`_summary_known.csv`). All four checksums are pinned. The Lean files
contain normalized input data, so regenerate locally. The script checks
assignments directly and through the placement SDK. It uses exact volume
bounds on 483 cases and SDK weighted bounds on the 20 New class 6
cases of sizes 40 and 60. Python translates
the inputs, grouping items by assigned host for volume proofs and
sorting the 60-item weighted cases to reduce kernel work. The generated kernel proofs check both sides within the
[packing model](../isc_placement/Packing.lean). The larger weighted proofs split exhaustive
checks into smaller kernel declarations to bound memory use. Run sequentially.
Generating a file alone does not verify it.

All 503 stored bounds and assignments passed Lean 4.38.0-rc2 kernel
checks during development. Checks included batched declarations and
different item orders. No native evaluation axiom was used. The C++ search,
LP, CP-SAT, input parser, assignment regrouping and table comparison are
outside the proof.

## Why the 40-item exception works

For New `class6_40_10_2`, the table says 13–16. The assignment fits 15.
Every feasible single-bin subset has first price at most 280. Total first
price is 3,919, so at 14 bins there is one unit of unused price. Hence
every bin must score at least 279. Among those patterns the second price
never exceeds 280, yet its total is 3,948, above 14 × 280 = 3,920.
This rules out 14. Both sets of prices are stored with the assignment.
The other 19 weighted cases use one price vector each.

For discovery we used LP prices with violated single-bin constraints added
iteratively and a CP-SAT exact cover search over feasible patterns. For the
exception we split on whether items 5 and 12 (zero-based) share a bin and
used LP perturbations of the tight patterns to find the two price maps.
The final certificate needs no branch assumption or floating-point LP.
For the remaining families, the candidate generator searches local moves
and swaps. A miss only guides the next guess. It never raises a lower bound.

### Reproduce the local search

```sh
g++ -std=c++17 -O3 vectorpack/search.cpp -o /tmp/vp-search
python3 bench_large.py --export > /tmp/vp-input
python3 vectorpack/local.py /tmp/vp-search < /tmp/vp-input > /tmp/vp-plans
```

The search uses the pinned integer ranges. Random shuffles can vary by
standard library. Output rows are family, instance, bin count and
zero-based bin numbers in input order. See the separate replay above for
the stored evidence. The price generation and local search are untrusted.

## Scope and prior art

The comparison is to the 351 construction heuristics in
[Mommessin, Erlebach and Shakhlevich](https://doi.org/10.1016/j.cor.2024.106860).
Both upstream default branches still pointed to the pinned revisions on
review. A search for exact case names and the benchmark repositories plus
a screen of [indexed citations](https://openalex.org/W4403118398) found
no later assignment or proof settling these specific gaps. Coverage is
incomplete. Related [price-and-branch work](https://doi.org/10.1007/978-3-031-86849-8_16)
exists, and [Hexaly's comparison](https://www.hexaly.com/benchmarks/hexaly-gurobi-or-tools-on-the-vector-bin-packing-problem-vbp)
uses different data derived from ROADEF. No claim of priority, novelty of
the techniques, or superiority to specialized solvers follows.
