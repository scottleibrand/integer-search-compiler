# Checking minimum host counts on public vector packing instances

See also [the larger sweep](vectorpack/README.md) for cases up to 500 items.

**Nine gaps closed in the published tables.** For nine of the ten 20-item,
10-resource New class 6 instances, the best published heuristic used one more
bin than the listed lower bound. We verified that each of those extra bins is
necessary. The tenth heuristic already matched its bound. All ten have
`OPT = -1` in the [instance table](https://github.com/Vectorpack/Benchmark_instances/blob/6e701472da35e08609fa2e1f34aee1c4cdf2c85d/multi_dimensions/OPT_solutions_New.csv#L1022-L1031).
The [authors' heuristic results](https://github.com/Vectorpack/experiments_vector_paper/blob/381d09e3340a0598c33ea671545a6b9f87d46837/results_data/New_summary_known.csv#L1022-L1031)
already attain all ten counts. Our contribution is independently checkable
evidence for those counts. Priority beyond these tables is unestablished.

| New instance suffix in `class6_20_10_*` | Listed lower bound | Best heuristic | Weight sum / maximum per bin | Verified minimum |
|---|---:|---:|---:|---:|
| 0 | 5 | 6 | 221/42 | 6 |
| 1 | 6 | 7 | 25/4 | 7 |
| 2 | 8 | 9 | 35/4 | 9 |
| 3 | 6 | 7 | 27/4 | 7 |
| 4 | 7 | 8 | 37/5 | 8 |
| 5 | 6 | 7 | 19/3 | 7 |
| 6 | 6 | 7 | 25/4 | 7 |
| 7 | 8 | 8 | 16/2 | 8 |
| 8 | 6 | 7 | 486/76 | 7 |
| 9 | 8 | 9 | 26/3 | 9 |

Two controls also passed. [New class1_20_3_0](https://github.com/Vectorpack/experiments_vector_paper/blob/381d09e3340a0598c33ea671545a6b9f87d46837/results_data/New_summary_known.csv#L2)
has known optimum 11 and weight ratio 21/2.
[Panigrahy class4_20_3_0](https://github.com/Vectorpack/experiments_vector_paper/blob/381d09e3340a0598c33ea671545a6b9f87d46837/results_data/Panigrahy_summary_known.csv#L542)
already matches the volume bound of three bins despite its missing OPT entry.

## Replay from this directory

```sh
python3 bench_vectorpack.py
# Optional fresh search in a virtual environment
python3 -m pip install '.[solve]'
python3 bench_vectorpack.py --solve --seconds 5
```

The [script](bench_vectorpack.py) fetches two checksum-pinned archives from
[Vectorpack](https://github.com/Vectorpack/Benchmark_instances/tree/6e701472da35e08609fa2e1f34aee1c4cdf2c85d/multi_dimensions).
For offline use pass `--archives DIR` containing `New_instances.tar.gz` and
`Panigrahy_instances.tar.gz`. The default replay needs no solver.

Each item becomes one required new VM. Each bin becomes an identical host.
For a fixed host count, the SDK checks feasibility. Integer item weights
provide a separate lower bound. Enumerate all subsets that fit one host,
pruning when a nonnegative demand exceeds remaining room. If no such subset
weighs more than D, then k hosts can hold at most kD total weight. For case 0,
all 1,798 subsets including the empty set weigh at most 42 each. Five hosts
can hold at most 210, short of 221. The stored assignment fits six.

With `--solve`, OR-Tools GLOP proposes weights and the SDK's CP-SAT backend
proposes assignments. Replay recomputes the maximum with integers and checks
every assignment against both the original vectors and `isc_placement.check`.
Both modes passed on all 12 cases with OR-Tools 9.15.6755 for search.
These results concern minimum bin count only. We did not compare solver speeds.

## Lean replay of all 70 missing 20-item optima

```sh
python3 bench_small.py --lean /tmp/Vectorpack.lean
lean /tmp/Vectorpack.lean
```

Choose a fresh output path. Offline replay also accepts `--archives DIR` with
both archives and the pinned `OPT_solutions_New.csv` and
`OPT_solutions_Panigrahy.csv` tables. No solver is required.

[The sweep](bench_small.py) selects every 20-item row marked -1 in those
tables. All 60 Panigrahy cases admit a packing at the volume bound. A simple
largest-first search that skips identical residual capacities finds them.
The SDK independently rejects one fewer host by capacity. For the ten New
cases above, the sweep uses the stored assignments and integer weights.
The listed lower bounds are used only for comparison.

[The Lean model](isc_placement/Packing.lean) requires a permutation of every input item
across the bins and checks each bin by subtracting demands in input order.
For every row, Lean 4.38.0-rc2 checked a concrete feasible packing and a
matching lower bound on every packing in that model, using kernel reduction.
The weighted proof recursively checks the maximum price of any feasible
subset. The volume proof uses one overloaded coordinate. Neither assumes the
search found the best solution. Python is trusted to translate the pinned
files into the intended Lean inputs. These are static, identical hosts with
mandatory items. The proofs do not cover live migration or the full SDK.

## Where the evidence applies

- **Packing researchers** can reuse the certificates to score heuristics.
  Clément Mommessin, Thomas Erlebach and Natalia Shakhlevich,
  [Classification and evaluation of the algorithms for vector bin packing](https://www.sciencedirect.com/science/article/pii/S0305054824003320),
  *Computers & Operations Research* 173 (2025), describe these benchmarks
  and the [VPSolver](https://research.fdabrandao.pt/vector_packing_solver/)
  comparison. For larger cases, compare against that solver and direct CP-SAT.
  Stop full subset enumeration when the pattern count becomes prohibitive.
  A weight bound below a feasible count leaves a gap. A solver timeout settles nothing.
- **Fleet planners** need evidence that workloads can move before a host is
  removed, as the [Kubernetes autoscaler FAQ](https://github.com/kubernetes/autoscaler/blob/master/cluster-autoscaler/FAQ.md)
  illustrates. These static cases measure packing only. The [Azure packing trace](https://github.com/Azure/AzurePublicDataset/blob/master/AzureTracesForPacking2020.md)
  supplies real requests and machine-dependent sizes. A snapshot test would
  need an explicit fleet and generation choice. The trace cannot establish
  what a production planner missed.
- **Machine reassignment** has [official ROADEF/EURO 2012 data and a checker](https://roadef.org/challenge/2012/en/instances.php).
  The instances are generated. Zero departure credit models transient usage
  for direct reassignment. The [Google specification](https://roadef.org/challenge/2012/files/problem_definition_v1.pdf)
  also requires location spread, neighborhood dependencies and a weighted
  cost function absent here. Defer score comparisons until those rules match
  and the official checker agrees.
- For harder infeasibility claims, [VeriPB](https://veripb.org/) offers a
  proof format for independently checked bounds. A placement encoding would
  still need validation. Start with the small cases above and reject any
  translation that changes their optimum.
