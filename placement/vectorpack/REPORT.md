# Reference optima and improved packings for Vectorpack

Of 774 instances marked `OPT = -1` in Vectorpack’s New and Panigrahy
tables, we verified **379 exact bin counts**. In 141 cases the published
lower bound and best heuristic count differed. In the other 238 they
already agreed. The [reference CSV](reference.csv) also includes 194
improved packings for which the optimum remains unknown.

| Family | Missing OPT in source | Exact counts | Nonzero gaps closed | Better packings | Stronger lower bounds |
|---|---:|---:|---:|---:|---:|
| New | 354 | 54 | 53 | 171 | 27 |
| Panigrahy | 420 | 325 | 88 | 152 | 0 |
| Total | 774 | 379 | 141 | 323 | 27 |

Columns overlap. For example, a new packing that meets the existing lower
bound counts as both an improved packing and a closed gap. We have no
update for 201 instances. The comparison uses the [benchmark tables](https://github.com/Vectorpack/Benchmark_instances/tree/6e701472da35e08609fa2e1f34aee1c4cdf2c85d/multi_dimensions)
and the [experiment summaries](https://github.com/Vectorpack/experiments_vector_paper/tree/381d09e3340a0598c33ea671545a6b9f87d46837/results_data)
for [Mommessin, Erlebach and Shakhlevich (2025)](https://doi.org/10.1016/j.cor.2024.106860).
These are improvements relative to those releases. Priority in the wider
literature is unestablished.

## Using the data

Join on **both** `family` and `instance_name`. Names recur in different
families. For an update to the OPT tables, use only rows with `OPT > 0`.
Each has a feasible assignment and a matching lower bound. Where
`OPT = -1`, the inclusive interval runs from `lower` to `upper`.
The new upper bounds can be used for future comparisons while preserving
the original paper’s historical algorithm scores.

## A case where a second price vector matters

New `class6_40_10_2` had a lower bound of 13 and a best packing of 16.
The [assignment and two price vectors](results.json) certify 15.
Each feasible subset of a single bin has first price at most 280.
The items total 3,919. Fourteen bins would leave just one unit unused,
so each bin would need first price at least 279. Every subset meeting
that threshold has second price at most 280. Its total over 14 bins could
therefore reach only 3,920, below the required 3,948. The assignment fits
15 bins, completing the proof.

At 500 items, New `class1_500_3_8` illustrates the distinction between an
improvement and a solution. We reduced the best count from 188 to 178.
The lower bound is still 164.

## Independent replay

From the [placement directory](../), with Python 3.10+ and Lean 4.38.0-rc2,
choose fresh output paths and run

```sh
python3 bench_small.py --lean /tmp/Small.lean
python3 bench_large.py --lean /tmp/large-packing
lean /tmp/Small.lean
lean -j1 -s 64000 /tmp/large-packing/New_class6_40_10_2.lean
```

Both Python commands fetch checksum-pinned public inputs. No solver is
needed. The final command checks the example above. Each other large
instance has its own Lean file. The [small-case notes](../BENCHMARKS.md)
and [larger study](README.md) give offline instructions, solver controls,
and reproduction details. All reported bounds and assignments passed
Lean kernel checks on normalized inputs. Python handles file parsing,
translation, ordering and joins. The search programs are outside the proof.

A separate [VPSolver and SCIP control](arcflow.csv) reproduced 26 of the
30 ten-dimensional New class 6 optima tested at 20, 40 and 60 items.
All reported optima agreed. The time budgets differed, so these experiments
do not establish a speed advantage.

OpenAI Codex performed the computations, developed the code and proofs,
and wrote this report at Scott Leibrand’s request. The benchmark data
and original experimental results are the Vectorpack authors’ work.
