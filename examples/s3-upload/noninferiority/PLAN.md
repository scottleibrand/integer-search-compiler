# Prospective test of S3 upload throughput

This plan is fixed before the new runs. The earlier 34 pairs were inspected to choose cases and replication counts. They will not enter the test. The result concerns this machine, proxy data and local TLS harness. It cannot establish noninferiority on AWS or for arbitrary streams.

## Decision rule

The primary case is the 1,600 MiB compressed, 16-stripe backup, the use case with the largest observed memory benefit. Compare the prototype with unmodified transfermanager v0.6.13 on unchanged Vitess S3 code, five workers per stream. Use a throughput margin of 3% as an engineering judgment, equivalent to up to 111.4 seconds extra for a baseline hour at the boundary. This is not an AWS service objective. Report the bound so others can apply different tolerances.

For each pair let r be new / old encoded throughput, equal to old / new elapsed microseconds when byte counts match. Use independent pairs as the sampling units. For x = log(r), test the null that the population mean of x is at most log(0.97). Report exp(mean(x)) and the one-sided 95% lower confidence limit exp(mean(x) − t(0.95, n−1) × sd(x)/√n). Pass only if that limit exceeds 0.97, with no rounding before the comparison. The t procedure assumes approximately normal sampling behavior of the mean log ratio. Record order effects, tail observations and an exact sign-test lower bound for the median as sensitivity checks. A median result cannot replace a failed mean test.

A broader claim covering all five workloads requires every workload to pass the same test separately. This is an intersection-union test at 5%. The case limits are pointwise, not a simultaneous confidence band. The primary case is contained in this broader requirement. Do not select or pool successful cases to claim a suite-wide win. Report paired memory changes descriptively, including any regressions. No superiority claim.

## Fixed schedule

| Stripes | Input MiB | Compression | Mbit/s | Delay ms | Fresh pairs |
|---|---:|---|---:|---:|---:|
| 16 | 1600 | yes | 1000 | 10 | 24 |
| 16 | 4096 | yes | 1000 | 10 | 12 |
| 4 | 1024 | no | 5000 | 50 | 24 |
| 1 | 512 | no | 1000 | 30 | 10 |
| 4 | 256 | no | 5000 | 50 | 24 |

Randomize the order of the 94 pairs and balance which version goes first within each workload, using the fixed seed in run.py. Run the two versions back-to-back in separate fresh processes. Reuse the prior confirmation binaries, input file and harness. Verify input digest before starting. Record both results, including every timing outlier. No interim stopping, changes to sample sizes or outlier rejection. An execution or integrity failure interrupts the run for diagnosis and must be disclosed. Never count an incomplete pair. Require equal encoded sizes and part counts within a pair. The harness checks SHA-256 part digests, completion and concurrency.

With log-ratio SD around 3% as in the original 1,600 MiB and 1 GiB cases, 24 pairs give a one-sided t interval extending roughly 1.05 percentage points below a near-unity estimate. Use fewer pairs for the more stable long and single-stream controls. The short 256 MiB workload was very noisy and may remain inconclusive. Clock drift, shared CPU and serial dependence can affect nominal coverage. Save all run data and the analysis.
