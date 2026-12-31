# S3 upload throughput with on-demand part buffers

**All five local workloads passed the prespecified 3% noninferiority test.** A fresh randomized comparison used 94 pairs (188 transfers) with the same Vitess code and AWS Go transfermanager v0.6.13. The only change between the two builds was the [buffer pool patch](../demand.patch). All scheduled transfers completed and passed the integrity checks. No pair was discarded or replaced.

On the primary workload, 16 compressed backup stripes totaling 1,600 MiB of input, the median reduction in peak client RSS within pairs was **37.3%**. The estimated geometric mean throughput was 102.15% of baseline, with a 95% one-sided lower limit of **100.99%**. For 4 GiB of input the memory benefit shrank to 4.5%. No general speedup or worst-case memory reduction is claimed.

[Plan fixed in advance](PLAN.md) · [Raw pairs](fresh.csv) · [Statistics](summary.csv) · [SciPy cross-check](crosscheck.txt) · [Benchmark design and code](../README.md)

| Streams | Input MiB | Pairs | Median paired RSS reduction | Throughput relative to stock | 95% lower limit | Median ratio lower limit¹ |
|---|---:|---:|---:|---:|---:|---:|
| 16 compressed, primary | 1,600 | 24 | 37.3% | 102.15% | 100.99% | 100.21% |
| 16 compressed | 4,096 | 12 | 4.5% | 99.83% | 99.15% | 99.17% |
| 4 uncompressed | 1,024 | 24 | 11.3% | 99.49% | 98.03% | 98.51% |
| 1 uncompressed | 512 | 10 | 1.0% | 99.95% | 99.40% | 99.08% |
| 4 uncompressed | 256 | 24 | 15.4% | 103.84% | 99.08% | 96.06% |

¹ Secondary exact sign bounds have at least 95% coverage under the assumptions below. The shortest workload was inconclusive on this median check. Its individual ratios ranged from 82% to 136%. For 1 GiB, a single pair fell to 84.7%, and the geometric mean was 101.23% with the original first versus 97.78% with the patch first. These are reasons to avoid a guarantee for any one transfer. Order was exactly balanced in each workload. The primary workload's estimates were 101.88% and 102.43% in those two orders.

Peak RSS was lower in 93 of 94 pairs. In the remaining single-stream pair it increased by 0.4 MiB. Five workers per file were available throughout. Observed savings depend on how many buffers the application actually needs.

## Additional sensitivity check

One large negative outlier in the 1 GiB case motivated an **exploratory** [randomization check](order_check.py) after the primary analysis. It tests a different, sharp null that every slot's throughput is multiplied by exactly 0.97 under the patch. It assumes no carryover between runs. It does not require normally distributed log ratios or establish a confidence bound for an average effect with heterogeneous treatment effects.

Condition on the sequence of workloads. For each case divide the observed throughput of every patched slot by 0.97 to impute stock performance under that null. Let each pair's factor be the adjusted throughput in its first slot divided by that in its second slot. The product of candidate-to-stock ratios for an assignment is proportional to the square of the product of factors for pairs assigned the patch first. Count every balanced assignment with a product at least as large as observed using exact rational comparisons. All [five one-sided p-values](order.csv) were below 0.011. The prespecified t test remains the decision rule.

## What the experiment can support

The test measures the memory of the Vitess client process and upload throughput through completion. It uses real SDK calls, streaming compression where indicated, TLS and a separate receiver with a shared rate limiter and per-request delay. Each process starts fresh. The receiver checks completion order and the client verifies each part digest. Both variants must send identical byte counts and numbers of parts. There is no live S3 account or persistent object. The compressed source is structured taxi data, a proxy for backup data.

Local receiver measurements let maintainers reproduce a proposed SDK change without cloud credentials or charges. The related [AWS SDK PR #3740](https://github.com/aws/aws-sdk-go-v2/pull/3740) reported a similar local check of allocated bytes and part digests for a different, seekable workload. This experiment measures peak RSS and time as well. The [pool microbenchmark](../micro.log) isolates the change in allocations. A bandwidth ceiling can hide small CPU costs. Client and receiver share CPU here. Real network variability, retries, service throttling and competing workloads could change the peak number of buffers actually needed. Testing a real deployment would be appropriate before giving a production throughput guarantee.

## Reading the confidence bounds

The [plan](https://github.com/scottleibrand/integer-search-compiler/blob/fa35f2193c4ef20a4f66b6a4fce38701dbfb0afa/examples/s3-upload/noninferiority/PLAN.md) was pushed before running the fixed schedule. The original 34 pairs served only as pilot data. The 3% margin was an engineering choice. It would allow about 111 seconds of additional elapsed time per hour. A stricter tolerance can be compared directly with the reported lower limits.

The effect is the geometric mean of paired throughput ratios, patch divided by baseline. Within each workload, the one-sided 95% lower limit is the exponential of a paired Student t limit on log ratios. A lower limit above 97% passes the prespecified test. Limits apply to a workload's typical multiplicative effect, not to every individual backup. A claim covering all five cases requires all five to pass. If any null is true, the chance of rejecting every null is at most the chance of rejecting that true null. This does not make the individual confidence intervals simultaneous.

The t analysis assumes independent pairs and sufficiently regular log ratios. Randomizing the order and balancing which binary ran first mitigates some sources of bias. A single shared machine can still experience serial load variation, and individual outliers can affect small samples. The distribution-free sign check targets a different statistic, the median ratio. Its conservative lower limit uses the largest order statistic with binomial lower-tail probability at most 0.05 under independent samples with the same median. See [summary.csv](summary.csv) for order-specific estimates, individual extremes and median limits.

## Reproduction

Using Python 3.12, the first three checks need only the standard library. The fourth uses SciPy and NumPy. Run them from this directory.

```sh
python3 test_analysis.py
python3 analyze.py fresh.csv | diff -u summary.csv -
python3 order_check.py fresh.csv | diff -u order.csv -
OPENBLAS_NUM_THREADS=1 python3 crosscheck.py fresh.csv summary.csv
```

For a new measurement run, first follow the [Vitess build and replay instructions](../README.md#rebuild-and-benchmark). In the resulting output directory, go to `lazy/`, which contains the confirmation binaries, receiver, input and `compare.py`. Use the absolute path to this directory in place of `$study` in the commands below. The runner refuses to overwrite `fresh.csv`. Keep the system free of competing work and let the entire schedule finish.

```sh
python3 "$study/run.py"
python3 "$study/analyze.py" fresh.csv > summary.csv
python3 "$study/crosscheck.py" fresh.csv summary.csv
```
