# Allocate multipart upload buffers as streams need them

This [prototype patch](demand.patch) for the AWS SDK for Go v2 reduces memory use when several S3 uploads stream from pipes. It keeps the same concurrency ceiling and requires no new setting. In a [prospective follow-up with 94 fresh pairs](noninferiority/README.md), all five local Vitess workloads passed a 3% throughput noninferiority test. Peak client memory fell in 93 pairs. The primary 16-stripe case saved a median 37.3% within pairs. Savings shrank as the streams filled more buffers. The test does not establish production S3 performance.

OpenAI Codex developed the patch, benchmark, Lean model and analysis at Scott Leibrand's direction. This standalone experiment grew out of research on buffering during data transfers. It uses a standard resource pool technique. It makes no claim of mathematical novelty and does not require the Integer Search Compiler.

## Scope and prior work

Vitess at [f417c082](https://github.com/vitessio/vitess/blob/f417c082a765cd6a23df714ae515bb93d16c0afb/go/vt/mysqlctl/s3backupstorage/s3.go) streams through a pipe into transfermanager v0.6.8. The [SDK file optimization](https://github.com/aws/aws-sdk-go-v2/pull/3740) following [issue 3453](https://github.com/aws/aws-sdk-go-v2/issues/3453) avoids the pool for regular files and two specific in-memory readers. It explicitly leaves other bodies on the buffered path. The [v0.6.13 upload code](https://github.com/aws/aws-sdk-go-v2/blob/dabcc4e24717a8c090e1eec592b8bd892c35c0c3/feature/s3/transfermanager/api_op_UploadObject.go) still creates a pool of concurrency + 1 for a multipart pipe. Searches for transfermanager memory, buffers and defaultSlicePool turned up no matching issue or PR for on-demand pipe buffers.

The current pool allocates every slice up front. The patch takes a permit, reuses an idle slice if possible, otherwise allocates one part. Return publishes the slice before the permit. Separate channels matter because a FIFO preloaded with empty placeholders can allocate on every borrow until all placeholders have been used, even with only one active borrower. The new pool retains its high-water allocation until close. It does not shrink, change part boundaries, reduce retries or substitute a seekable reader for a live pipe.

For 16 files, six slots per file and 5 MiB parts, the eager pools allocate 480 MiB of backing arrays. Two buffers ever needed per file would cost 160 MiB. Six would still cost 480 MiB. The first read, other buffers, allocator behavior, garbage collection and compression also affect RSS. In-flight HTTP requests are not the number of buffers held.

## Initial 34 pairs with unchanged Vitess upload code

Peak client RSS fell in all 34 paired runs. The candidate was faster in 17 of 34. Treat throughput as broadly similar in these experiments. In the fast 1 GiB test, the ratio of medians favored the patch by 0.7%, while the median within-pair change was −0.2%. Small timing differences are unstable. Prefer this approach for many streams that rarely fill their pools. Do not promise savings for long saturated transfers.

[Raw confirmation](confirm.csv) · [Medians and ranges](confirmed.csv) · [Paired comparisons](paired.csv)

SDK v0.6.13, five workers per file. Each pair uses the same input and link. Entries show baseline → on-demand medians. Speed is aggregate encoded MiB per second. A pair counts as lower RSS only for a strict decrease.

| Stripes | Raw MiB | Gbit/s, delay | Peak RSS MiB | MiB/s | Speed change | Pairs with lower RSS |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 512 | 1, 30 ms | 81.6 → 79.5 | 114.0 → 114.3 | +0.3% | 4/4 |
| 4 | 256 | 5, 50 ms | 202.9 → 170.3 | 291.8 → 308.3 | +5.6% | 10/10 |
| 4 | 1024 | 5, 50 ms | 204.6 → 179.9 | 463.6 → 466.9 | +0.7% | 12/12 |
| 16 compressed | 1600 | 1, 10 ms | 1097.0 → 711.3 | 98.7 → 99.5 | +0.7% | 4/4 |
| 16 compressed | 4096 | 1, 10 ms | 1205.8 → 1144.4 | 108.9 → 110.0 | +1.0% | 4/4 |

Treat these as workload observations. There was no prespecified statistical equivalence test. The first four 1 GiB pairs showed a small slowdown, so we added eight alternating pairs on the same binaries. The replay includes all twelve. The longer compressed case is particularly important because a short benchmark can end before the pool reaches its eventual size.

Each measurement runs the real Vitess S3 AddFile path in a fresh process against the [local throttled TLS receiver](server.go). The [test hook](untouched.go) checks received SHA-256 digests in part order, completion and concurrency. It uses loopback with a shared bandwidth cap and a fixed delay per request. Encoded throughput includes reading, compression if enabled, hashing and finalization. Peak RSS is the Linux client process high-water mark. The receiver does not persist objects. There is no live S3, actual MySQL backup, WAN jitter, induced failure or retry measurement.

Linux x86-64, Go 1.27.5, four shared CPUs, GOMAXPROCS=4. Cycled packed numeric NYC taxi rows as a structured proxy, 100 KiB stripe rotation, 2 MiB buffered writes, 5 MiB parts. Compressed runs use pargzip level 1 with two workers per stripe and 250,000-byte chunks. The [input script](make_input.py) packs the numeric and timestamp columns of the [January 2024 NYC TLC yellow taxi trip records](https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page). The raw data are downloaded separately and checked by SHA-256.

## When the patch costs more

The [isolated benchmark](pool_bench_test.go) reports [allocated bytes per fresh pool](micro.log), separate from process RSS. With one, two and six outstanding 5 MiB parts, the original always allocated about 30 MiB. The candidate allocated about 5, 10 and 30 MiB respectively. At saturation it used one extra allocation and about 112 additional metadata bytes. A warm borrow-and-return pair went from a median 53 ns to 83 ns, with zero allocations for both. The fresh six-borrow timing was also worse in this sample (1.74 to 2.18 ms median, noisy). Allocation timing and GC can affect the critical path even when the concurrency ceiling stays the same.

The internal SDK calls Close after the upload workers finish. The tests also check a Get after Close returns the pool error. The old implementation could wait on a nil channel there. Neither implementation is designed for a concurrent close during an active borrow.

## Audit and reproduction

[Tests](checked.log) cover both SDK versions, targeted race detection, 100 pool-test repetitions and Vitess s3backupstorage. New tests exercise growth, reuse, cancellation, exhaustion, close and concurrent capacity. A prototype queried context.Err early and failed SDK cancellation tests. The final patch preserves the original Done check. The [56 exploratory trials](results.csv) used an [experimental Vitess concurrency flag](controls/vitess.patch) at its default five workers, with [v0.6.8](pinned.csv) and [v0.6.13](current.csv), before the cancellation and close adjustments. They included a 5% median throughput loss in the short four-stripe case. The subsequent [prospective analysis](noninferiority/README.md) uses fresh observations only. The replay uses the corrected patch throughout.

[Lean 4.35.0](Pool.lean) proves the count invariant for arbitrary valid interleavings of reserve, borrow, return and release before close. Allocated part arrays equal the maximum simultaneous borrows so far, at most capacity, with strictly fewer payload bytes if demand stays below capacity. The model assumes paired operations and same-sized returns. It excludes channel metadata, Go implementation semantics, cancellation, scheduling, RSS and performance. [Axiom report](proof.txt).

### Check the results without rebuilding Vitess

Run these commands from this directory. The Python checks use only the standard library. They reproduce the published summaries and check the pairing of the saved observations. The last command independently replays the mathematical model.

```sh
python3 summary.py confirm.csv | diff -u confirmed.csv -
python3 pairs.py | diff -u paired.csv -
python3 summary.py current.csv pinned.csv | diff -u results.csv -
lean Pool.lean
```

### Rebuild and benchmark

The [replay script](replay.sh) uses Linux, Go 1.27.5 with race detector support, Python 3.12 with NumPy 2.6.0 and PyArrow 27.0.0, Git, curl, patch, sha256sum, dependency access and loopback networking. No AWS account is needed. See the [AWS module versions](aws-modules.txt) used for confirmation. Allow space for Go build caches and a second Vitess checkout.

From this directory, run the following with a new absolute output path. The script creates a detached worktree, applies the control flag for the exploratory pass, then overlays pristine Vitess S3 sources for both confirmation binaries. The only difference between the two confirmation builds is the SDK module replacement. Repetitions alternate order. Results appear under the output directory in `lazy/`. Timing and memory use vary with the machine.

```sh
src="$PWD"
work="$(mktemp -d)"
git clone --filter=blob:none https://github.com/vitessio/vitess.git "$work/vitess"
cd "$work/vitess"
git checkout --detach f417c082a765cd6a23df714ae515bb93d16c0afb
bash "$src/replay.sh" "$work/output"
```

### Source and licensing

The [AWS patch](demand.patch) changes the AWS SDK for Go v2 pool and tests. The [control patch](controls/vitess.patch) changes Vitess upload settings and associated tests and documentation. Both contain upstream source context and are provided under the [Apache License 2.0](LICENSE-APACHE) of their respective projects. The repository license covers the independent benchmark and proof.
