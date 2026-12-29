# Route A on Apple Silicon

[Compiler revision 28dad58](https://github.com/scottleibrand/integer-search-compiler/tree/28dad58ef49753f36b99881e90d928edb820aa83) · [Earlier Mac comparison](../RESULTS.md) · [Linux CPU schedules](../CPU.md) · [Replay guide](../reproduce.md)

On an M1 Pro with ten CPU workers, the generated Metal implementation of the full benchmark took **10.0 seconds**. That is about 1.61× as fast as the generated CPU implementation on this shard. The two GPU schedules were effectively tied. The spread between runs was larger than the difference from hand-written Metal.

## End-to-end reference

[Job 0 of 512](reference.txt), cutoff 48, elapsed seconds with rotating order. Timings include enumeration, filtering, host and device synchronization, exact finalist checks and merging. Setup, compilation and separate mask audits are excluded. This was a shared laptop running macOS 26.7.5, Apple Clang 21.0.0 and Python 3.13.12.

| Implementation | Pass 1 | Pass 2 | Pass 3 | Median |
|---|---:|---:|---:|---:|
| Hand CPU | 24.782 | 16.485 | 18.119 | 18.119 |
| Generated CPU | 20.860 | 14.707 | 16.121 | 16.121 |
| Hand Metal, one thread per candidate | 10.429 | 9.658 | 12.141 | 10.429 |
| Generated Metal, one thread per candidate | 9.999 | 8.226 | 10.012 | 9.999 |
| Generated Metal, cooperative | 9.993 | 9.076 | 11.296 | 9.993 |

All five implementations agreed on all counters and sorted outputs in each round. The archived shard contains 11,724,521,019 progression positions, 165,179,413 direct candidates, 512,619 final checks and zero witnesses. Full audits compared each generated mask and decision to the hand CPU reference. The [positive control](checks.txt) recovered one known witness in all nine modes, then again in the three CPU modes with Metal disabled. The same log records seven independent Python comparisons of 1,031 inputs per backend and twelve rejected specifications or domains.

## Where the CPU improvement applies

[Filter alone](filter.csv), 262,144 indices, 249 prime squares, five rotating rounds after warm-up. Median milliseconds for every exact mask and decision follow.

| Input pattern | Hand filter | Scalar generated | Automatic CPU |
|---|---:|---:|---:|
| Consecutive | 79.114 | 57.927 | 1.026 |
| Fixed stride 47² × 887² | 85.351 | 64.267 | 1.449 |
| Same indices shuffled | 85.968 | 64.634 | 63.816 |
| Last index off by one | 85.149 | 64.523 | 3.451 |

The automatic CPU scan recognizes progressions within independent blocks. One outlier costs one block. Shuffling all the indices loses the progression speedup. The integrated host already sieves long rows before reaching the exact scan, so the 58.9× ratio against the hand filter on fixed-stride inputs applies only to the isolated filter. The AVX-512 path is unavailable on this machine.

## Reproduce

From the pinned compiler root on a Metal Mac, run the following.

~~~sh
python3 -B loops/test.py --metal
python3 -B loops/bench.py 1 10 47 888 12 --modes 012345678 --audit 12345678
ISC_DISABLE_METAL=1 python3 -B loops/bench.py 1 10 47 888 12 --modes 012345678 --audit 12345678
python3 -B loops/scan_bench.py
python3 -B loops/bench.py 3 10 0 512 48 --modes 01345 --audit 345
~~~

The recorded runs used a dedicated developer directory for generated files. The commands here use the same generator, flags and runners with automatically managed output paths.

## Sharing the low 24 bits

[Packed arithmetic and proofs](https://github.com/scottleibrand/integer-search-compiler/commit/9ba2891) · [Independent loop schedule](https://github.com/scottleibrand/integer-search-compiler/commit/a74d5ca) · [Final checks](packed-checks.txt)

For the query 2x + 1, compute 2 times the low 24 bits of x plus 1 once per candidate. Each modulus then needs only five more byte products. For general affine queries the compiler checks the largest possible packed sum against the unsigned 32-bit limit at every modulus. If a single row could overflow, the entire plan uses eight reduced byte weights. The [Lean model](../Scan.lean) checks the decomposition, modular identity and bound. Generated certificates check the bound for every packed row. The compiler, Metal toolchain and hardware scheduling are outside that proof.

In a [paired full-shard comparison](paired-prefix.txt), the original and packed per-candidate Metal shaders ran within the same experimental host with the same single-batch synchronization. Each round rotated execution order. Elapsed seconds follow.

| Shader | Mode in this experiment | Round 1 | Round 2 | Round 3 | Median |
|---|---:|---:|---:|---:|---:|
| Original eight bytes | 4 | 8.646 | 8.092 | 10.974 | 8.646 |
| Shared prefix | 5 | 7.638 | 6.860 | 8.781 | 7.638 |

The packed shader took 11.7% less time by the ratio of medians. This comparison isolates packing before the scheduling change. The experimental harness uses different mode numbers from bench.py. Mode 0 is hand CPU, 1 hand Metal, 6 packed with a guarded rounded-up reciprocal, 7 original with alternating buffers and 9 packed with both experiments. Among the generated alternatives, only packing gave a consistent advantage over the original in all three rounds. All counters and final outputs matched. The extra mask audits here cover modes 6 and 9.

## GPU scheduling

[Device timestamps](device.csv) isolate the first 262,144 candidates from a single-worker run of job 0 of 8,192. For each shader the host checked every packed mask and threshold decision against the original CPU filter. All gave 23,859 passing inputs. Median GPU command times over 12 measured trials after two warmups follow, in milliseconds. They exclude host work and dispatch latency.

| Shader | CSV variant | One thread per candidate | Cooperative |
|---|---:|---:|---:|
| Original | 0 | 3.528 | 3.822 |
| Packed | 1 | 2.718 | 3.565 |
| Packed, unroll 4 | 7 | 1.346 | 3.663 |
| Packed, unroll 8 | 8 | 1.315 | 4.444 |
| Packed, unroll 16 | 9 | 1.607 | 4.474 |
| Packed, unroll 32 | 10 | 1.787 | 4.445 |

Schedule 0 assigns one thread per candidate. Schedule 1 shares a candidate across a SIMD group. Variant 6 unrolls the original loop by eight. Variants 2, 3, 4, 5 and 11 use the experimental rounded-up reciprocal with no hint, then factors 2, 4, 8 and 16 respectively.

The compiler requests eight-way unrolling only for independent loops with at least 32 rows. The 32-row cutoff is a heuristic to keep small loops simple. The final combination uses the first schedule from variant 8 and the second from variant 1. The 2.68× device ratio applies to the filter alone. Production runtime also includes enumeration, long-row sieving and finalist checks.

## Final integrated check

Both [full mask audits](final-route.txt) passed on job 0 of 512, including all final counters and the archived result. All nine input families agreed with Python. The known witness passed using Metal, a runtime CPU fallback and a CPU-only build. The emitted CPU, portable kernel, binary tables and host files matched 28dad58 byte for byte on both plans.

The final run had substantial competing load. The unchanged CPU control varied from 19.8 to 54.1 seconds. The final independent GPU search had a 13.09 s median versus 11.48 s for hand-written Metal and 11.95 s for the cooperative path. These results do not establish an end-to-end win over hand-written Metal. Run the following on an idle Mac to repeat the final comparison.

~~~sh
python3 -B loops/bench.py 3 10 0 512 48 --modes 0145 --audit 45
~~~

## Does unrolling improve the whole search?

The [three-round replay](recheck.txt) on 82e785e gave medians of 20.545 s for hand CPU, 12.524 s for hand Metal, 13.010 s for generated independent Metal and 14.814 s for generated cooperative Metal. Both full mask audits passed. This used the ordinary 0/512 job under concurrent laptop load.

The [six-order experiment](recheck-paired.txt) compared the hand-written path (H), the packed independent shader with just its two unroll hints removed (P) and the shipping independent shader (U). The [driver](paired.py) uses a single host, a common CPU reference and every possible order once. It checks all counters and sorted outputs each time and audits masks separately for all three. Removing the hints leaves compiler optimization enabled.

| Implementation | Median seconds | Total seconds over six passes |
|---|---:|---:|
| Hand-written H | 10.773 | 64.992 |
| Packed without hints P | 9.446 | 59.715 |
| Packed with hints U | 10.294 | 63.355 |

U won three of six against H and two of six against P. It took 6.1% more time in total than P. The faster isolated kernel did not yield a consistent wall-clock advantage. These measurements cover one shard on a busy M1 Pro. They do not establish a preferred schedule across devices or a change in search coverage.

From the repository root, pass a new output directory on a Metal Mac.

~~~sh
python3 -B loops/bench.py 3 10 0 512 48 --modes 0145 --audit 45
python3 -B loops/apple/paired.py "$HOME/Library/Developer/IntegerSearchCompiler/paired-run"
~~~
