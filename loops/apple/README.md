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
