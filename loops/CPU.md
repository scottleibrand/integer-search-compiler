# Two automatic CPU schedules

[Generator](schedules.py) · [Example header](example/scan.hpp) · [Arithmetic lemmas](Reciprocal.lean) · [Test driver](test.py)

The emitted CPU scan checks successive blocks of up to 8,192 indices. It emits the full mask and the threshold decision for every input in order, including failures. The input arrays and matching generated tables must remain immutable throughout the call. No change to the input language, binary tables, callback or accelerator kernels is required.

## Arithmetic progressions

For at least 2,048 indices, test every first difference and the direction of every step. This rejects wraparound. An outlier disables sieving for its own block only. Let the affine query on a block have first value c and signed increment d, both reduced modulo q. For each shift s, solve

    d i = s − c  (mod q).

Put g = gcd(d,q). If the difference is indivisible by g there is no hit. Otherwise the hits are one class modulo q/g, found with one inverse per modulus and a multiply per shift. If q/g = 1, OR that bit into a constant mask for the block. This includes repeated indices and strides sharing factors with q. The position buffer occupies 32 KiB. The same bit can be set by several rows and different shifts can coincide. Applying validity only at the end preserves the output mask.

## Irregular batches

For at least 256 indices and 16 rows, the generator considers 32 candidates at a time in four independent vectors. This requires a build targeting AVX-512 IFMA and AVX2. The end of a block, small plans and other architectures retain scalar evaluation. As with the original native build, use the executable only on a compatible CPU.

Split x into high and low parts at b bits. Choose b to minimize the worst-case bound for

    v = scale · low + bias + ((scale · 2^b) mod q) · high.

Enable IFMA only if v < B = 2^52 for every input. Then v is congruent to the original affine query and both multiply-adds fit. The high half of v times floor(B/q) gives the true quotient or one less. Hence the tentative remainder is below 2q < 2^32. Unsigned minimum with the low word after subtracting q gives the exact residue. Byte lookup uses a four-byte gather ending at the desired byte. The first row is handled separately to avoid reading before the first byte.

For a table-free power-of-two suffix the compiler can sometimes use ceil(B/q). It checks the strict inequality

    max(v) q < (q − largest_shift) B

at the smallest modulus in the suffix. Dividing by q shows that all larger moduli also qualify. The error is then too small to round a true hit into the next quotient. Elsewhere an overestimate by one gives a negative remainder whose low 32 bits exceed 2^31, so it cannot pass the power-of-two test. The integer instructions use only the low word for this test. The final mask removes powers outside the specified shifts. If the guard fails the generator retains the floor reduction.

The Lean file checks the reciprocal inequalities and the progression equation given an inverse. Differential tests cover the compiler, range analysis, hardware operations, inverse construction, masks and ordering. For isolation compile with `-DISC_DISABLE_IFMA` or `-DISC_DISABLE_PROGRESSION`.

## Benchmarks

Linux x86-64, AMD EPYC 9V74, GCC 14.2, C++20 with `-O3 -march=native`. Four workers for the production test. One worker for the filter alone. Shared host, no accelerator timings.

Run these commands from the project root.

~~~sh
python3 -B loops/bench.py 3 4 0 512 48 --cpu-only --modes 03 --audit 3
python3 -B loops/bench.py 1 4 47 888 12 --cpu-only --modes 036 --audit 36
python3 -B loops/scan_bench.py
python3 -B standalone.py --cpu-only --lean /path/to/lean
~~~

On [production job 0 of 512](production-ifma.txt) the median of three alternating passes fell from **16.596 s to 10.209 s**, or **1.63×**, versus the original hand-written solver at the same cutoff. All counters and sorted outputs matched. A separate full mask audit passed. This includes CRT work, long-row sieving and exact final checks, excluding the build and common setup. The generated path also avoids a redundant full-mask test at the direct site. This is one shard of one route. No extrapolation to a complete search.

[Filter-only measurements](scan_bench.csv) use 262,144 inputs, 249 prime squares and five rotating rounds after one warm-up. Every packed result was compared with the bundled Group::hits. The scalar column calls the previous generated eval_mask directly. Times in milliseconds exclude input and table construction.

| Input pattern | Hand-written direct filter | Scalar generated | Automatic | Speedup over hand filter |
|---|---:|---:|---:|---:|
| Consecutive | 51.21 | 121.67 | 1.49 | 34.46× |
| Fixed stride through known witness | 59.20 | 368.10 | 2.13 | 27.74× |
| Same indices shuffled | 53.87 | 357.86 | 21.76 | 2.48× |
| Only last index changed | 59.92 | 393.16 | 3.11 | 19.24× |

The stride is 47² × 887². The existing production solver already sieves long arithmetic runs. Its faster approximate long-row prefilter has a different output contract. The large ratios here apply only to computing every exact mask. Use the integrated measurement above for planning route A work.
