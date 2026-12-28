# Sharing a rank table across sample sizes

[Benchmark](run.py) · [Timings and setup costs](timings.json) · [1,024 exact cutoffs](cutoffs.csv) · [SDK usage](../../SDK.md#sharing-intermediate-results)

Suppose eight observations are compared with a second group whose usable size varies between 17,000 and 18,023. Which Mann–Whitney U scores meet a two-sided 1% threshold? Each sample size has a different distribution. **One table of 36,049 counts answered all 1,024 cutoff searches**. The SDK recognized the common work even though all the requested cutoffs were different.

These are constructed sensitivity calculations around a [previously checked boundary](../exact_ranks/README.md). They assume distinct ranks and exchangeable labels under the null, with twice the inclusive smaller tail. They start from sizes and scores and exclude data handling and ranking. Missing observations can affect exchangeability. No deployment or change in a statistical library is implied.

## What the benchmark measured

Median milliseconds for a complete batch on one Linux x86-64 host. The native library and Lean worker were already built. Each method includes the conversion and table work it needs for that batch, except for the explicitly retained row. The periodic control can reuse its denominator cache.

| Batch | Previous periodic method | Separate native plans | Python sharing one row | Python with row retained | Shared native | Shared Lean worker |
|---|---:|---:|---:|---:|---:|---:|
| 4 counts | 0.207 | 1.87 | 8.89 | 0.007 | 0.281 | — |
| 16 counts | 0.692 | 9.03 | 13.83 | 0.022 | 0.325 | — |
| 128 counts | 5.65 | 65.63 | 15.83 | 0.150 | 0.509 | — |
| 1,024 counts | 40.33 | 559.79 | 17.39 | **0.961** | 2.201 | 30.64 |
| 1,024 cutoff searches | 294.87 | 1,457.11 | 34.36 | 9.887 | **4.591** | 52.01 |

The cutoff sweep was 64× faster than the previous periodic approach, 7.5× faster than Python using the same mathematical shortcut and 2.15× faster than that Python control with its row already available. A retained Python row won for simple point lookups. A cold native build cost 2.02 seconds and a cold five-rule Lean worker cost 7.41 seconds. A single sweep would not repay either build. No comparison with every possible specialized C++ implementation is implied.

The guarded worker also took **19.67 ms versus 317.26 ms** for a mixed batch of 16 counts and cutoffs. This control changes only sharing. Both paths use the same process, one packet and binary search. For 16 unrelated requests the medians were 21.93 and 21.95 ms. Twelve pair counts over the same two 5,000-element lists improved from 82.32 to 70.29 ms by sorting once. A simple Python bisect control took 12.98 ms. Prefer bisect there.

## Why the table works

Let m be the smaller size and n the larger one. Write P(k) for the number of partitions of weight at most k into at most m parts, with P(k) zero below zero. For k ≤ 2n+2 the count for the finite rectangle is

~~~text
C(m,n,k) = P(k) − sum(P(k−n−j) for j = 1,…,m).
~~~

The Gaussian binomial numerator contributes factors 1−x^(n+j). The first product of two distinct shifts appears at (n+1)+(n+2). At that score the formula can undercount by one. The planner keeps the larger size in the key beyond the bound. Lean proves the [identity](../../isc/RankCorrection.lean) from the rank recurrence, [table lookup](../../isc/RankShare.lean) and [first crossing by bisection](../../isc/rules/rank_limit/Rule.lean). This is an application of generating functions. We make no novelty claim.

For each n the budget is floor(binomial(n+8,8)/200). The search stops before 2n+3 and the driver requires an actual crossing. The CSV gives the last significant U and the counts at U and U+1. The existing periodic evaluator checked both sides for every row. Independent coefficient halving also checked 17 sizes. The guarded worker and native path agreed throughout. The separate count benchmark uses floor(33095 n / 17000).

## Reproduce

Run at the project root with CPython 3.12, Lean 4.35.0 and C and C++20 compilers. The driver rewrites both result files. It randomizes method order, discards one warmup, then records seven rounds for counts and five for the full grid of searches. Shared-host timings vary.

~~~sh
python3 -m examples.sharing.run
python3 sharing_test.py
python3 word_test.py
c++ -std=c++20 -O1 -fsanitize=address,undefined -fno-sanitize-recover=all examples/sharing/test_native.cpp -o /tmp/isc-word-sanitize
ASAN_OPTIONS=detect_leaks=0 /tmp/isc-word-sanitize
~~~

The final command checks 126,825 native rank and weighted answers with address and undefined-behavior sanitizers. Leak detection was disabled on this traced host. The [C++ implementation](../../finite/word.cpp) uses unsigned 128-bit arithmetic. Its bridge, memory operations, planner and machine code are tested separately from the Lean model.
