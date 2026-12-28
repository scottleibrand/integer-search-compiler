# Ordered selection benchmarks

[Command and fixtures](bench.py) · [Recorded output](mac.txt) · [Model and limits](../../selection/README.md)

Run `PYTHONPATH=. python3 -B examples/selection/bench.py` from the repository root. All inputs, including outcomes and publisher IDs, are synthetic. The recorded run used an Apple M1 Pro, arm64 macOS, Apple Clang 21 and Python 3.13.12. Times are medians of 21 runs, three for generic joins and brute replay. Random cases report the median across 50 lists. First use includes 1.11 s for host compilation in Python. Timed comparisons below use the loaded library and include Python model construction for fresh solves.

## Can we honor both ranking rules?

Take eight rows with groups AAABCBCC, scores 90 down to 55 by fives and only index 2 preferred. Require one preferred item by position three and no adjacent repeats. The two-pass ranking used by ReaderQueue build 249 gives **0 3 1 4 2**. The joint solver gives **0 3 2 4 1**, the best of 704 feasible orders checked by enumeration. Both rules hold.

|Rows / slots|Generic finite join|Native selection|Nodes|Optimal weighted utility|
|---|---:|---:|---:|---:|
|8 / 5|52.72 ms|0.0265 ms|18|1215|
|12 / 5|751.92 ms|0.0282 ms|30|1215|
|12 / 6|2,985,984 cells exceeded default budget|0.0307 ms|34|1680|

These compare two explicit formulations of the same hard problem. A dense join over positions is particularly costly. The specialized kernel searches prefixes directly. The app used a greedy ordering, so these speedups apply to the compiler baseline only.

## Quality and cost at larger sizes

On the structured 30/10 and 100/20 fixtures the heuristic took 0.006 and 0.010 ms. Native selection took 0.077 and 0.289 ms. Both optima retained both protected items, eliminated one missed quota and sacrificed ten weighted score units. The heuristic is faster. Joint optimization buys policy compliance.

On 50 more difficult 100/20 lists with eight publishers, 20,000 nodes per solve and the same input seed for both runs, compare the full lexicographic objective with the two-pass order.

|Initial proposal|Better|Equal|Worse|Proved optimal|Median|
|---|---:|---:|---:|---:|---:|
|None|11|14|25|12|2.12 ms|
|Two-pass order|23|27|0|12|2.18 ms|

The proposal provides a feasible floor. Only 12 of 50 searches completed. A higher objective does not imply more saves, and these desktop timings do not measure phone latency.

## Reuse and policy replay

* Removing one item, adding five, rescoring ten and freezing three took 0.162 ms warm versus 0.152 ms cold for the next solve. Both visited 376 nodes. Lowering an unused score after a proven optimum took 0.0175 ms including the update and visited zero nodes.
* An unordered 100/20 graph with 20 independent five-row components took 1.086 ms cold and 0.565 ms after one score edit. The second solve reused 19 component tables and agreed with fresh recomputation.
* Over 20 synthetic training days with 20 items each, an exhaustive 1,001-value policy scan took 181.48 ms. Exact top-five intervals took 4.60 ms (about **39× faster**) and matched the earliest winning parameter 32 and objective 235. The interval method evaluated 335 segments. Applying that fixed choice to the following ten days gave 124 weighted points. The generated labels are for reproducibility, so the result tests search equivalence and speed only.
