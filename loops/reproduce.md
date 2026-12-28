# Replay guide

The standalone CPU and Metal checks run with the files in this repository. The historical timings below used a separate hand-written search harness. Replaying them also requires the original `low65.cpp` and `route.mm`, which are outside this release. If you have those sources, set `ROUTE_DIR` to their directory before running the benchmark commands. The recorded logs can be analyzed directly with `python3 -B results.py`.

The comparison uses the original ten-worker dispatcher in `route.mm`. The first five parameters are rounds, CPU worker count, lower prime endpoint (zero selects a hash shard), upper prime endpoint or number of hash shards, and the maximum progression length processed by the direct filter. A zero lower endpoint selects job zero. The main test uses one of the 512 equal hash partitions of route A, the same partition as the hand-written experiment.

| Mode | Processing |
|---|---|
| 0 | Hand-written CPU baseline |
| 1 | Hand-written Metal with one thread per candidate |
| 2 | Hand-written Metal with a SIMD group per candidate |
| 3 | Generated CPU filter at both sites |
| 4 | Generated Metal with one thread per candidate at both sites |
| 5 | Generated Metal with a SIMD group per candidate at both sites |
| 6–8 | Generated versions 3–5 restricted to the direct site |

The harness starts with mode 0 to obtain exact reference counters and sorted result rows. It rotates the order of the listed modes after each round. The second full command changes the order so the generated kernels precede the corresponding hand-written Metal kernels on the first repeat. Audit passes rerun designated modes with every generated candidate checked against the original CPU mask and threshold. Timings exclude these audit passes. Every timed run still checks all counters and final results against mode 0. At the higher cutoff intermediate counts differ from the historical run at cutoff 12. The archive check therefore uses tuple counts, position counts, row checksum and final answers across cutoffs.

~~~sh
python3 -B test.py --metal
python3 -B bench.py --route "$ROUTE_DIR" 2 4 47 888 12 --modes 012345678 --audit 12345678 > control.txt
python3 -B bench.py --route "$ROUTE_DIR" 3 10 0 8192 48 --modes 012345678 --audit 345 > pilot48.txt
python3 -B bench.py --route "$ROUTE_DIR" 1 10 0 512 48 --modes 031425 --audit 345 > production48.txt
python3 -B bench.py --route "$ROUTE_DIR" 2 10 0 512 48 --modes 052413 --audit '' > repeat48.txt
python3 -B compare.py production48.txt repeat48.txt
python3 -B compare.py pilot48.txt
~~~

The small 47–888 case selects the existing positive control with its own settings. Its input was deliberately chosen for a known hit. The 8,192-way partition is a subset of the 512-way partition. It probes how the backend changes with work size, and is not independent evidence on a different population. For CPU-only correctness checks use `python3 -B test.py`. To keep local results from overwriting the recorded evidence, redirect logs to a separate scratch directory or use a fresh checkout.

All execution times measure host and device work together, including tuple selection, CRT setup per tuple, long-row sieving, allocating per-worker batches, synchronization, survivor verification and sorted output. The common sieve construction, Python compilation pass, host compilation, constant table upload and Metal pipeline setup are recorded separately. Metal pipeline caches, other laptop activity, thermal behavior and the order of trials affect the timings. The generated and hand-written implementations run in the same executable. Their startup figures cannot be interpreted as independently measured cold launch costs.
