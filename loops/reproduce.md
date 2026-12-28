# Replay guide

Run these commands from `loops/` with Python 3.10+ and a C++20 compiler supporting unsigned 128-bit integers. No external search checkout is needed. The [CPU search](route/low65.cpp) is byte-identical to the archived benchmark input. [bench.py](bench.py) checks its SHA-256, prepares the template and batching hooks in a temporary directory and builds the [integrated driver](route/route.mm). The driver combines the original hand-written search with the [generated filters](bridge.mm) and portable CPU dispatch.

When a Metal device is unavailable, the driver removes GPU-only modes and audits from the requested list. Modes 0, 3 and 6 still run when requested. Use `--cpu-only` to omit Metal at build time. Run the following command for a quick CPU check.

~~~sh
python3 -B bench.py 1 4 47 888 12 --cpu-only --modes 036 --audit 36
~~~

Expect 9,730 tuples, 10,497,042 positions, 107 final checks and one known witness. The larger 0/512 job checks 306,627 tuples and 11,724,521,019 positions. At cutoff 48 it performs 512,619 final checks and finds no matching centers. These jobs are subsets of route A. They do not establish a new record or exhaust the conjecture.

The first five parameters are rounds, CPU worker count, lower prime endpoint (zero selects a hash shard), upper prime endpoint or number of hash shards, and the maximum progression length processed by the direct filter. A zero lower endpoint selects job zero. The main test uses one of the 512 equal hash partitions of route A, the same partition as the hand-written experiment.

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
mkdir -p out
python3 -B test.py
python3 -B bench.py 2 4 47 888 12 --modes 012345678 --audit 12345678 > out/control.txt
python3 -B bench.py 3 10 0 8192 48 --modes 012345678 --audit 345 > out/pilot48.txt
python3 -B bench.py 1 10 0 512 48 --modes 031425 --audit 345 > out/production48.txt
python3 -B bench.py 2 10 0 512 48 --modes 052413 --audit '' > out/repeat48.txt
python3 -B compare.py out/production48.txt out/repeat48.txt
python3 -B compare.py out/pilot48.txt
~~~

The small 47–888 case selects the existing positive control with its own settings. Its input was deliberately chosen for a known hit. The 8,192-way partition is a subset of the 512-way partition. It probes how the backend changes with work size, and is not independent evidence on a different population. Use `python3 -B test.py --cpu-only` for a CPU-only build. Run `python3 -B results.py` to summarize the archived timings.

All execution times measure host and device work together, including tuple selection, CRT setup per tuple, long-row sieving, allocating per-worker batches, synchronization, survivor verification and sorted output. The common sieve construction, Python compilation pass, host compilation, constant table upload and Metal pipeline setup are recorded separately. Metal pipeline caches, other laptop activity, thermal behavior and the order of trials affect the timings. The generated and hand-written implementations run in the same executable. Their startup figures cannot be interpreted as independently measured cold launch costs.
