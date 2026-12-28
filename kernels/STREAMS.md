# Timing searches on changing inputs

[Design and commands](FAMILIES.md) · [Replay changing prices](prices.py) · [Replay backend selection](stream.py)

## Sparse updates with the original solver as an independent check

Each of 192 successive edits raised one trip price in one of 26 published Aachen timetable instances. The schedules and successor graphs remained fixed. The original [Python optimizer](https://github.com/scottleibrand/squarefree-remainders/blob/5f2c287da05faae72e0ac2b982b825dd97e15c3c/applications/aachen/tariffs/check.py) recomputed the affected optimum in chronological order. The compiler consumed the complete updated frame in packed reverse order. The edits changed 164 optima. All 4,992 returned values agreed on every pass. The synthetic prices exercise the weighted optimization and carry no claim about feasibility certificates.

| 192-frame process on M1 Pro | Reuse unaffected cases | Recompute all cases | Speedup |
|---|---:|---:|---:|
| [Initial standard streams](prices-iostream.txt) | 774.62 ms | 899.83 ms | 1.16× |
| [Bulk reads and writes](prices.txt) | 38.08 ms | 134.65 ms | 3.54× |

Each row gives medians over ten starts per mode, alternating which mode ran first. Both paths use the same compiled CPU executable, segmented loops, 50-row history, full input and bounds checks. Timings include process launch, reading about 33 MiB of packed frames and returning every answer. The first process after the final build took 288 ms with reuse, versus 186 ms for the following full run. The medians should guide repeated use. The one-time analysis and native build took 2.10 seconds. Preparing the data and computing the Python oracle are outside the timed processes. No tuning frames or GPU setup are needed here.

For a sparse update the runtime compares the words in each case's possible read set. After the first frame only one timetable needs to be solved again. This leaves most CPU workers idle, so the observed benefit is considerably smaller than the reduction in the number of cases solved.

## Can a price change reuse individual rows?

In a [separate experiment](prices-rows.txt), the compiler retained all 350 rows of each timetable and checked which rows could depend on the edit. For each row the bounds analysis collects ranges of input words and earlier rows read on any possible path. The runtime compares the input words, then walks forward, recomputing rows whose inputs or predecessors changed. If the new row equals the saved row in every column, its successors can reuse it.

| Six CPU workers on M1 Pro | History for 26 cases | Rows evaluated | Median process time |
|---|---:|---:|---:|
| Recompute all | 6.25 MiB | 1,747,200 | 121.06 ms |
| Reuse whole cases | 6.25 MiB | 75,950 | **35.13 ms** |
| Reuse cases and rows | 43.77 MiB | 39,154 | 38.78 ms |

These are medians of nine processes per mode with rotating order on the same 192 edited frames. Times include startup, allocation, validation and I/O. Analysis and build took another 2.64 s. All 4,992 answers matched the original Python reference each time. Row reuse saved 48.4% of the row evaluations left after case reuse. Keeping the full history, testing dependencies and comparing rows also add work. The default remains case reuse.

~~~sh
ISC_WORKERS=6 python3 -B kernels/prices.py --repo ../squarefree-remainders --frames 192 --rounds 9 --rows
~~~

For other bounded segmented recurrences, add `--rows` to the [bounded build](FAMILIES.md) and invoke `adaptive rows 0` on a stream of complete frames to test this CPU strategy explicitly. It requires at most 256 MiB of row history. Builds without the flag omit the row metadata. The automatic selector does not choose this experimental strategy. [Incremental sparse elimination](../finite/INCREMENTAL.md) uses a similar comparison for finite search tables in a separate runtime.

## Selecting a backend

For each workload and seed, 24 training frames selected a strategy before any of the next 24 frames were timed. Each held-out answer was compared with a separate checked scalar evaluation of the same program. Each first training frame also has its archived Python reference. The 142,419,888 held-out output comparisons across the three runs include both battery workloads. They measure agreement with the checked evaluator. The independent changing-price test above addresses the possibility of a shared translation error.

The selector chose the lowest held-out median in **19 of 21** comparisons and came within 5% in 20. One small radar run picked the CPU when Metal was 1.16× faster. On one dense battery run, recomputing all cases took 1.3% longer than using the cache. Timings in this table are medians in milliseconds per held-out frame for the selected path. The frames are synthetic changes to real inputs.

| Search | [Seed 598](stream1.txt) | [Seed 820](stream2.txt) | [Seed 997](stream3.txt) |
|---|---:|---:|---:|
| Retry encoder | CPU 0.788 | CPU 0.771 | CPU 0.920 |
| Radar, smaller | CPU 0.529 | Metal 0.553 | Metal 0.652 |
| Radar, larger | Metal 0.838 | Metal 0.872 | Metal 1.039 |
| Timetable, code | Metal 0.503 | Metal 0.521 | Metal 0.722 |
| Timetable, table | Metal 0.529 | Metal 0.414 | Metal 0.504 |
| One timetable repriced | Reuse 0.089 | Reuse 0.090 | Reuse 0.092 |
| All timetables repriced | Split CPU 0.408 | Split CPU 0.448 | Split CPU 0.567 |

Calibration includes a checked run of the original frame, initialization, GPU setup where available and benchmarking. It took 109–444 ms on the M1 Pro, in addition to native compilation. Training compares medians in consecutive blocks of six frames and prefers the simpler approach for improvements below 5%. The first held-out frame starts with an empty case cache. Test timing includes bounds checks, CPU dispatch or Metal transfer, command submission and waiting. It excludes stream I/O, result comparisons and calibration. Short streams can use `run 0` to avoid calibration. These measurements describe this hardware and edit distribution. The experiment covers four algorithms with related variants and repeated seeds.

[Early pilot](trial.txt) used shorter interleaved training. The two first blocked runs preceded the change to bulk stream I/O, which is outside their internal timers. The third run used the final runtime. All three used the same backend selection rule.

## Reproduce

From this directory supply the local [public data checkout](https://github.com/scottleibrand/squarefree-remainders/tree/5f2c287da05faae72e0ac2b982b825dd97e15c3c). Keep Python assertions enabled. These commands use temporary build directories.

~~~sh
python3 -B stream_summary.py
python3 -B prices.py --repo /path/to/squarefree-remainders
python3 -B stream.py --repo /path/to/squarefree-remainders --train 24 --test 24 --seed 997
~~~

Use seeds 598 and 820 for the earlier input sequences. Add `--cpu` to stream.py for a CPU-only comparison. For the isolated suite use `python3 -B ../standalone.py` from here.
