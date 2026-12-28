# Replaying with and without Metal

The same compiler emits the CPU loop in all builds. The host checks whether Metal is usable before offering it as another strategy. Apple builds use Grand Central Dispatch for CPU work, including CPU-only builds. Other platforms use a persistent C++20 thread pool. The compiler retains the CPU residue tables, segmented row loops, bounded history and per-case reuse in both configurations.

From the repository root, run the checks below with Python 3.10+ and a C++20 compiler that supports unsigned 128-bit integers. The first command is sufficient for automatic detection.

~~~sh
python3 -B standalone.py
python3 -B standalone.py --cpu-only
ISC_DISABLE_METAL=1 python3 -B standalone.py
ISC_PORTABLE=1 python3 -B standalone.py
~~~

* `--cpu-only` omits Metal from the build. The default build also omits it if the platform or toolchain lacks the frameworks.
* `ISC_DISABLE_METAL=1` makes device discovery return no device at run time. The family test repeats the audit with this setting on the same binary, checks eligibility of ordinary, segmented and cached CPU paths, and compares one-worker and four-worker outputs with a sorting oracle.
* `ISC_PORTABLE=1` exercises the non-Apple C++ worker pool on a Mac. Use `ISC_WORKERS=4` to cap stream execution on a four-core cloud instance. The separate benchmarks accept their own worker counts.
* `--metal` on the standalone suite requires both GPU scan schedules, the stream GPU path and GPU route audits. Unsupported GPU hardware uses CPU in automatic mode. The [portable scan driver](../../loops/BATCH.md) has its own device selection and tests, separate from the streaming and route engines measured here.

## Six-worker replay on an Apple M1 Pro

All configurations agreed on the 1,978,028 outputs. The 26 battery instances count once, with the full and reduced layouts tested separately. Every build found a maximum lag of 49 and used 50 rows in the reduced run. The table gives median CPU time over nine rotating rounds in milliseconds. Each cell lists the hand-written control followed by the generated CPU loop. The battery control uses the same 50-row layout.

| Workload | [Metal also available](metal.txt) | [Metal hidden](hidden.txt) | [Portable threads](portable.txt) |
|---|---:|---:|---:|
| Retry codes | 0.870 / 0.966 | 1.648 / 1.581 | 1.564 / 1.900 |
| Radar, smaller | 0.728 / 0.665 | 0.971 / 0.891 | 0.735 / 0.684 |
| Radar, larger | 1.940 / 1.791 | 2.285 / 2.055 | 1.697 / 1.436 |
| Timetable, code | 1.125 / 1.104 | 1.952 / 1.870 | 1.138 / 1.075 |
| Timetable, table | 0.762 / 0.739 | 1.222 / 1.346 | 0.763 / 0.757 |
| Battery, reduced | 2.043 / 0.747 | 2.252 / 0.670 | 2.103 / 0.609 |

These are separate runs under varying load. The generated battery loop beat the matched control by 2.73×, 3.36× and 3.45× respectively. The smaller loops sometimes lost to the hand implementation. Compare implementations within a run. The timings exclude source preparation, compilation and validation. The portable run used the Mac CPU and standard threads. Measurements on a Linux host are a separate experiment.

## Data and commands

The bundled [route benchmark](../../loops/reproduce.md) is self-contained. The four application benchmarks also need a public Git checkout containing [the pinned data revision](https://github.com/scottleibrand/squarefree-remainders/tree/5f2c287da05faae72e0ac2b982b825dd97e15c3c). From the compiler root, these commands fetch just that revision into an ignored directory and leave the archived logs intact.

~~~sh
mkdir -p out
git init -q out/data
git -C out/data fetch --depth=1 https://github.com/scottleibrand/squarefree-remainders.git 5f2c287da05faae72e0ac2b982b825dd97e15c3c
python3 -B kernels/run.py --repo out/data --workers 6 --rounds 9 > out/auto.txt
ISC_DISABLE_METAL=1 python3 -B kernels/run.py --repo out/data --workers 6 --rounds 9 > out/hidden.txt
ISC_PORTABLE=1 python3 -B kernels/run.py --repo out/data --workers 6 --rounds 9 > out/portable.txt
python3 -B kernels/compare.py out/auto.txt out/hidden.txt out/portable.txt
python3 -B kernels/stream.py --repo out/data --train 24 --test 24 --seed 997 > out/stream.txt
python3 -B kernels/stream_summary.py out/stream.txt
python3 -B kernels/prices.py --repo out/data
~~~

For comparison with the checked-in measurements, run `python3 -B kernels/compare.py kernels/replays/*.txt`.
