# Compiling finite searches and staged recurrences

[Bounded input families and streaming](FAMILIES.md) · [Measurements](RESULTS.md) · [Four example functions](jobs.py) · [Compiler](compiler.py) · [CPU optimization](segments.py) · [Benchmark runner](runner.mm)

[Resource-constrained paths on a sparse DAG](FRONTIER.md) · [Ordered-run benchmark](frontier_bench.py)

The common question is which work can be shared across inputs or across successive decisions. The [prime-power scan](../loops/README.md) can cache divisibility by residue. Three other searches can assign one independent case to each worker. The battery optimizer shares a table of previous decisions across many possible charge levels. The same Python frontend in this folder handles both independent cases and tables. A [single command](../emit.py) also routes bounded generator loops to the earlier divisibility compiler.

Here is a minimal staged example. Each step offers the larger of waiting and taking a reward at the cost of one unit of capacity.

~~~python
def choose(i, a, t, c, prior):
    if t == 0:
        return 0
    wait = prior(t-1, c)
    if c < 1:
        return wait
    return max(wait, prior(t-1, c-1) + a[i*10+t-1])
~~~

With 100 independent lists of ten rewards, supply 1,000 unsigned words, 11 steps, width 6 and depth 2. The result for each list is the cell at step 10, capacity 5. An independent map instead takes just `(i, a)` and returns one word per case.

## Try it

Use Python 3.10+ with assertions enabled and a C++20 compiler. From this directory, choose a spare output directory. The command overwrites its own generated filenames.

~~~sh
python3 -B test.py
python3 -B ../emit.py jobs.py out/triangle --function triangle --cases 864000 --words 10405
python3 -B ../emit.py jobs.py out/charge --function charge --cases 26 --words 45397 --steps 350 --width 1261 --depth 50
python3 -B ../emit.py ../loops/search.py out/scan
python3 -B compare.py
~~~

For the full replay use a C++20 compiler and a local Git clone of [squarefree-remainders](https://github.com/scottleibrand/squarefree-remainders/tree/5f2c287da05faae72e0ac2b982b825dd97e15c3c) containing that revision. The benchmark runs trusted Python from the pinned commit, compiles in a temporary directory and removes intermediates on exit.

~~~sh
python3 -B run.py --repo /path/to/squarefree-remainders --rounds 36 > replay.txt
python3 -B compare.py replay.txt
~~~

CPU comparisons work without a GPU. The runner includes Metal automatically when supported and prints n/a for unavailable timings. Use `--cpu-only` for an explicit CPU build. See [the backend replay](replays/README.md).

Append `--only charge` to the benchmark command for the full and reduced table comparisons alone. To add a new job, supply its loop, input packing and a reference answer for each case. Standalone emission needs only the loop and dimensions. The benchmark also needs a matching C++ control in [baselines.hpp](baselines.hpp).

## What runs where

* Inputs are manually packed immutable unsigned 32-bit words. [fixtures.py](fixtures.py) contains the problem-specific transformations. The compiler parses a selected function without running its source. It accepts unsigned integer arithmetic, comparisons, bit operations, min/max, conditionals, early returns, bounded range loops and fixed local arrays of up to 128 words. Each result must fit in a word, including intermediate values. Unsupported syntax is rejected. This is a trusted restricted language.
* In the original single-input benchmark a checked serial CPU pass runs every case with the same inputs before using faster code. It checks bounds, arithmetic, shifts, division and earlier-row reads. The full table pass measures the largest row lag L. The runner builds a second program using L+1 rows and checks again. At step t, every read is from t−L through t−1. None of their slots modulo L+1 can equal the destination slot. This proves the storage rule given the lag bound. Changed inputs need fresh checks.
* The CPU generator splits a row at changes in a column threshold or saturation of a shifted read. Within each interval, each input pointer advances by one or stays fixed. This makes vectorization easier. The optimization accepts immutable scalar assignments, early returns and up to three earlier-row reads per path. Other accepted recurrences use the plain cell loop.
* Metal maps use one thread per case. Recurrences use one threadgroup per case, with a device-memory barrier after every row. The host must dispatch exactly the declared number of cases. The C++ header expects the types and includes in [runner.mm](runner.mm). Both targets require separate input, scratch and result storage.
* [test.py](test.py) also uses an unrelated minimization recurrence with a halved predecessor index, varying cutoffs and saturated addresses. It compares the original Python with checked, scalar and segmented C++ for every full and retained cell. It tests rejected programs, runtime guards, fallback and byte-for-byte emission of the earlier scan sources. The Mac trials test Metal separately on all four real workloads.

The automatic pieces start after expressing the search in this restricted form. Reading a whole project, choosing a packing, deriving a useful state description from arbitrary integer code and automatically choosing a device remain outside this prototype.
