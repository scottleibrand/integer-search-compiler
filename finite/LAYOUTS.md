# Reusing compiled layouts and eliminating sparse variables

[96-decision example](../sparse_demo.py) · [Cache](cache.py) · [Schedule generator](sparse.py) · [Native solver](sparse.cpp) · [Replay](../bench_layouts.py) · [Raw timings](layouts-mac.txt)

Run these commands from the repository root in separate Python processes. The second command reuses the first process's compiled library.

~~~sh
python3 -B sparse_demo.py
python3 -B sparse_demo.py
~~~

Or use a named score and predicate in a Python file.

~~~python
from finite import compile_search

def score(x):
    return sum(abs(x[i]-x[i+1]) for i in range(95))

def valid(x):
    return all(x[i] != x[i+1] for i in range(95))

plan = compile_search([range(3)] * 96, score=score, where=valid)
with plan.native() as search:
    print(search.method, search.cache_info)
    answer = search.minimum()
    print(answer.value, answer.count, answer.witness)
    print(search.stats)
    print(search.count())
~~~

The minimum is 95 with 562,949,953,421,312 ties. The first optimal tuple alternates 0 and 1. There are 118,842,243,771,396,506,390,315,925,504 feasible assignments. The 96-coordinate search has 3⁹⁶ possible inputs. Elimination visits 858 joined table cells and the largest join has nine cells. These counts exclude the initial extraction of local tables.

## How a layout is chosen

`plan.native(method='auto', device='auto')` selects a layout once at session creation. The compiler estimates the sum of elimination join sizes before grouping. It favors sparse elimination when that estimate is less than one eighth of the full product, when only the estimated joins fit the cell budget, or when the full shape is wider than the dense engine supports. This is a heuristic. An input with many identical values may favor grouping even on a dense graph.

* `method='sparse'` generates a C++20 elimination schedule for the CPU. It uses independent worker tasks for sufficiently wide output rows. Scores and predicates can use the same [binding and update methods](NATIVE.md) as dense searches.
* `method='dense'` uses the existing [grouped CPU and Metal engine](NATIVE.md). Requiring `device='metal'` selects dense execution and fails if Metal or the required range is unavailable. Explicit sparse plus Metal is unsupported.
* Both methods accept `merge=False` to compare with the same plan without grouping. Both return exact tie counts and the first witness in original Cartesian product order. `search.stats` describes the last query. Sparse statistics report the full scheduled sum of join sizes, the largest join after grouping and the cells actually recomputed.
* `plan.minimum()` and the other original Python methods continue to use [Python or NumPy](README.md). Native compilation requires an explicit call to `plan.native()`.

## How sparse execution works

The Python compiler builds the graph of coordinates that occur together in terms. Each step eliminates the coordinate with the smallest immediate join, breaking ties by neighborhood size and coordinate index. It connects the remaining neighbors and updates their estimated costs. The generated library contains two schedules with fixed input offsets, table dependencies and output scopes. One handles extrema. The other omits scores entirely for feasibility, counts and first witnesses.

In an open session [incremental elimination](INCREMENTAL.md) is on by default for sparse queries. With a compatible prior solve the CPU checks affected equivalence classes, reuses unaffected tables and stops propagating edits at an unchanged output. For a full solve, pass `incremental=False` to a query. [The layout benchmark](../bench_layouts.py) uses this setting to keep the full-solve timings comparable.

On a cold solve the CPU computes equivalence classes from the current local tables. For each setting of a step's remaining neighbors, it tries the classes of the eliminated coordinate. A table entry stores the best cost, its multiplicity and the earliest original rank contributed by the eliminated coordinates. The last step combines scalar factors and disconnected components.

To see why this works, each eliminated coordinate contributes to just one outgoing table. Incoming tables therefore represent disjoint sets of eliminated coordinates once their shared neighbors are fixed. Costs add and independent counts multiply. Tied choices add their counts. A coordinate's contribution to the original rank is its first original domain index times the product of the later domain sizes. These contributions also add on disjoint sets. Keeping the least such rank at every tie preserves the first witness even when the elimination order differs from input order.

Native scores use a conservative signed 64-bit bound. Sparse counts and ranks use enough 64-bit words to hold the full domain product, including the product itself at powers of two. The bound applies to every intermediate because no coordinate is counted twice. The current limits are 512 coordinates, 4,096 terms, a product of at most 4,096 bits, and 256 MiB of message cells per solve. The sum of joins must fit the plan budget and signed 31-bit positive range. The order is chosen before grouping and may miss a cheaper order. Large graph width can still make elimination infeasible. Use the packed Python solver for additive limits and ordered enumeration.

## Process-shared cache

Caching is enabled by default for native finite sessions on macOS and Linux. A hit loads the compiled host library. Each process still extracts and binds its current data, discovers devices and, where eligible, prepares Metal and times the devices. The cache stores layout code. Scores, constraints' numeric values, witnesses, prior answers and device timing decisions stay out of it. A change to the set of retained axes can require a different library.

The key covers generated layout headers, shader text, native source and shared headers, compiler identity, build flags, host and CPU information, and relevant environment settings. The compiler identity uses executable path and file metadata. For a wrapper or external toolchain change outside those inputs, change `ISC_CACHE_TAG` to force a new key.

| Setting | Effect |
|---|---|
| `search.cache_info` | Reports `built`, `hit`, `disabled`, `unavailable` or `toolchain-fallback`, plus the key when available |
| `plan.native(cache=False)` | Builds in a temporary directory and bypasses the cache |
| `plan.native(cache=path)` | Uses a dedicated private directory |
| `ISC_CACHE_DIR` | Overrides the default location. Set to `off` to disable default caching |
| `ISC_CACHE_TAG` | Adds a user-supplied version tag to the key |

Defaults are `~/Library/Caches/integer-search-compiler` on macOS and `$XDG_CACHE_HOME/integer-search-compiler` or `~/.cache/integer-search-compiler` on Linux. Use a trusted local directory owned only by the current user. Shared or symlinked cache roots are rejected. If the default directory cannot be created, the compiler can use a temporary build. A directory lock serializes builds and loads. Entries are staged, checked and published by replacement. A damaged library or missing checksum triggers a rebuild. The checksum detects accidental damage. Anyone able to replace both files could supply executable code, so keep the directory private. The cache retains at most 64 recent libraries during normal operation.

## What changed in elapsed time?

One run on an Apple M1 Pro using Python 3.13.12 and six requested workers. The first answer includes spawning a Python process, importing modules, reading the prepared inputs, extracting tables, opening the session, any device setup and calibration, solving, and returning the answer to the parent. Data checkout and fixture extraction are outside the measurement. Each layout had one cold process with an empty entry and five fresh processes reusing it. Cached times are medians. The last column measures a separate query inside an open session, taking the median of five per-process medians of 31 queries.

| Search | First answer on build | First answer on cache hit | Repeated solve in session |
|---|---:|---:|---:|
| 96 decisions, sparse | 1,819 ms | 160 ms | 0.0431 ms |
| Aachen local rules, sparse | 2,013 ms | 193 ms | 0.0064 ms |
| Larger radar case, dense | 3,131 ms | 330 ms | 0.334 ms |

The sparse chain took 2.55 ms with the Python solver on an already extracted plan. An open native session was about 59× faster per solve. For one small query the Python solver can still finish before the native library loads. For the radar case the selected device varied across processes.

The Aachen test applies the three transfer checks and line shift bounds from the code timetable under both policies. It recovers 3,645 feasible tuples, with the original first witness, from 390,625 candidate tuples. Grouping leaves 2,000 representative tuples with multiplicity. Elimination visits 64 joined cells. Direct enumeration verifies the result. This is the local stage before the additive window filters. The radar minimum was zero with 164,966 ties, matching the independently checked [dense replay](NATIVE.md).

## Replay and limits of verification

~~~sh
python3 -B cache_test.py
python3 -B sparse_test.py
python3 -B bench_layouts.py
# After fetching the pinned research revision as in finite/NATIVE.md
python3 -B bench_layouts.py --repo out/data
~~~

The benchmark uses a temporary cache. [Cache tests](../cache_test.py) include simultaneous builds, changed values, invalidation, damaged files and bypass. [Sparse tests](../sparse_test.py) cover 100 changing tables against exhaustive evaluation, grouped and ungrouped execution, tied and empty results, wide counts and witness ranks, disconnected components, budget failures and parallel joins. [Lean plan checks](../VERIFICATION.md) cover the grouping and elimination rules, the proposed partitions and the instruction schedule.
