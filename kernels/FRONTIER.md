# Sparse path pricing on a CPU

Use this backend when the state at each vertex of a directed acyclic graph
is a list of resource/reward tradeoffs. A dense battery grid would allocate
space even for levels that no path reaches. The sparse recurrence only
passes on the undominated labels. It retains parent pointers for witnesses.

Run these commands from the repository root.

~~~sh
PYTHONPATH=kernels python3 -B - <<'PY' > frontier.hpp
from path_frontier import emit_frontier
print(emit_frontier("""
def step(i, a):
    return a[0] + a[1]
"""))
PY
python3 -B kernels/path_frontier_test.py
python3 -B kernels/frontier_bench.py
~~~

The header is self-contained C++20. For example, the best path ending at
vertex 2 below is 1 → 2, using 5 units for a reward of 13.

~~~cpp
#include "frontier.hpp"
#include <cassert>
int main() {
    std::vector<isc_path::Node> graph{{4,{}}, {2,{}}, {3,{0,1}}};
    std::vector<double> rewards{7,5,8};
    auto result = isc_path::solve(graph, rewards, 5);
    auto label = result.rows[2].back();
    assert(label.resource == 5 && label.score == 13 && label.parent == 1);
}
~~~

## Contract and optimization

* The caller selects this recurrence explicitly. The compiler parses the
  restricted integer function without executing it. Its arguments are the
  zero-based node index and two unsigned words holding the previous
  resource and current node cost. All integer operations use the existing
  checked frontend. Rewards are finite doubles, added in path order.
  Build without unsafe floating-point optimizations.
* Supply nodes in topological order. Each node considers a singleton at
  resource zero before extending each retained label of each parent in
  input order. Discard results above the cap. For each attained resource
  keep the first maximum and then only strictly increasing scores in
  ascending resource order. A row can be empty. Otherwise its last label
  is best. Trace each label back via rows[parent][index] until parent
  equals isc_path::root.
* The backend checks the **actual transformed resources** of each run.
  With up to eight nonempty ordered runs, including the singleton, it
  merges by least resource, breaking ties by run order. Other rows use a
  stable sort. Pass false as the fourth argument to force stable sort.
  The cutoff limits linear scans of run heads. Inspect result.merged and
  result.sorted to see which path ran. No assumption about a particular
  battery model or graph degree is needed for this optimization.
* For a global optimum over paths, less resource at equal or better score
  must remain at least as good under every continuation. Nondecreasing
  transitions and additive node rewards have this property. For other
  transitions the fallback preserves the stated row recurrence only.
  It cannot recover paths discarded at earlier nodes. Callers must also
  bound resource additions before the cap test, and ensure exact reward
  representation if using the output for an integer certificate.
* Memory is proportional to retained labels plus the largest candidate
  row, with no polynomial bound on the number of labels. The backend
  uses one CPU thread. Existing dense CPU and Metal dispatch is unchanged.

## Benchmark

[The replay](frontier_bench.py) builds a deterministic 512-node graph with
one- and three-step edges, integer rewards and capacity 4,096. It compares
every retained resource, score, predecessor and predecessor index across
the two generated strategies. One warm-up pair precedes nine alternating
timed pairs. Timings include allocation and solving and exclude compilation,
comparison and graph construction.

On Linux x86-64 (AMD EPYC 9V74, GCC 14.2, C++20 -O3, shared host), the
298,585 labels matched. All 512 rows used the merge. The first run gave
16.64 ms versus 12.79 ms median, a **1.30×** speedup against the same
native recurrence with stable sort forced. This measures only run detection
and merging. Small rows, disordered runs or dense graphs may see no gain.
