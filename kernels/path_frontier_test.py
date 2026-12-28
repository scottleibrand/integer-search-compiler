"""Compare every retained label and witness to stable scalar enumeration."""
import math
import os
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from path_frontier import emit_frontier

source = """
def step(i, a):
    if a[1] == 100:
        return 31 - a[0]
    if a[1] == 101:
        return 1 << i
    return a[0] + a[1]
"""

driver = r"""
#include "frontier.hpp"
#include <iostream>
#include <cassert>
using namespace isc_path;

template<class Error, class F> void rejects(F f) {
    try { f(); } catch (const Error&) { return; }
    throw std::logic_error("missing guard");
}

int main() {
    std::vector<Node> bad{{0,{0}}};
    std::vector<double> r{1};
    rejects<std::invalid_argument>([&]{ solve(bad, r, 1); });
    rejects<std::invalid_argument>([&]{ solve(bad, {}, 1); });
    bad = {{0,{}}};
    r[0] = INFINITY;
    rejects<std::range_error>([&]{ solve(bad, r, 1); });
    bad = {{1,{}}, {UINT32_MAX,{0}}};
    r = {1,1};
    rejects<std::range_error>([&]{ solve(bad, r, 1); });
    uint a[] = {1,101};
    rejects<std::range_error>([&]{ step(32, a); });
    size_t n, k;
    uint cap;
    while (std::cin >> n >> cap) {
        std::vector<Node> g(n);
        std::vector<double> rewards(n);
        for (size_t j=0; j<n; ++j) {
            std::cin >> g[j].cost >> rewards[j] >> k;
            g[j].parents.resize(k);
            for (auto& p : g[j].parents) std::cin >> p;
        }
        for (bool automatic : {true, false}) {
            auto out = solve(g, rewards, cap, automatic);
            std::cout << out.merged << ' ' << out.sorted << '\n';
            for (auto& row : out.rows) {
                std::cout << row.size();
                for (auto& x : row)
                    std::cout << ' ' << x.resource << ' ' << x.score << ' '
                              << (x.parent == root ? 0 : x.parent+1) << ' ' << x.index;
                std::cout << '\n';
            }
        }
    }
}
"""


def expected(nodes, cap):
    rows = []
    for cost, value, parents in nodes:
        candidates = [(0, value, 0, 0)]
        for p in parents:
            for j, (used, score, _, _) in enumerate(rows[p]):
                candidates.append((used, score + value, p+1, j))
        ranked = []
        for used, score, p, j in candidates:
            z = 31-used if cost == 100 else used+cost
            if z <= cap:
                ranked.append((z, score, p, j))
        row = []
        for label in sorted(ranked, key=lambda x: (x[0], -x[1])):
            if not row or label[1] > row[-1][1]:
                row.append(label)
        rows.append(row)
    return rows


def main():
    rng = Random(431)
    # Inversion after transition, many sorted runs, duplicate labels, empty rows.
    cases = [(31, [(2, 2, []), (1, 1, [0]), (100, -1, [1])]),
             (31, [(1, 1, [])]*9 + [(1, 1, list(reversed(range(9))))]),
             (0, [(0, -0.0, []), (0, -0.0, [0]), (1, 7, [])]), (1, [])]
    for _ in range(100):
        nodes = []
        for j in range(rng.randrange(1, 45)):
            parents = rng.sample(range(j), rng.randint(0, min(j, 12)))
            cost = rng.choice([0, 1, 2, 4, 7, 12, 100])
            nodes.append((cost, rng.randint(-3, 6), parents))
        cases.append((rng.randint(1, 31), nodes))
    data = []
    for cap, nodes in cases:
        data.append(f"{len(nodes)} {cap}")
        for c, v, parents in nodes:
            data.append(" ".join(map(str, (c, v, len(parents), *parents))))
    with TemporaryDirectory() as temp:
        d = Path(temp)
        (d/"frontier.hpp").write_text(emit_frontier(source))
        (d/"test.cpp").write_text(driver)
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O2",
                        "test.cpp", "-o", "test"], cwd=d, check=True)
        output = iter(subprocess.check_output([d/"test"], input="\n".join(data)+"\n",
                                              text=True).splitlines())
    for case, (cap, nodes) in enumerate(cases):
        rows = expected(nodes, cap)
        for auto in (True, False):
            merged, sorted_rows = map(int, next(output).split())
            assert merged + sorted_rows == len(nodes)
            if not auto:
                assert merged == 0
            elif case < 2:
                assert sorted_rows == 1
            elif case == 2:
                assert sorted_rows == 0
            for row in rows:
                n, *values = next(output).split()
                assert len(row) == int(n) and len(values) == len(row)*4
                for k, label in enumerate(row):
                    got = tuple(map(float, values[4*k:4*k+4]))
                    assert label == got
                    assert math.copysign(1, label[1]) == math.copysign(1, got[1])
    assert next(output, None) is None
    print("Frontier checks passed on", len(cases), "graphs in both modes")


if __name__ == "__main__":
    main()
