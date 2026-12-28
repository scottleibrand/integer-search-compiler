"""Microbenchmark ordered-run selection against native stable sort."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from path_frontier import emit_frontier

step = """
def consume(i, a):
    return a[0] + a[1]
"""

bench = r"""
#include "frontier.hpp"
#include <chrono>
#include <iostream>
#include <random>
using namespace isc_path;

int main() {
    // Two incoming edges, a choice of starting point, small integral costs.
    std::mt19937 rng(4321);
    std::vector<Node> graph(512);
    std::vector<double> rewards;
    for (size_t i=0; i<graph.size(); ++i) {
        graph[i].cost = 10 + rng()%101;
        if (i >= 1) graph[i].parents.push_back(i-1);
        if (i >= 3) graph[i].parents.push_back(i-3);
        rewards.push_back(1 + rng()%127);
    }
    using clock = std::chrono::steady_clock;
    auto run = [&](bool merge, double& ms) {
        auto start = clock::now();
        auto result = solve(graph, rewards, 4096, merge);
        ms = std::chrono::duration<double,std::milli>(clock::now()-start).count();
        return result;
    };
    std::vector<double> sort_ms, auto_ms;
    for (int i=0; i<10; ++i) {
        double a, b;
        Result x, y;
        if (i%2) { x=run(false,a); y=run(true,b); }
        else { y=run(true,b); x=run(false,a); }
        size_t count=0;
        for (size_t j=0; j<graph.size(); ++j) {
            if (x.rows[j].size()!=y.rows[j].size()) return 1;
            count+=x.rows[j].size();
            for (size_t k=0; k<x.rows[j].size(); ++k) {
                auto s=x.rows[j][k], m=y.rows[j][k];
                if (s.resource!=m.resource || s.score!=m.score ||
                    s.parent!=m.parent || s.index!=m.index) return 2;
            }
        }
        if (!i) {
            std::cout << "labels " << count << " merged " << y.merged
                      << " sorted " << y.sorted << '\n';
        } else {
            sort_ms.push_back(a);
            auto_ms.push_back(b);
            std::cout << "sort/auto ms " << a << ' ' << b << '\n';
        }
    }
    std::sort(sort_ms.begin(),sort_ms.end());
    std::sort(auto_ms.begin(),auto_ms.end());
    std::cout << "median ms " << sort_ms[4] << ' ' << auto_ms[4]
              << " speedup " << sort_ms[4]/auto_ms[4] << "x\n";
}
"""


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        d = Path(temp)
        (d/"frontier.hpp").write_text(emit_frontier(step))
        (d/"bench.cpp").write_text(bench)
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                        "bench.cpp", "-o", "bench"], cwd=d, check=True)
        subprocess.run([d/"bench"], check=True)
