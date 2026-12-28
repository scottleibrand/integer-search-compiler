"""Exercise ASV's comparison table with constructed timing result sets."""

from tempfile import TemporaryDirectory
from types import SimpleNamespace

from asv import __version__, _stats
from asv.benchmarks import Benchmarks
from asv.commands.compare import Compare
from asv_runner.statistics import compute_stats
from ranks import two_sided


def result(samples):
    value, stats = compute_stats(samples, number=1)
    return [("time_x", [], [value], [stats], [samples], "v1", "host", "env")]


def run():
    with TemporaryDirectory() as tmp:
        conf = SimpleNamespace(benchmark_dir=tmp, results_dir=tmp)
        Benchmarks(conf, [{"name": "time_x", "params": [], "unit": "seconds"}]).save()
        print("ASV", __version__)
        a = [0.98, 1.0, 1.02]
        for n in (20, 21, 100):
            b = [2 + j / 100 for j in range(n)]
            u, p = _stats.mann_whitney_u(a, b)
            assert u == 0
            exact = two_sided(len(a), n, u)
            print(f"n={n}, automatic p={p:.9g}, exact p={exact}")
            flags = Compare.print_table(
                conf,
                "before",
                "after",
                factor=2,
                split=False,
                resultset_1=result(a),
                resultset_2=result(b),
            )
            print(f"worsened={flags[0]}, improved={flags[1]}")
            assert flags == (n == 20, False)
            assert exact < 0.002


if __name__ == "__main__":
    run()
