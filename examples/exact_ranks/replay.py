"""Run from the repository root with PYTHONPATH=. and one BLAS thread."""

import ctypes as ct
import json
import os
import platform
import subprocess
from math import comb, isclose
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter_ns as timer

import numpy as np
import scipy
from ranks import distribution, probability, test
from scipy import stats
from scipy.stats import _mannwhitneyu as mwu

from finite.sums import _table


def build(d):
    path = Path(d) / "linear.so"
    cmd = [
        os.environ.get("CXX", "c++"),
        "-O3",
        "-std=c++20",
        "-shared",
        "-fPIC",
        str(Path(__file__).with_name("linear.cpp")),
        "-o",
        str(path),
    ]
    subprocess.run(cmd, check=True)
    fn = ct.CDLL(str(path)).linear
    fn.argtypes = [ct.c_int] * 3 + [ct.POINTER(ct.c_uint64)]
    fn.restype = None
    out = (ct.c_uint64 * 2)()

    def control(m, n, k):
        if not (
            0 < m <= n
            and 0 <= k <= m * n // 2
            and n + m + k < 2**31
            and comb(n + m, m) < 2**127
        ):
            raise ValueError("control out of range")
        fn(m, n, k, out)
        return out[0] + (out[1] << 64)

    return control


def run(m, n, linear, rounds=7):
    rng = np.random.default_rng(19692)
    x, y = (rng.uniform(-1, 1, s) for s in (m, n))
    if (m, n) == (2, 17000):
        x = np.array([-0.0123, -0.1023])
    u, exact = test(x, y)
    k = min(u, m * n - u)
    plan = distribution(m, n)
    expected = linear(m, n, k)
    assert plan.count_le(plan.minimum + k) == expected
    assert float(exact) == min(1, 2 * expected / plan.total)

    def stock():
        # Each run represents a first query of this shape. SciPy caches
        # distribution arrays within a thread, so also measure a repeat.
        return stats.mannwhitneyu(x, y, method="exact")

    class ReplaceSF:
        # Benchmark-only control for SciPy 1.17.0. Restrict this private
        # hook to the scalar untied test data used by this script.
        def set_shapes(self, a, b):
            assert sorted((a, b)) == [m, n]
            self.plan = distribution(a, b)

        def sf(self, U):
            return float(probability(self.plan, int(U), "greater"))

    def cold():
        p = distribution(m, n)
        return probability(p, u)

    def warm():
        return probability(plan, u)

    def generated():
        return test(x, y)

    times = {}

    def timed(name, fn):
        start = timer()
        val = fn()
        times.setdefault(name, []).append(timer() - start)
        return val

    def ref():
        if n <= 17000:
            if hasattr(mwu._mwu_state, "s"):
                del mwu._mwu_state.s
            for name in ("scipy_first", "scipy_repeat"):
                value = timed(name, stock)
                assert value.statistic == u and isclose(
                    value.pvalue, float(exact), rel_tol=5e-11
                )
            saved = mwu._mwu_state.s
            try:
                mwu._mwu_state.s = ReplaceSF()
                _table.cache_clear()
                result = timed("same_scipy_frontend", stock)
                assert result.statistic == u and isclose(
                    result.pvalue, float(exact), rel_tol=5e-11
                )
            finally:
                mwu._mwu_state.s = saved
        assert timed("cpp_prefix", lambda: linear(m, n, k)) == expected

    def new():
        _table.cache_clear()
        assert timed("test_first", generated) == (u, exact)
        assert timed("test_repeat", generated) == (u, exact)
        _table.cache_clear()
        assert timed("compile_query", cold) == exact
        assert timed("reused_query", warm) == exact

    for r in range(rounds):
        for f in (ref, new) if r % 2 else (new, ref):
            f()
    print(
        json.dumps(
            dict(
                m=m,
                n=n,
                U=u,
                p=str(exact),
                ns=times,
                median_us={k: round(median(v) / 1000, 3) for k, v in times.items()},
            )
        ),
        flush=True,
    )


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                python=platform.python_version(),
                numpy=np.__version__,
                scipy=scipy.__version__,
                blas_threads=os.environ.get("OPENBLAS_NUM_THREADS"),
            )
        )
    )
    with TemporaryDirectory() as d:
        linear = build(d)
        for m, n in [
            (2, 17000),
            (5, 5000),
            (8, 2500),
            (5, 100000),
            (8, 100000),
            (5, 1000000),
            (8, 200000),
        ]:
            run(m, n, linear)
