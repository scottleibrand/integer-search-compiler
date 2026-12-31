"""Independent check via SciPy's paired t test and exact binomial CDF.

Usage: python3 crosscheck.py fresh.csv summary.csv
"""
import csv
import math
from pathlib import Path
import sys

import numpy as np
from scipy import stats


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    with Path(path).open(newline="") as src:
        return list(csv.DictReader(src))


def check(data, report):
    require(len(data) == 188 and len(report) == 5, "unexpected size")
    expected = {"1600": 24, "4096": 12, "1024": 24, "512": 10, "256": 24}
    require([r["input_mib"] for r in report] == list(expected), "wrong cases")
    for case in report:
        size = case["input_mib"]
        n = expected[size]
        runs = [row for row in data if row["input_mib"] == size]
        require(len(runs) == n * 2, "wrong pair count")
        ids = sorted(set(int(r["pair"]) for r in runs))
        require(len(ids) == n, "duplicate pair")
        indexes = {(int(r["pair"]), r["variant"]): r for r in runs}
        def measurements(v, key):
            return np.array([float(indexes[i, v][key]) for i in ids])
        def speed(v):
            return measurements(v, "encoded") / measurements(v, "micros")
        old, new = speed("unchanged"), speed("final")
        delta = stats.ttest_rel(np.log(new), np.log(old), alternative="greater")
        bound = np.exp(delta.confidence_interval(confidence_level=.95).low)
        test = stats.ttest_rel(np.log(new), np.log(.97 * old), alternative="greater")
        require((test.pvalue < .05) == (case["pass_3pct"] == "True"), "decision mismatch")
        require(math.isclose(bound, float(case["lower95"]), abs_tol=1e-9), "CI mismatch")
        require(math.isclose(stats.gmean(new/old), float(case["geometric_ratio"]),
                             abs_tol=1e-9), "geometric mean mismatch")
        k = int(case["median_order_statistic"])
        require(stats.binom.cdf(k - 1, n, .5) <= .05 < stats.binom.cdf(k, n, .5),
                "wrong sign cutoff")
        require(math.isclose(sorted(new/old)[k-1], float(case["median_lower"]),
                             abs_tol=1e-9), "wrong sign limit")
        rss = 1 - measurements("final", "peak_rss") / measurements("unchanged", "peak_rss")
        require(math.isclose(np.median(rss), float(case["median_paired_rss_reduction"]),
                             abs_tol=1e-9), "wrong memory estimate")
        require(np.sum(rss > 0) == int(case["lower_rss_pairs"]), "wrong memory count")
        print(f"{size} MiB, n={n}, paired lower limit {bound:.6f}, one-sided p={test.pvalue:.6g}")


if __name__ == "__main__":
    check(read(sys.argv[1]), read(sys.argv[2]))
