"""Check the entire fixed schedule, then summarize one paired log ratio per pair."""
import csv
import math
import statistics as stats
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from run import CASES, schedule

# 95th percentile, Student t, keyed by degrees of freedom.
T95 = {9: 1.833112932656237, 11: 1.795884818704043, 23: 1.713871527747048}
MARGIN = 0.97


def validate(rows):
    results = defaultdict(list)
    for row, expected in zip(rows, schedule(), strict=True):
        pair = int(row["pair"])
        size = int(row["input_mib"])
        if row["compressed"] not in ("true", "false"):
            raise ValueError("invalid compression field")
        actual = (pair, row["variant"], int(row["stripes"]), row["compressed"] == "true",
                  size, int(row["mbps"]), int(row["ms"]))
        if actual != expected:
            raise ValueError(f"expected {expected}, found {actual}")
        if row["concurrency"] != "5" or not 1 <= int(row["peak_per_file"]) <= 5:
            raise ValueError(f"unexpected concurrency in pair {pair}")
        if any(int(row[f]) <= 0 for f in ("encoded", "parts", "micros", "peak_rss")):
            raise ValueError(f"invalid measurement in pair {pair}")
        if row["compressed"] == "false" and int(row["encoded"]) != size * 2**20:
            raise ValueError(f"wrong byte count in pair {pair}")
        results[pair].append(row)
    groups = defaultdict(list)
    for pair, (first, second) in results.items():
        old, new = (first, second) if first["variant"] == "unchanged" else (second, first)
        if any(old[k] != new[k] for k in ("encoded", "parts")):
            raise ValueError(f"unequal work in pair {pair}")
        groups[int(old["input_mib"])].append((
            int(old["micros"]) / int(new["micros"]),
            int(old["peak_rss"]) / 2**20, int(new["peak_rss"]) / 2**20, first is new))
    return groups


def lower_median(values):
    # X_(k) is a lower limit if P[Bin(n, 1/2) < k] <= 0.05.
    # tail includes masses starting at zero. Use integer comparisons at the cutoff.
    n, tail = len(values), 0
    for j in range(n + 1):
        if 20 * (tail + math.comb(n, j)) > 2**n:
            if j == 0:
                raise ValueError("sample too small for a finite median limit")
            return sorted(values)[j - 1], j, 1 - tail / 2**n
        tail += math.comb(n, j)


def summarize(size, group):
    ratios, old, new, new_first = zip(*group)
    logs = list(map(math.log, ratios))
    n = len(group)
    center = stats.mean(logs)
    lo = math.exp(center - T95[n - 1] * stats.stdev(logs) / math.sqrt(n))
    medlo, k, coverage = lower_median(ratios)
    savings = [1 - b/a for a, b in zip(old, new)]
    def by_order(order):
        return math.exp(stats.mean(x for x, flag in zip(logs, new_first) if flag == order))
    return dict(input_mib=size, pairs=n, geometric_ratio=math.exp(center),
                lower95=lo, pass_3pct=lo > MARGIN,
                median_ratio=stats.median(ratios), median_lower=medlo,
                median_order_statistic=k, median_coverage=coverage,
                lowest_ratio=min(ratios), highest_ratio=max(ratios),
                old_first_ratio=by_order(False), new_first_ratio=by_order(True),
                baseline_median_mib=stats.median(old), patched_median_mib=stats.median(new),
                median_paired_rss_reduction=stats.median(savings),
                min_rss_reduction=min(savings), max_rss_reduction=max(savings),
                lower_rss_pairs=sum(x > 0 for x in savings))


def analyze(rows):
    groups = validate(rows)
    return [summarize(size, groups[size]) for _, _, size, *_ in CASES]


if __name__ == "__main__":
    with Path(sys.argv[1]).open(newline="") as src:
        report = analyze(csv.DictReader(src))
    writer = csv.DictWriter(sys.stdout, fieldnames=report[0], lineterminator="\n")
    writer.writeheader()
    for result in report:
        writer.writerow({key: f"{value:.9f}" if isinstance(value, float) else value
                         for key, value in result.items()})
    print("Primary case:", report[0]["pass_3pct"],
          "All five cases:", all(r["pass_3pct"] for r in report), file=sys.stderr)
