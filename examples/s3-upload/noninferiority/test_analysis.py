"""Known controls for the statistics and the fixed-schedule data checks."""
import copy
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from order_check import upper_tail
import unittest
from analyze import analyze, lower_median, schedule


def constant_rows(millionths):
    return [dict(pair=str(k), variant=v, stripes=str(n), compressed=str(bool(z)).lower(),
                 input_mib=str(size), mbps=str(rate), ms=str(delay), concurrency="5",
                 peak_per_file="4", encoded=str(size << 20), parts="12",
                 micros=str(millionths if v == "unchanged" else 1000000),
                 peak_rss=str(100 if v == "unchanged" else 75))
            for k, v, n, z, size, rate, delay in schedule()]


class TestAnalysis(unittest.TestCase):
    def test_direction_and_margin(self):
        for rate in (900000, 969999, 970000, 970001, 1000000, 1010000):
            report = analyze(constant_rows(rate))
            self.assertEqual(sum(r["pairs"] for r in report), 94)
            for result in report:
                self.assertAlmostEqual(result["geometric_ratio"], rate / 1000000)
                self.assertAlmostEqual(result["lower95"], rate / 1000000)
                self.assertEqual(result["pass_3pct"], rate > 970000)
                self.assertEqual(result["median_paired_rss_reduction"], 0.25)

    def test_balanced_order_tail(self):
        factors = [Fraction(i, 5) for i in (2, 3, 3, 4, 5, 6, 8, 8)]
        choices = list(combinations(range(8), 4))
        scores = [prod(factors[i] for i in a) for a in choices]
        for a, score in zip(choices, scores):
            exact = sum(v >= score for v in scores)
            self.assertEqual(upper_tail(factors, a), (exact, comb(8, 4)))
        self.assertEqual(upper_tail([Fraction(1)] * 10, range(5)), (252, 252))

    def test_sign_limits(self):
        for n, rank in ((10, 2), (12, 3), (24, 8)):
            bound, k, coverage = lower_median(list(range(n, 0, -1)))
            self.assertEqual((bound, k), (rank, rank))
            self.assertGreaterEqual(coverage, 0.95)

    def test_reject_corrupt_data(self):
        rows = constant_rows(1000000)
        for broken in (rows[:-1], rows[1:], rows + rows[:2], [rows[1], rows[0], *rows[2:]]):
            with self.assertRaises(ValueError):
                analyze(broken)
        for field, value in (("parts", "18"), ("encoded", "1000"), ("peak_per_file", "6"),
                             ("micros", "0"), ("variant", "other"), ("pair", "10")):
            broken = copy.deepcopy(rows)
            broken[0][field] = value
            with self.assertRaises(ValueError):
                analyze(broken)

    def test_no_outlier_exclusion_or_median_substitution(self):
        rows = constant_rows(1000000)
        next(r for r in rows if r["variant"] == "final" and
             r["input_mib"] == "1600")["micros"] = "4000000"
        primary = analyze(rows)[0]
        self.assertEqual(primary["median_lower"], 1)
        self.assertEqual(primary["lowest_ratio"], 0.25)
        self.assertFalse(primary["pass_3pct"])


if __name__ == "__main__":
    unittest.main()
