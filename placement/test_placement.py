import unittest
from isc_placement import check, read, unique


class Placement(unittest.TestCase):
    def setUp(self):
        self.s = read("examples/snapshot.json")
        self.p = read("examples/plan.json")

    def test_receipt(self):
        r = check(self.s, self.p)
        self.assertEqual((r["moves"], r["peak"]), (1, "15/16"))
        self.s["hosts"]["west"]["cpu"] = "4.0001"
        self.assertNotEqual(r["snapshot_sha256"], check(self.s, self.p)["snapshot_sha256"])

    def test_bad_plans(self):
        for row in [{"job":"old"}, {"job":"east"}, {"api2":"east"}, {"extra":"west"}]:
            with self.assertRaises(ValueError):
                check(self.s, dict(self.p, assign=self.p["assign"] | row))
        del self.p["assign"]["api1"]
        with self.assertRaises(ValueError):
            check(self.s, self.p)

    def test_exact(self):
        for x in ["3.749999999999999999", True, 4.0, -1, "NaN"]:
            self.s["hosts"]["west"]["cpu"] = x
            with self.assertRaises(ValueError):
                check(self.s, self.p)
        with self.assertRaises(ValueError):
            unique([("a",1), ("a",2)])

    def test_constraints(self):
        for row in [dict(service_caps={"api":0}), dict(retire=1), dict(unknown=[])]:
            with self.assertRaises(ValueError):
                check(self.s | row, self.p)
        self.s["vms"]["job"]["eligible"] = ["east"]
        with self.assertRaises(ValueError):
            check(self.s, self.p)
