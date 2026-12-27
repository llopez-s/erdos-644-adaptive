"""Regression cases for the eight-edge certificate, proof and cut budgets."""
import copy
from fractions import Fraction
import json
from math import ceil, comb
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parent
verifier = runpy.run_path(str(ROOT / "check.py"))
costs = runpy.run_path(str(ROOT / "rounding.py"))
cert = json.loads((ROOT / "certificate.json").read_text(encoding="utf-8-sig"))


class TestDraft(unittest.TestCase):
    def test_integer_budget(self):
        costs["regression"]()
        for k in range(3, 57):
            self.assertGreaterEqual(min(costs["margins"](k).values()), 0)

    def test_minimum_intersection_does_not_pay_for_uncapped_cut(self):
        # All 81-subsets of a set of size 122 form a single close class.
        # Eight complements cannot cover all pairs. The smallest hitting
        # set has size 42. A minimum pair intersects in only 40 points.
        k = 81
        self.assertLess(8 * comb(122-k, 2), comb(122, 2))
        m, c, a, *_ = costs["costs"](k)
        b_size, n0 = 2*k-122, 122-k
        self.assertEqual((b_size, n0, a-1), (40, 41, 41))
        self.assertGreater(n0, b_size)
        n = min(n0, c)
        self.assertEqual(n, b_size)
        self.assertLess(2*k-b_size-3*n, m-n0)

    def test_choice_and_cut_sizes(self):
        # Supplementary finite checks only. The manuscript proves all k.
        for k in range(3, 325):
            m, c, a, *_ = costs["costs"](k)
            for n0 in range(m//2, a):
                n = min(n0, c)
                self.assertGreaterEqual(n, ceil(Fraction(21*k, 54)))
                self.assertLess((n0-n)*27, k)
                # Endpoints suffice for the linear conditions in |P|.
                for size in {c, k-n}:
                    if size < c or size > k-n:
                        continue
                    self.assertLessEqual(n, size)
                    self.assertLessEqual(size, 2*n)
                    self.assertLess(2*k-size-3*n, m-n0)

    def test_certificates(self):
        verifier["check_tables"](cert)
        self.assertEqual(verifier["table_text"](cert), (ROOT / "tables.tex").read_text(encoding="utf-8-sig"))

    def reject(self, mutate):
        data = copy.deepcopy(cert)
        mutate(data)
        with self.assertRaises(AssertionError):
            verifier["check_tables"](data)

    def test_missing_vertex(self):
        self.reject(lambda d: d[0]["vertices"].pop())

    def test_duplicate_vertex(self):
        self.reject(lambda d: d[1]["vertices"].__setitem__(1, d[1]["vertices"][0]))

    def test_zero_denominator(self):
        self.reject(lambda d: d[2]["vertices"][0].__setitem__(1, 0))

    def test_bad_mask(self):
        self.reject(lambda d: d[0]["masks"][0].__setitem__(0, 2))

    def test_overfull_block(self):
        # The move preserves total mass and overloads block 1 by one.
        row = cert[0]["vertices"][0]
        self.assertEqual(row[5], [15, 12])
        def change(data):
            moved = data[0]["vertices"][0]
            moved[5][1] -= 1
            moved[5][0] += 1
        self.reject(change)

    def test_exterior_partner(self):
        # All three original edges have a common point, and the five
        # replies can all contain a second point outside their union.
        # Covering every initial point by masks would miss this pair.
        self.assertEqual((7 | (31 << 3)), 255)
        with self.assertRaises(AssertionError):
            verifier["check_pairs"](3, {0: [0], 7: [31]})
        with self.assertRaises(AssertionError):
            verifier["check_pairs"](4, {0: [0], 7: [15], 8: [0]})
        self.assertEqual(verifier["check_pairs"](4, {0: [0], 7: [15], 8: [8]}), 1)

    def test_mass(self):
        self.reject(lambda d: d[2]["vertices"][0][2].__setitem__(0, -1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    unittest.main(verbosity=2)
