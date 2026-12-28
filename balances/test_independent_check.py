"""Regression tests for the standalone 637/764 arithmetic audit."""

from fractions import Fraction
from math import gcd
import unittest

import independent_check as audit


class ProofTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.system = audit.reconstruct()
        cls.proof = audit.default_certificate().read_text(encoding="ascii").splitlines()

    def test_exact_complete_replay(self):
        result = audit.replay(self.system, self.proof)
        self.assertEqual(result, audit.ProofStats(209, 20, 65, 2783))
        self.assertEqual(len(self.system._minima), 38)
        self.assertEqual(set(self.system.rows), set(range(2, 296)))
        for row in self.system.rows.values():
            self.assertEqual(len(row), 52)
            self.assertEqual(gcd(*row), 1)
            self.assertTrue(any(row[1:]))
        self.assertEqual(len(set(self.system.rows.values())), 294)

    def test_no_truncation_or_tail(self):
        for bad in ([], self.proof[:-1], self.proof + [self.proof[-1]],
                    ["F 1 1"], ["F 2"], ["G 2 3"], ["R 0 0 1"], ["R 1.0 0 3"]):
            with self.assertRaises(audit.AuditError):
                audit.replay(self.system, bad)

    def test_change_one_term_in_every_combination_and_every_final_hint(self):
        book = list(self.system.clauses)
        corrupted = 0
        for line in self.proof:
            kind, *args = line.split()
            tokens = [int(s) for s in args]
            if kind == "F":
                clause, _ = audit.refute(self.system.rows, tokens)
                tokens[1] += 1
                with self.assertRaisesRegex(audit.AuditError, "nonconstant"):
                    audit.refute(self.system.rows, tokens)
            else:
                clause, _ = audit.derive(book, 295, tokens)
                with self.assertRaises(audit.AuditError):
                    audit.derive(book, 295, tokens[:-1])
                with self.assertRaisesRegex(audit.AuditError, "invalid reference"):
                    audit.derive(book, 295, tokens[:-1] + [len(book)+1])
            book.append(clause)
            corrupted += 1
        self.assertEqual(corrupted, 274)

    def test_arithmetic_edge_cases(self):
        # x >= 0 and -x >= 0 are consistent. Changing the latter to -x > 0
        # makes the zero sum a valid contradiction.
        s = audit.Numerics()
        x = s.fresh("x")
        p, q, r, t = s.le(0, x), s.le(x, 0), s.le(x, 1), s.le(x, -1)
        for args in ([], [p], [p, -1], [1, 1], [0, 1], [p, 0],
                     [p, 1, q, 1], [p, 1, r, 1], [p, 1, -r, 1]):
            with self.assertRaises(audit.AuditError):
                audit.refute(s.rows, args)
        self.assertEqual(audit.refute(s.rows, [p, 1, -p, 1]), ((-p, p), 0))
        self.assertEqual(audit.refute(s.rows, [p, 1, t, 1]), ((-p, -t), -1))

    def test_propagation_edge_cases(self):
        book = [(2,), (-2, 3), (-3,)]
        self.assertEqual(audit.derive(book, 3, [0, 1, 2, 3]), ((), 3))
        for args in ([0], [1], [0, -1], [0, 4], [4, 0, 1],
                     [0, 2, 1, 3], [0, 1, 2], [0, 1, 2, 3, 1]):
            with self.assertRaises(audit.AuditError):
                audit.derive(book, 3, args)

    def test_exact_signs_and_minimum_sharing(self):
        s = audit.Numerics()
        x = s.fresh("x")
        # Clear a non-dyadic denominator and keep the sign.
        i = s.le(x/7, Fraction(2, 21))
        self.assertEqual(s.rows[i][:2], (2, -3))
        self.assertEqual(i, s.le(6*x, 4))
        self.assertNotEqual(i, s.le(4, 6*x))
        self.assertEqual(s.le(x, x), 1)
        self.assertEqual(s.le(x+1, x), -1)
        self.assertEqual(s.lower(x, 1), s.lower(x, 1))
        self.assertNotEqual(s.lower(x, 1), s.lower(1, x))


if __name__ == "__main__":
    unittest.main()
