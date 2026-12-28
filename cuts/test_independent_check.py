"""Run with python -m unittest -v test_independent_check beside independent_check.py."""

from collections import Counter
import unittest

import independent_check as check


class IndependentCheckerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = check.CERTIFICATE.read_text(encoding="ascii").splitlines()

    def test_published_proof(self):
        counts, last = check.replay(self.lines)
        self.assertEqual(last, 1380)
        self.assertEqual(counts, {"negative": 391, "strict_zero": 37,
                                  "units": 10088, "rup": 271})

    def test_reject_changed_sign_and_weight(self):
        head, lit, weight, *rest = self.lines[0].split()
        self.assertEqual(head, "F")
        for a,b in [(str(-int(lit)), weight), (lit, str(int(weight)+1))]:
            with self.subTest(literal=a, weight=b), self.assertRaisesRegex(
                    ValueError, "line 1: uncancelled variable"):
                check.replay([" ".join([head, a, b, *rest])])

    def test_reject_malformed_arithmetic(self):
        for line in ("F 2", "F 4 0", "F 4 -1", "F 1 1", "F 99999 1", "F 937 1"):
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, "line 1:"):
                check.replay([line])

    def test_strictness_matters_at_zero(self):
        # Rows 7 and 9 are opposites. Two weak inequalities admit equality.
        self.assertEqual(check.symbols[7], tuple(-x for x in check.symbols[9]))
        with self.assertRaisesRegex(ValueError, "no signed contradiction"):
            check.replay(["F 7 1 9 1"])
        counts = Counter()
        self.assertEqual(check.arithmetic([7, 1, -7, 1], counts), frozenset((7, -7)))
        self.assertEqual(counts, {"strict_zero": 1})

    def test_reject_bad_propagation(self):
        for line in ("R 0 682", "R 0 -1", "R 0 0", "R 937 0 1", "R 0", "R 1"):
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, "line 1:"):
                check.replay([line])
        with self.assertRaisesRegex(ValueError, "expected a unit"):
            check.replay(["R 0 9 1"])
        with self.assertRaisesRegex(ValueError, "expected a conflict"):
            check.replay(["R 0 1"])

    def test_reject_damaged_ending(self):
        with self.assertRaisesRegex(ValueError, "missing final empty"):
            check.replay(self.lines[:-1])
        with self.assertRaisesRegex(ValueError, "step after empty"):
            check.replay(self.lines + [self.lines[0]])
        with self.assertRaisesRegex(ValueError, "expected a conflict"):
            check.replay(self.lines[:-1] + ["R 0 1"])

    def test_reject_unknown_command(self):
        with self.assertRaisesRegex(ValueError, "invalid command"):
            check.replay(["A 0"])


if __name__ == "__main__":
    unittest.main()
