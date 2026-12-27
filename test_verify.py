import unittest
from pathlib import Path
from verify import arithmetic, propagation, verify


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = Path(__file__).with_name("certificate.txt").read_text(encoding="ascii").splitlines()

    def test_complete(self):
        verify(self.lines)

    def test_corrupted_arithmetic_step(self):
        fields = self.lines[0].split()
        self.assertEqual(fields[0], "F")
        fields[2] = str(int(fields[2]) + 1)
        with self.assertRaises(ValueError):
            verify([" ".join(fields)] + self.lines[1:])

    def test_bad_final_hints(self):
        for suffix in ([], ["R 0 1"], ["R 0 -1"], ["R 0 9999999"], ["R 0 0"]):
            with self.assertRaises(ValueError):
                verify(self.lines[:-1]+suffix)

    def test_strictness_and_signs(self):
        # Rows x, -x, -x-1, x+1. Weak equality is not a contradiction.
        rows = {2: ((1,1),), 3: ((1,-1),), 4: ((0,-1),(1,-1)), 5: ((0,1),(1,1))}
        self.assertEqual(arithmetic(rows,[2,1,-2,1]),(-2,2))
        self.assertEqual(arithmetic(rows,[2,1,4,1]),(-2,-4))
        for bad in ([2,1,3,1],[2,1,-2,0],[2,1,2,-1],[2,1,4,2],[5,1,-2,1]):
            with self.assertRaises(ValueError):
                arithmetic(rows,bad)

    def test_forward_reference(self):
        with self.assertRaises(ValueError):
            propagation([None,(1,)],1,[1,0,2])


if __name__ == "__main__":
    unittest.main()
