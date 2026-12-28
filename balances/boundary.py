"""Exact barrier for this list of inequalities alone, including all defined minima.

Use f=127. Read two vectors (K, x, y, z, ..., O, ...) in creation order.
For every initial clause find a common literal which holds strictly where
required at K=762 and in the closed sense at K=764. By affinity, the
interpolated coordinates satisfy every clause for 762 <= K < 764.
"""
from fractions import Fraction
from pathlib import Path
from conditions import SharedSystem, scaled


def check(lines):
    s = SharedSystem()
    scaled(s, s.variable("K"), Fraction(127))
    a, b = [tuple(map(Fraction, line.split())) for line in lines]
    if (len(a), len(b), len(s.variables), a[0], b[0]) != (52, 52, 52, 762, 764):
        raise ValueError("unexpected endpoint or dimension")
    if s.definitions:
        raise ValueError("the interpolation argument uses only affine atoms")

    def value(v, row):
        return sum(c*(v[j-1] if j else 1) for j, c in row)

    def works(lit):
        if abs(lit) == 1:
            return lit == 1
        row = s.rows[abs(lit)]
        if lit > 0:
            return value(a, row) >= 0 and value(b, row) >= 0
        return value(a, row) < 0 and value(b, row) <= 0

    for j, clause in enumerate(s.clauses, 1):
        if not any(works(lit) for lit in clause):
            raise ValueError(f"no common literal in clause {j}")
    return len(s.clauses)


if __name__ == "__main__":
    path = Path(__file__).with_name("endpoints.txt")
    count = check(path.read_text(encoding="ascii").splitlines())
    print(f"PASS. {count} clauses throughout 762 <= K < 764 at f=127.")
    print("This is feasibility of the real system only.")
