"""Exact checks for the two cost inequalities in paper.tex.

A triple (x, y, z) represents x*a + y*b <= z. The proof reduces the
continuous problem to vertices. All calculations here use rationals.
"""
from fractions import Fraction as F
from itertools import combinations, product


def corners(rows):
    for (x, y, z), (u, v, w) in combinations(rows, 2):
        det = x*v - u*y
        if not det:
            continue
        a, b = F(z*v - y*w, det), F(x*w - z*u, det)
        if all(r*a + s*b <= t for r, s, t in rows):
            yield a, b


def regions(primary):
    for i, (start, end) in enumerate([(0, 4), (4, 6), (6, 7)], 1):
        half = [(-10, 0, -start), (10, 0, end), (0, -1, 0), (0, 10, 7)]
        if not primary or i == 2:
            half.append((3, 4, 4))
        if primary and i > 1:
            half.append((0, 20, 13))
        if primary and i == 3:
            half.append((10, 10, 13))

        cuts = []
        if i == 1 or (i == 2 and not primary):
            cuts.append((0, 20, 13))
        if primary:
            if i == 2:
                cuts.append((40, 0, 19))
            if i == 3:
                cuts.append((3, 4, 4))
            cuts.extend([(0, 170, 47), (2, 4, 3)])
        for signs in product([-1, 1], repeat=len(cuts)):
            rows = half + [tuple(s*n for n in r) for s, r in zip(signs, cuts)]
            vertices = set(corners(rows))
            if vertices:
                yield i, vertices


def g(x):
    return min(F(2, 5), max(x/4, 5*x/3 - F(47, 120)))


def margin(primary, i, a, b):
    # At discontinuities of the upper bound, take the larger value
    # inside the closed policy row. Different rows are tested separately.
    if i == 3:
        peak = a - F(3, 10)
    elif (i == 1 or not primary) and 20*b >= 13:
        peak = 2*b - 1
    else:
        peak = 0

    if primary:
        price = max(0, 3*b + 6*a - 5, 3*b + 3*a/2 - 2 if 2*a + 4*b >= 3 else 0)
        asym = max(3*a/4, 6*a/5 - F(1, 5)) if i > 1 else 0
        upper = (3*a/4, max(F(7, 20), 3*a/4), min(3*a/4, 1-b))[i-1]
        return (204*a - 18*b - 41*peak - 35*price - 49*asym
                - 73*(g(a)-g(b)) - 123*upper)

    price = max(0, 3*a + 3*b/2 - 2, 3*a + 6*b - 5)
    lower = (3*a/4, max(F(7, 20), 3*a/4), max(F(7, 20), a-F(3, 10)))[i-1]
    return 18*a + 9*b - 10*peak - 6*price - 20*lower


def check():
    expected = {
        True: [(11, F(47, 680)), (13, F(333, 400)), (11, F(1, 25))],
        False: [(6, F(11, 10)), (6, F(1, 10)), (4, F(0))]
    }
    for primary, answers in expected.items():
        pieces = list(regions(primary))
        for i, reference in enumerate(answers, 1):
            vertices = set.union(*(points for j, points in pieces if i == j))
            values = {(a, b): margin(primary, i, a, b) for a, b in vertices}
            assert min(values.values()) >= 0, (i, values)
            if i == 1:
                assert values[(0, 0)] == 0
            positive = [z for (a, b), z in values.items() if a or b]
            observed = len(vertices), min(positive)
            assert observed == reference, (primary, i, observed, reference)
            print("I" if primary else "II", i, *observed)
    print("Both cost inequalities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
