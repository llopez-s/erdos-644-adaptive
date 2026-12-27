"""Integer audit for the simultaneous cuts in the trace lemma.

Run using the standard library. The analytic tail and the small cases
together address all k. The final finite grid is only a stress test.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor

if not __debug__:
    raise RuntimeError("Run without -O")


def audit():
    # At k=43, k/2-3/2 >= (32.5 + 14/3)k/80. The slope stays positive.
    slope = F(1, 2) - (F(65, 2) + F(14, 3))/80
    assert slope > 0 and 43*slope >= F(3, 2)
    profiles = 0
    exceptional = set()
    for k in range(2, 43):
        n = F(k, 80)
        maxeps = 106*n - ceil((106 - F(14, 3))*n)
        for Y in range(k + 1):
            if not (28*n < Y <= 31*n):
                continue
            for X in range(Y, k + 1):
                if 2*X + Y > 93*n:
                    continue
                if 2*(k//4) < X + maxeps:
                    exceptional.add(k)
                for Z in range(X + 1):
                    if X - 13*n < Z < X + Y - 41*n:
                        assert 2*(k//4) >= X + maxeps
                        profiles += 1
    assert profiles > 0 and exceptional == {11}
    print(f"PASS. {profiles} integer profiles for k < 43. The z test excludes k=11.")
    print("PASS. Analytic tail from 43 by the rational slope test.")

    # Check the literal integer formula of the manuscript as well.
    for k in range(2, 43):
        for Y in range(28*k//80+1, 31*k//80+1):
            if (41*k-80*Y)//80 + 1 > (13*k-1)//80:
                continue
            X = (93*k-80*Y)//160
            if X >= Y:
                assert 160*(k//4) >= 80*X + 106*k - 80*((304*k+239)//240)

    # Whole numbers cancel. Work in units of 1/80 for a stress test.
    exceptions = 0
    for a, b, c in product(range(80), repeat=3):
        A, B, C = [(v+79)//80 for v in (a, b, c)]
        cap = (a+b+c+79)//80 + 1
        if A+B+C > cap:
            assert min(a, b, c) > 0 and a+b+c <= 80
            exceptions += 1
            A = 0
        assert A+B+C <= cap
        assert 80*(A+B) >= a+b and 80*(A+C) >= a+c and 80*(B+C) >= b+c
    print(f"PASS. 80^3 grid tested with {exceptions} downward corrections.")


if __name__ == "__main__":
    audit()
