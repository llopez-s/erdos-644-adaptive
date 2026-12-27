"""Independent arithmetic checks for the simultaneous cuts at all sizes.

The input k and the integers X, Y, Z below are in point counts.
The bounds are in units of 1/413, with no floating-point operations.
"""

from fractions import Fraction
from math import ceil


def cuts(k):
    t = (346 * k + 412) // 413 + 1
    C = 227 * k // 413
    return (t, C, 2 * C - t, 2 * t - 3 * C)


def profiles():
    for k in range(2, 22):
        for Y in range((145 * k) // 413 + 1, (160 * k) // 413 + 1):
            for X in range(Y, (480 * k - 413 * Y) // 826 + 1):
                for Z in range(X + 1):
                    if 413 * X - 67 * k < 413 * Z < 413 * (X + Y) - 212 * k:
                        yield k, X, Y, Z


def margins(k):
    n = Fraction(k, 413)
    t, C, d, e = cuts(k)
    assert 3 * d + 2 * e == t and 2 * d + e == C and k - C == ceil(186 * n)
    return (
        279 * n - ceil(186 * n),
        d,
        e,
        108 * n - d,
        145 * n - e,
        C - 199 * n,
        C + e - 238 * n,
        2 * t - C - 452 * n - 2,
        3 * C - 586 * n,
        Fraction(229, 2) * n - d,
    )


def allocate(k, P):
    n = Fraction(k, 413)
    t, C, d, e = cuts(k)
    eps = 547 * n - sum(P)
    Q = [k - sum(P) + p for p in P]
    lower = [max(0, ceil(p + eps) - C) for p in P]
    assert all(lo <= hi for lo, hi in zip(lower, Q))
    assert sum(lower) <= e <= sum(Q)
    eta = lower[:]
    for i in range(3):
        eta[i] += min(Q[i] - eta[i], e - sum(eta))
    assert sum(eta) == e
    assert sum(d + 2 * x for x in eta) == t
    for i in range(3):
        j, r = (i + 1) % 3, (i + 2) % 3
        assert 0 <= eta[i] <= Q[i]
        assert 0 <= d + eta[i] <= P[i]
        assert d + eta[j] + d + eta[r] + eta[i] == C
        # The exact upper bound for the second family of colour inequalities.
        assert 2 * (P[i] - d - eta[i]) + Q[j] - eta[j] + Q[r] - eta[r] <= 279 * n
        # Maximise M subject to 4 eps <= 3(U-M).
        M = 186 * n - Fraction(4, 3) * eps
        assert 692 * n + 2 * eps + d + eta[i] - t + M - 134 * n <= 558 * n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active")
    for k in range(2, 5):
        assert 413 * ((186 * k + 412) // 413) <= 279 * k
    tiny = list(profiles())
    assert tiny == [(13, 5, 5, 3), (19, 7, 7, 4), (21, 8, 8, 5)]
    for k, X, Y, Z in tiny:
        assert min(margins(k)) >= 0
        print((k, X, Y, Z), "(C,d,e) =", cuts(k)[1:])
    for k in range(22, 22 + 413):
        now = margins(k)
        after = margins(k + 413)
        assert all(0 <= a <= b for a, b in zip(now, after))
        assert tuple(b - a for a, b in zip(cuts(k), cuts(k + 413))) == (346, 227, 108, 11)
    print("All exceptional profiles and all 413 residue classes satisfy the bounds.")
    # Extra finite stress test, independent of the all-k inequalities.
    count = 0
    for k in [13, 19, 21, *range(22, 130)]:
        n = Fraction(k, 413)
        for total in range(ceil(Fraction(1055, 2) * n), ceil(547 * n)):
            eps = 547 * n - total
            for a in range(total - k, total // 3 + 1):
                for b in range(a, (total - a) // 2 + 1):
                    c = total - a - b
                    if c + eps <= 238 * n:
                        allocate(k, [a, b, c])
                        count += 1
    print(count, "ordered integer profiles tested for feasible cuts through k=129.")
