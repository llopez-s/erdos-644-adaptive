"""Finite diagnostics for the almost-core argument. Python 3.12, standard library.

Run python -IB -S check.py. The paper proves the claims for arbitrary inputs.
"""

from itertools import product, combinations_with_replacement
from math import comb


def allocations(limit):
    """Use every small core size, first-edge trace and exterior overlap."""
    count = empty = full = tight = 0
    for n in range(limit + 1):
        for a in range(n + 1):
            for d in range(n - a + 1):
                for r in range(min(d, 2 * (n - a - d)) + 1):
                    assert 2 * (n - a) >= r + 2 * d
                    m = (n - a + r + 2 * d + 2) // 3
                    b = (2 * n + a + 2 * r + 4 * d + 1) // 6 + 1
                    assert r <= m <= n - a
                    for p in range(r + 1):
                        y = m - p
                        assert 0 <= y <= m
                        load2 = a // 2 + m
                        load3 = a - a // 2 + p + y
                        size = n - y + r + 2 * d - p
                        load4 = size // 2 + 1
                        assert max(load2, load3, load4) <= b
                        tight += int(load4 == b)
                        empty += int(y == 0)
                        full += int(m == n - a)
                        count += 1
    assert min(empty, full, tight) > 0
    print("Allocations", count, "including Y' empty", empty, "Y maximal", full,
          "and final upper estimate tight", tight)


# The low bit refers to reply 1. Put larger halves on 12, 13, 23.
MASKS = ((0b0011, 0b1100), (0b0101, 0b1010), (0b0110, 0b1001))
AVOID = (0b0101, 0b1001, 0b1010)  # 13, 14, 24 for A, B, C in Z


def pairs():
    """Enumerate possible memberships on all seven rows."""
    # Negative control. Excluding C in 2 and 3 would miss the mask 14.
    assert not (0b0110 & MASKS[2][1])
    for excluded, pair in zip(AVOID, MASKS, strict=True):
        assert all(excluded & mask for mask in pair)
    for j in range(4):
        assert sum((mask >> j) & 1 for mask in AVOID) <= 2
    signatures = set()
    for initial in range(1, 7):
        if initial.bit_count() == 1:
            # Z point. Future occurrences may repeat except in the two
            # designated replies. Include every subset of the others.
            forbidden = AVOID[initial.bit_length() - 1]
            for tail in range(16):
                if not tail & forbidden:
                    signatures.add(initial | tail << 3)
        for i in range(3):
            # A colour must avoid the unique incident edge at a private
            # point, or be the unique missing edge at a double.
            if initial & (1 << i):
                continue
            for forbidden in MASKS[i]:
                for tail in range(16):
                    if not tail & forbidden:
                        signatures.add(initial | tail << 3)
    # A vertex initially absent could occur in all four subsequent edges.
    signatures.update(tail << 3 for tail in range(16))
    total = 0
    for x, y in combinations_with_replacement(sorted(signatures), 2):
        assert (x | y) != 0b1111111
        total += 1
    print("Admissible signatures", len(signatures), "unordered pairs with repetition", total)


def colour_rounding(limit):
    count = 0
    for sizes in product(range(limit + 1), repeat=3):
        hi = [(b + 1) // 2 for b in sizes]
        lo = [b // 2 for b in sizes]
        loads = (hi[0] + hi[1] + lo[2], hi[0] + lo[1] + hi[2],
                 lo[0] + hi[1] + hi[2], lo[0] + lo[1] + lo[2])
        assert max(loads) <= sum(sizes) // 2 + 1
        assert sum(loads) == 2 * sum(sizes)
        count += 1
    print("Colour class triples", count)


def anchored(limit):
    count = 0
    for a, d, c, s in product(range(limit + 1), repeat=4):
        cap = (3 * a + 2 * c + 4 * d + 6 * s + 5) // 4
        for t in (cap - 1, cap, cap + 1, cap + 2):
            n = a + t - 1 + c
            if n - a < d:
                assert t <= d <= cap
            else:
                test = t <= s + (2 * n + a + 4 * d + 1) // 6 + 1
                assert test == (t <= cap)
            count += 1
    print("Anchored rounding cases", count)


def potential():
    """Check all coefficient identities in the three-moment estimate."""
    increments = []
    for j in range(6):
        increments.append(comb(5 - j, 2))
        for h in range(1, 4):
            shifted = comb(5 - j, 2 - h) if h < 3 else 0
            assert comb(5 - j, 3 - h) + shifted == comb(6 - j, 3 - h)
            for d in range(4):
                assert comb(d + 1, h) - comb(d, h) == comb(d, h - 1)
    assert sum(increments) == 20
    print("Potential increments", increments)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled.")
    allocations(48)
    pairs()
    colour_rounding(64)
    anchored(24)
    potential()
    print("Finite checks passed.")
