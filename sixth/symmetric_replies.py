r"""Check one three-block assignment for two replies to the same pair A,B.

The four sets have size 59. Each reply avoids A & B and takes 23 points
from each of A\B and B\A. We test a load of 49 on the resulting grid.
This local test does not construct an extremal family for problem 644.
"""
from itertools import combinations_with_replacement, product

SIZE, TRACE, LIMIT = 59, 23, 49
SIDE = SIZE - TRACE
OUTSIDE = SIZE - 2*TRACE
A, B, R, S = 1, 2, 4, 8


def example(x, y, z):
    # A row gives edge incidence bits, multiplicity and block bits.
    # x, y are the overlaps of R,S on the exclusive sides of A,B.
    # z is the overlap outside their union.
    regions = [(A | B, TRACE, 1)]
    for side, overlap in ((A, x), (B, y)):
        solo = 2 if side == A else 4
        regions.extend(((side | R | S, overlap, 7),
                        (side | R, TRACE - overlap, solo),
                        (side | S, TRACE - overlap, 6 - solo),
                        (side, SIDE - 2*TRACE + overlap, 6)))
    regions.extend(((R | S, z, 1), (R, OUTSIDE - z, 0), (S, OUTSIDE - z, 0)))
    assert min(n for _, n, _ in regions) >= 0
    for bit in (A, B, R, S):
        assert sum(n for sig, n, _ in regions if bit & sig) == SIZE
    # If two points meet all four edges, some block contains both.
    for (s, n, m), (t, p, mask) in combinations_with_replacement(regions, 2):
        if n and p and (s | t) == (A | B | R | S):
            assert m & mask
    return tuple(sum(n for _, n, mask in regions if mask & h) for h in (1, 2, 4))


def main():
    grid = range(2*TRACE - SIDE, TRACE + 1)
    count = fits = 0
    for x, y, z in product(grid, grid, range(OUTSIDE + 1)):
        loads = example(x, y, z)
        assert loads == (23 + x + y + z, 26 + x + y, 26 + x + y)
        assert (max(loads) <= LIMIT) == (x + y <= 23 and x + y + z <= 26)
        count += 1
        fits += int(max(loads) <= LIMIT)
    assert (count, fits) == (2744, 50)
    assert example(10, 10, 6) == (49, 46, 46)
    assert example(10, 10, 7) == (50, 46, 46)
    print("Overlap triples", count, "fits of this assignment", fits)
    print("At x = y = 10 the last fit is z = 6.")
    print("Failure of this assignment gives no lower bound.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
