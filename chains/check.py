"""Exact finite checks for the ordered-chain obstruction. Python 3.8+, no dependencies.

The existence theorem for arbitrarily large graphs and the limiting
probability estimates are mathematical inputs, not finite tests.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def parameters():
    p, a, eta, nu, length = F(14, 25), F(53, 100), F(1, 100), F(1, 10000), 175
    assert 1 - F(4, 9) < p < F(4, 7)
    assert 1 - 2*eta + 2*a > 2
    assert (1-eta)*(p-eta) > a
    # e^2 < 9
    assert 9*nu < eta
    assert p/(1-nu) < F(4, 7)
    assert F(1, length) < eta
    assert nu/(1+2*length) == F(1, 3510000)
    assert p*length == 98 and F(4, 7)*length == 100
    z = F(1, 100)
    # A specific choice for the exponential-moment test.
    # log(1+x) <= x and log(1+z) >= z-z^2/2.
    assert (1-p+eta)*z < (1-a/(1-eta))*(z-z*z/2)
    for count, forced in product(range(98, 101), (0, 1)):
        assert F(count-forced, length-forced) >= p-eta
    for q in range(2, 1001):
        v = q*q+q+1
        left = 1-F(q+2, (q+1)**2)
        assert left > 1-F(1, q)
        assert F(q*q, v)-left == F(1, v*(q+1)**2)
    print("PASS. Constants and moment estimate for q = 2. Intervals for q = 2 through 1000.")


def sampling():
    tests = 0
    for n in range(1, 41):
        for w in range(n+1):
            for j in range(n+1):
                missing = F(comb(n-j, w), comb(n, w))
                assert missing <= F(n-w, n)**j
                tests += 1
        for u in range(n+1):
            for s in range(n+1):
                for h in range(s+1):
                    count = sum(comb(u, j)*comb(n-u, s-j) for j in range(h, s+1))
                    assert F(count, comb(n, s)) <= comb(s, h)*F(u, n)**h
                    tests += 1
    print("PASS.", tests, "bounds for samples without replacement.")


def sources():
    tests = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for orientation in product((-1, 0, 1), repeat=len(pairs)):
            arcs = [(x, y) if bit == 1 else (y, x)
                    for (x, y), bit in zip(pairs, orientation) if bit]
            reach = [0]*n
            for i, j in arcs:
                reach[i] |= 1 << j
            for j in range(n):
                for i in range(n):
                    if reach[i] >> j & 1:
                        reach[i] |= reach[j]
            if any(row >> i & 1 for i, row in enumerate(reach)):
                continue
            targets = {y for _, y in arcs}
            assert set(range(n)) - targets
            tests += 1
    print("PASS.", tests, "acyclic directed graphs on at most five types.")


def plane(q):
    """Affine lines completed by their points at infinity. Prime q only."""
    field = range(q)
    lines = []
    for slope in field:
        for b in field:
            lines.append({q*x+(slope*x+b) % q for x in field} | {q*q+slope})
    for x in field:
        lines.append({q*x+y for y in field} | {q*q+q})
    lines.append(set(range(q*q, q*q+q+1)))
    v = q*q+q+1
    assert len(lines) == v and all(len(line) == q+1 for line in lines)
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    masks = [sum(1 << x for x in range(v) if x not in line) for line in lines]
    for x in range(v):
        assert sum((mask >> x) & 1 for mask in masks) == q*q
    for x, y in combinations(range(v), 2):
        both = (1 << x) | (1 << y)
        assert sum(mask & both == both for mask in masks) == q*q-q
    assert all(a | b != 2**v-1 for a, b in product(masks, repeat=2))
    return masks


def moves():
    for q in (2, 3, 5, 7, 11):
        plane(q)
    length = 175
    masks = plane(2) * 25
    rng = Random(644)
    total = 0
    # In each test we take every possible sequence of the indicated
    # block counts, and vary the positions of the initially selected points.
    for counts in product(range(98, 101), repeat=5):
        original = set()
        for j, count in enumerate(counts, 1):
            pos = range(length*j, length*(j+1))
            original.update(rng.sample(pos, count))
        images = []
        for x in range(7):
            row = original.copy()
            for j, count in enumerate(counts, 1):
                target = [length*(j-1)+i for i, mask in enumerate(masks) if mask >> x & 1]
                source = sorted(y for y in row if y//length == j)
                assert len(source) == count <= len(target)
                for old, new in zip(source, target):
                    assert new < old and new not in row
                    row.remove(old)
                    row.add(new)
                    total += 1
            assert len(row) == len(original)
            images.append(row)
        assert len(set(map(frozenset, images))) == 7
        assert all(len(a & b) <= 50*len(counts) for a, b in combinations(images, 2))
        actual = {sum(1 << x for x, row in enumerate(images) if u in row)
                  for u in range(6*length)}
        assert all(a | b != 127 for a, b in product(actual, repeat=2))
    print("PASS. Planes of orders 2, 3, 5, 7, 11 and", total, "individual chain moves.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parameters()
    sampling()
    sources()
    moves()
