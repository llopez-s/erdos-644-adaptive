"""Construct actual bad sevens in parity layers with large transversal number.
Standard library only. Fixed seeds. Theorem 1 is proved without this file.
"""
from functools import reduce
from itertools import product
from operator import xor
from random import Random


def label_sum(points, labels):
    return reduce(xor, (labels[v] for v in points), 0)


def choose(pool, size, target, labels, e, fixed=None):
    """Meet a prescribed label sum by switches between disjoint pairs."""
    assert e <= size <= len(pool)-e
    assert target < 1 << e
    avail = set(pool)
    pairs = []
    span = {0:0}
    for j in range(e):
        if fixed is not None:
            v, w = fixed[j]
        else:
            v = min(avail)
            w = next(w for w in sorted(avail) if (labels[v] ^ labels[w]) not in span)
        avail.remove(v)
        avail.remove(w)
        direction = labels[v] ^ labels[w]
        assert direction not in span
        span.update({x ^ direction: y | (1 << j) for x, y in span.items()})
        pairs.append((v, w))
    ans = {v for v, w in pairs} | set(sorted(avail)[:size-e])
    change = span[target ^ label_sum(ans, labels)]
    for j, (v, w) in enumerate(pairs):
        if change & (1 << j):
            ans.remove(v)
            ans.add(w)
    assert len(ans) == size and ans <= pool and label_sum(ans, labels) == target
    return ans


def instance(k, z):
    # Every k+r points contain a member. Even after throwing away
    # the entire exterior there are k+e points spanning all directions.
    n = 11*k//6
    b = (3*k+5)//4
    r = n-k-b
    q, g = k-b, 4*b-3*k
    e, c = 10, 25
    m = 3*c
    size = n-m
    R, M = set(range(size)), set(range(size, n))
    P = set(range(size, size+c))
    labels, banks = [], []
    for _ in range(3):
        pairs = []
        for j in range(e):
            pairs.append((len(labels), len(labels)+1))
            labels.extend((0, 1 << j))
        banks.append(pairs)
    labels.extend(i % (1 << e) for i in range(size-len(labels)))
    # Bound every affine hyperplane by counting complete periods, with
    # a conservative bound on the incomplete period and the reserves.
    periods, rem = divmod(size-6*e, 1 << e)
    largest = 6*e + periods*(1 << (e-1)) + min(rem, 1 << (e-1))
    assert k+r-m-2*e > largest and r-m >= e
    rng = Random(644*k+z)
    target = rng.randrange(1 << e)
    labels.extend(1 << (j+e) for j in range(c))
    labels.extend(rng.randrange(1 << (e+c)) for _ in range(2*c-1))
    # Prescribe exactly z missing basis points outside the union.
    required = ((1 << (c-z))-1) << e
    high = label_sum(range(size+c, n-1), labels) >> e
    labels.append((high << e) ^ required ^ rng.randrange(1 << e))
    U = M - set(range(size+c-z, size+c))
    assert len(M-U) == z and label_sum(U, labels) < 1 << e

    # For these small ranks put the C reserve entirely in bin 11
    # and the B reserve in bin 1 without using the general table.
    eta = (g-r+z) % 2
    d = q+eta
    H = q+(g-r+z-3*eta)//2
    reserve_b, reserve_c = ({v for pair in bank for v in pair} for bank in banks[1:])
    first = U | reserve_b | reserve_c
    A = first | choose(R-first, k-len(first), target ^ label_sum(first, labels),
                       labels, e, banks[0])
    fixed_b = reserve_c | set(sorted(R-A)[:k-H-d])
    B = fixed_b | choose((R & A)-reserve_c, H+d-len(reserve_c),
                         target ^ label_sum(fixed_b, labels), labels, e, banks[1])
    fixed_c = ((R-A-B) | set(sorted((A & R)-B)[:d]) | set(sorted(B-A)[:d]))
    C = fixed_c | choose(A & B, H, target ^ label_sum(fixed_c, labels), labels, e, banks[2])
    triple = [A, B, C]
    assert all(len(row) == k for row in triple)
    assert (A | B | C) & R == R and (A | B | C) & M == U
    assert len(A & B & C) == H
    requests = [set() for _ in range(4)]
    for v in range(n):
        bits = sum(1 << i for i, row in enumerate(triple) if v in row) or 1
        for i in range(3):
            if bits in (1 << i, 7 ^ (1 << i), 7):
                requests[i].add(v)
        if bits.bit_count() == 2:
            requests[3].add(v)
    assert M <= requests[0]
    if len(requests[3]) > b:
        v = min((B & C)-A)
        requests[3].remove(v)
        requests[1].add(v)
        requests[2].add(v)
    assert len(requests[0]-P) <= b
    assert all(len(req) <= b for req in requests[1:])
    rows = triple + [choose(R-req, k, target, labels, e) for req in requests]
    assert all(not (row & req) for row, req in zip(rows[3:], requests))
    assert all(len(row) == k and label_sum(row, labels) == target for row in rows)
    assert len(set(map(frozenset, rows))) == 7
    # Test every pair of occurring signatures, also a signature paired with itself.
    types = {sum(1 << j for j, row in enumerate(rows) if v in row) for v in range(n)}
    assert all(p | q != 127 for p, q in product(types, repeat=2))
    print("k, n, z, g, eta, distinct supports:", k, n, z, g, eta, len(types))
    return g, eta


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cases = {instance(k, z) for k in range(2048, 2056) for z in (24, 25)}
    assert cases == set(product(range(2, 6), range(2)))
    print("All 16 parity layers and all 8 rounding cases passed")
