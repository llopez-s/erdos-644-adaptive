"""Finite checks for Dense blocks in the seven-edge transversal problem.
Python 3.10+ and the standard library only. Run without -O.
The proof of the two theorems does not depend on these checks.
"""
from functools import lru_cache
from itertools import product
from random import Random


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part-1) & mask
    yield 0


@lru_cache(None)
def log_lower(num, den):
    """Integer lower bound on 2^30 times log(num/den), by a series."""
    assert num >= den > 0
    if num > 2*den:
        return log_lower(2, 1) + log_lower(num, 2*den)
    a, b = num-den, num+den
    return sum((2**31 * a**i)//(i*b**i) for i in range(1, 23, 2))


def fano():
    lines = (19, 28, 37, 42, 73, 70, 112)
    assert len({pair for line in lines for pair in subsets(line)
                if pair.bit_count() == 2}) == 21
    masks = [v for v in range(128) if all(v & z != z for z in lines)]
    assert len(masks) == 64
    assert all(v | w != 127 for v, w in product(masks, repeat=2))
    print("Line-free masks and ordered pairs:", len(masks), len(masks)**2)


def reverse():
    # Dimension three. Flip probability 1/q, p=2/q.
    words = range(8)
    sizes = [a.bit_count() for a in range(256)]
    members = [[x for x in words if a >> x & 1] for a in range(256)]
    checked = 0
    for q in (2, 3, 4, 5, 6, 9):
        weights = [[(q-1)**(3-(x ^ y).bit_count()) for y in words] for x in words]
        denom = 8*q**3
        rhs = [i**q * denom**2 for i in range(65)]
        for a, first in enumerate(members):
            row = [sum(weights[x][y] for x in first) for y in words]
            for b, second in enumerate(members):
                score = sum(row[y] for y in second)
                assert score**2 * 64**q >= rhs[sizes[a]*sizes[b]]
                checked += 1
    print("Two-function tests with rational noise:", checked)


def test_pattern(n, family, p):
    # All words in family have their complements in family.
    whole = (1 << n)-1
    q = whole ^ p
    f, s = p.bit_count(), q.bit_count()
    fibres = {}
    for z in family:
        fibres.setdefault(z & p, []).append(z & q)
    m = len(family)
    x = max(fibres, key=lambda a: len(fibres[a]))
    top = len(fibres[x])
    good = [a for a in fibres if len(fibres[a]) * 2**(f+1) >= m]
    assert 2*len(good)*top >= m
    y = min(good, key=lambda a: abs(f - 2*(x ^ a).bit_count()))
    gap = abs(f-2*(x ^ y).bit_count())
    assert gap**2 * 2**30 <= 2*f * log_lower(8*top*2**f, m)
    # Choose the four additions. Check mean and best sum by exact integers.
    traces = x, x ^ p, y, y ^ p
    sums = [0, 0]
    best = None
    for u in subsets(q):
        targets = u, u, u ^ q, u ^ q
        total = 0
        choices = []
        for i, (a, v) in enumerate(zip(traces, targets)):
            cost, word = min(((z & ~v).bit_count(), z) for z in fibres[a])
            sums[i//2] += cost
            total += cost
            choices.append(word | a)
        record = (total, choices)
        if best is None or record < best:
            best = record
    for val, card in zip(sums, (top, len(fibres[y]))):
        assert 2 * val**2 * 2**30 <= 4**s * s * log_lower(2**s, card)
    cost, (a, b, c, d) = best
    assert cost * 2**s <= sum(sums)
    assert (gap+2*cost)**2 * 2**30 <= 8*n * log_lower(8*2**n, m)
    # A two-point common core J, and two more points in F outside the cube.
    j = 3 << n
    edge = p | (3 << (n+2))
    a, b, c, d = (v | j for v in (a, b, c, d))
    r1, r2, r3 = (a & b) | (c & d), (a & c) | (b & d), (a & d) | (b & c)
    assert not r1 & edge
    assert (r2 ^ r3) & p == p
    k = edge.bit_count()
    assert 2*max(r2.bit_count(), r3.bit_count()) <= 4+f+gap+2*cost
    assert (r2.bit_count()+r3.bit_count()+(edge & ~(r2 | r3)).bit_count()
            <= 4+k+2*cost)
    # Use the exact minimum common integer capacity and build the two
    # maximal replies. Check all point pairs directly.
    extra = edge & ~(r2 | r3)
    budget = max(r2.bit_count(), r3.bit_count(),
                 (r2.bit_count()+r3.bit_count()+extra.bit_count()+1)//2)
    while extra:
        low = extra & -extra
        if r2.bit_count() < budget:
            r2 |= low
        else:
            r3 |= low
        extra ^= low
    assert max(r2.bit_count(), r3.bit_count()) <= budget
    ground = (1 << (n+4))-1
    rows = a, b, c, d, edge, ground ^ r2, ground ^ r3
    points = [1 << i for i in range(n+4)]
    for v, w in product(points, repeat=2):
        assert any(not row & (v | w) for row in rows)


def orientations():
    cases = 0
    test_pattern(0, {0}, 0)
    cases += 1
    for n in range(1, 5):
        h = 2**(n-1)
        for mask in range(1, 1 << h):
            fam = {x for x in range(h) if mask >> x & 1}
            fam |= {x ^ (2*h-1) for x in fam}
            for p in range(2*h):
                test_pattern(n, fam, p)
                cases += 1
    print("Exhaustive complement-closed families with marked coordinates:", cases)
    rand = Random(644)
    for n in range(5, 11):
        u = 2**n-1
        for _ in range(80):
            fam = set(rand.sample(range((u+1)//2), rand.randrange(1, (u+3)//2)))
            fam |= {x ^ u for x in fam}
            test_pattern(n, fam, rand.randrange(u+1))
    print("Additional seeded tests in dimensions 5 through 10:", 480)


def constants():
    # Regression: f=1000, s=4000, rho=2^-9 in an earlier draft.
    # After scaling, (1+4 sqrt(5/6))^2 exceeds 20.
    assert 5*10**2 > 6*9**2
    assert (10+4*9)**2 > 20*10**2
    assert 27*36 < 10**3             # (3/4) 36^(1/3) < 5/2
    assert 5**3 * 4 < 8**3           # (5/2) 2^(2/3) < 4
    assert 36 * 3**3 < 10**3         # (5/2) (1/36)^(1/3) > 3/4
    print("Rounding-free comparisons and regression test passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    fano()
    reverse()
    orientations()
    constants()
