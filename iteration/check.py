"""Arithmetic and construction checks for Repeated coverage.

Python 3.10+ without -O. No third-party packages. These finite checks
do not establish the concentration or supersaturation arguments.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def layer(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]


def fano():
    # A, B, C, D, F, G, H have bits 0 through 6.
    lines = (19, 28, 37, 42, 73, 70, 112)
    assert all(sum(x & l == x for l in lines) == 1 for x in layer(7, 2))
    good = [x for x in range(128) if all(x & l != l for l in lines)]
    assert all((x | y) < 127 for x, y in product(good, repeat=2))
    assert len(good) == 64
    for j in (0, 15, 3, 12, 5, 10, 9, 6):
        # Membership mask among the three unions of opposite pairs.
        d = sum((bool(j & x == x or j & (15 ^ x) == 15 ^ x) << i)
                for i, x in enumerate((3, 5, 9)))
        assert d == {0: 0, 15: 7, 3: 1, 12: 1,
                     5: 2, 10: 2, 9: 4, 6: 4}[j]
        for a in range(8):
            assert (j | (a << 4) in good) == (not (a & d) and a != 7)
    print("Line-free masks and ordered pairs", len(good), len(good)**2)


def groups(m, d):
    w = m//2
    c = (2*d+1)*m//(6*d+2)
    a = w-c
    assert (3*d+1)*a >= d*w and 0 <= a <= w
    return c, [{(i*a+j) % w for j in range(a)} for i in range(3*d+1)]


def repairs():
    cases = losses = 0
    rng = Random(644)
    for m in range(8, 205, 2):
        for d in range(1, 11):
            c, rows = groups(m, d)
            w = m//2
            assert F(2*d+1, 6*d+2) > F(1, 3)
            assert all(len(row) == w-c for row in rows)
            freq = Counter(x for row in rows for x in row)
            assert all(freq[x] >= d for x in range(w))
            for bad_all in (True, False):
                # On W choose either the most destructive legal update
                # or a random subset of the planned row plus past losses.
                counts = Counter()
                missed = set()
                for row in rows + [set()]:
                    actual = missed.copy()
                    if not bad_all:
                        actual.update(x for x in sorted(row) if rng.getrandbits(1))
                    loss = row - actual
                    assert not missed & loss
                    assert len(actual) <= w
                    counts.update(actual)
                    missed.update(loss)
                    losses += len(loss)
                assert all(counts[x] >= d for x in range(w))
                cases += 1
    print("Cyclic plans checked and missed occurrences repaired", cases, losses)


def small_orientations():
    # Exhaust every complement-closed family of half-sets on six points
    # and for one Y and Q in each, try every ordering of W.
    # Choose the closest admissible orientation in each step. Finite
    # coverage is guaranteed, a large common set is not.
    from itertools import permutations
    m = 6
    half = layer(m, 3)
    reps = [x for x in half if x & 1]
    cases = 0
    for mask in range(1, 1 << len(reps)):
        r0 = [x for i, x in enumerate(reps) if mask >> i & 1]
        r = r0 + [63 ^ x for x in r0]
        y = r0[0]
        q = next(x for x in layer(m, 2) if x & y == x)
        for perm in permutations(i for i in range(m) if not y >> i & 1):
            for d in (1, 2):
                c, pattern = groups(m, d)
                assert c == 2
                ys = [q | sum(1 << perm[j] for j in group) for group in pattern]
                a = [y]*d
                loss = 0
                for target in ys + [y]:
                    x = min((z for z in r if z & loss == loss),
                            key=lambda z: ((z ^ target).bit_count(), z))
                    a.append(x)
                    loss |= target & ~x & ~y
                assert len(a) == 4*d+2
                assert all(sum(x >> i & 1 for x in a) >= d for i in range(m))
                cases += 1
    print("Complement-closed families and runs", (1 << len(reps))-1, cases)


def projection():
    # Count the two experiments in the restricted Frankl--Rodl step
    # before imposing membership in any family. Conditional laws at a
    # fixed z are compared using exact ordered-pair counts.
    total = 0
    for m in (8, 10, 12):
        h = layer(m, m//2)
        for u in range(3, m):
            U = (1 << u)-1
            for l in range(2, u+1, 2):
                pairs = Counter((x & U).bit_count() for x in h for y in h
                                if (x ^ y) & ~U == 0 and (x ^ y).bit_count() == l)
                for z in range(m//2+1):
                    if z > u or z < l//2 or u-z < l//2 or m//2-z > m-u:
                        assert not pairs[z]
                        continue
                    a = comb(u, z)*comb(m-u, m//2-z)*comb(z, l//2)*comb(u-z, l//2)
                    b = (comb(u, l)*comb(l, l//2)*comb(u-l, z-l//2)
                         * comb(m-u, m//2-z))
                    assert a == b == pairs[z]
                    total += 1
                assert sum(pairs.values()) == comb(u, l)*comb(l, l//2)*comb(m-l, (m-l)//2)
    print("Feasible conditional counting identities", total)


def balanced_blocks():
    total = 0
    for a in range(2, 202, 2):
        assert comb(a, a//2)*(a+1) >= 2**a
        for z in range((a+2)//3, a//2+1):
            # A common set of density at least 1/3 forces such a block.
            # Its residual coordinates have the same count in every extension.
            assert 4*(a//2-z) <= a-z
            total += 1
    print("Balanced block restrictions", total)


def recurrence():
    sizes = 0
    for k in range(20, 240):
        for b in range((3*k+5)//4, 4*k//5+1):
            q, g = k-b, 4*b-3*k
            for t in range(q+1):
                j = q-t
                m, s = 2*(k-j), b-j
                e = s % 2
                delta = g+t
                l = (s-e, s-e, s-delta+2*e)
                assert delta == 3*s-m >= 2
                assert all(x > 0 and x % 2 == 0 for x in l)
                assert sum(l) == m and m == 2*b+2*t
                assert tuple(b-j-x for x in l) == (e, e, delta-2*e)
                assert t + delta-e+1 >= g+2*t
                sizes += 1
    steps = 0
    for d in range(1, 101):
        p = 4*d+2
        a = F(0)
        fixed = F(d, 2*d+2)
        for i in range(1, 31):
            a = F(d, p)*(1+2*a)
            assert a == fixed*(1-F(2*d, p)**i)
            assert 1/(5+8*a) > F(d+1, 9*d+5) > F(1, 9)
            steps += 1
        assert F(d, p)*(1+2*fixed) == fixed
    assert (F(1, 9)+F(1, 90))*6 < 1 < F(6, 5)
    print("Integer parameter cases and exact iterations", sizes, steps)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the assertions active.")
    fano()
    repairs()
    small_orientations()
    projection()
    balanced_blocks()
    recurrence()
