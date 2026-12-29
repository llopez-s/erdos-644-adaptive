"""Fixed union checks. Python 3.10+ without -O. No third-party packages.
These tests do not verify the asymptotic Frankl--Rodl theorem.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


def layer(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]


def fano():
    lines = (19, 28, 37, 42, 73, 70, 112)
    assert all(sum(x & l == x for l in lines) == 1 for x in layer(7, 2))
    good = [x for x in range(128) if all(x & l != l for l in lines)]
    assert all((x | y) < 127 for x, y in product(good, repeat=2))
    assert len(good) == 64
    print("Line-free masks and ordered pairs:", len(good), len(good)**2)


def sizes():
    count = prelim = 0
    for k in range(50, 401):
        for b in range((3*k+5)//4, 17*k//20+1):
            q, g = k-b, 4*b-3*k
            for j in range(q+1):
                m = 2*(k-j)
                s = b-j
                e = s % 2
                delta = g+q-j
                d = delta-2*e
                L = (s-e, s-e, s-d)
                assert delta == 3*b-2*k-j and delta >= 3*e and d >= e
                assert L[2] == 2*(k-b)+2*e
                assert sum(L) == m and min(L)*4 >= k
                assert all(l % 2 == 0 for l in L)
                assert k <= m <= 2*k
                assert m <= 4*(L[1]+L[2]) and 8*min(L) >= m
                assert 2*b-j-2*e > b+k//100
                count += 1
        for r in range(k//100+1):
            i, b = (k-r)//2, 17*k//20+1
            assert k-i <= b and 2*k-i+r+3 <= 2*b and 2*(k-i) >= k+r
            prelim += 1
    print("Integer parameter cases and preliminary bounds:", count, prelim)


def rectangles():
    rng = Random(644)
    checked = [0, 0]
    for m in (6, 8, 10):
        N = (1 << m)-1
        R = layer(m, m//2)
        for t in range(2):
            family = set(R) if t == 0 else {x for x in R if rng.randrange(3)}
            family |= {N ^ x for x in family}
            actual = Counter()
            links = {}
            for A, B in product(family, repeat=2):
                P, u = A ^ B, A & B
                assert m-P.bit_count() == 2*u.bit_count()
                links.setdefault((P, u), []).append(A & P)
            for (P, u), fibre in links.items():
                a = m-P.bit_count()
                if not a:
                    continue
                for x, y in product(fibre, repeat=2):
                    b, c = 2*(x & y).bit_count(), (x ^ y).bit_count()
                    if not b or not c:
                        continue
                    assert a+b+c == m
                    A, B = u | x, u | (P ^ x)
                    C, D = N ^ (u | (P ^ y)), N ^ (u | y)
                    assert {A, B, C, D} <= family
                    masks = ((A & B, C & D), (A & C, B & D), (A & D, B & C))
                    for (left, right), size in zip(masks, (a, b, c)):
                        assert not left & right
                        assert 2*left.bit_count() == 2*right.bit_count() == size
                    assert (A & B) | (C & D) == N ^ P
                    assert (A & C) | (B & D) == P ^ x ^ y
                    assert (A & D) | (B & C) == x ^ y
                    actual[a,b,c] += 1
                    checked[t] += 1
            if t == 0:
                for a in range(2, m-3, 2):
                    for b in range(2, m-a, 2):
                        c = m-a-b
                        target = comb(m, a)*comb(m-a, b)
                        for w in (a, b, c):
                            target *= comb(w, w//2)
                        assert target == actual[a,b,c]
    print("Oriented quadruples, full and punctured:", *checked)


def requests():
    rng = Random(773)
    cases = admitted = 0
    for n in range(4, 10):
        for k in range((n+1)//2, n):
            K = layer(n, k)
            for b in range(1, n-k+1):
                S = layer(n, b)
                for trial in range(4):
                    H = set(K) if trial == 0 else {x for x in K if rng.randrange(4)}
                    if all(any(not x & s for x in H) for s in S):
                        admitted += 1
                        assert len(H)*comb(n-b, k) >= len(K)
                    classes, used = Counter(), Counter()
                    for A, B in product(K, repeat=2):
                        J, N = A & B, A ^ B
                        if k-J.bit_count() < b:
                            continue
                        for s in S:
                            if s & A == s and not s & B:
                                classes[J, N] += 1
                                if A in H and B in H:
                                    used[J, N] += 1
                    assert sum(classes.values()) == len(K)*comb(k, b)*comb(n-b, k)
                    sparse = set()
                    for (J, N), nt in classes.items():
                        m = N.bit_count()
                        assert nt == comb(m, m//2)*comb(m//2, b)
                        count = sum((x & J == J and x & N == x ^ J and
                                     (x ^ N) in H) for x in H)
                        assert used[J, N] == count*comb(m//2, b)
                        # Finite proxy threshold of two thirds.
                        if 3*used[J, N] < 2*nt:
                            sparse.add((J, N))
                    bad = sum(s & A == s and any(not B & s and (A & B, A ^ B) in sparse
                              for B in H) for A in H for s in S)
                    exceptional = sum(used[key] for key in sparse)
                    assert bad <= exceptional
                    assert 3*exceptional <= 2*sum(classes.values())
                    cases += 1
    print("Sampling checks, with and without coverage:", admitted, cases-admitted)


if __name__ == "__main__":
    fano()
    sizes()
    rectangles()
    requests()
