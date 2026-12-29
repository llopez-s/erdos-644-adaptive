"""Reproduce the projection and the exact-intersection step on finite families.

No imports from check.py. Integers used as bit masks in small().
"""
from itertools import combinations
from math import comb


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def masks(V, n):
    return [sum(c) for c in combinations(
        [1 << i for i in range(V.bit_length()) if (V >> i) & 1], n)]


def small():
    n, k, i, r, t = 8, 3, 1, 1, 2
    d, M, D = k-i, n-k-t, k-i+r-t
    V = (1 << n)-1
    # Use a fixed sparse covering family. For each U, choose once and
    # never change the choice when the partition varies.
    edges = [X for X in masks(V, k) if (X & 15).bit_count() != 1]
    witness = {}
    for u in masks(V, k+r):
        hits = [X for X in edges if X & u == X]
        require(hits, ("missing witness", u))
        witness[u] = min(hits)
    H = set(witness.values())
    tested = favorable = projected = count = 0
    for I in masks(V, i):
        for Q in masks(V ^ I, d):
            link = [x for x in H if I & x == I and not x & Q]
            for T in masks(V ^ I ^ Q, t):
                L = V ^ I ^ Q ^ T
                F = {x & L for x in link}
                for J in masks(L, D):
                    U = I | J | T
                    X = witness[U]
                    tested += 1
                    projected += J in F
                    if not (U & ~X & ~T):
                        favorable += 1
                        require(X & L == J and J in F, ("omissions", U, J))
                if sum(x.bit_count() == D for x in F) <= 1:
                    continue
                chosen = False
                for R in masks(L, r):
                    traces = {x & R: x for x in link}
                    if len(traces) != (1 << r):
                        continue
                    chosen = True
                    Y = witness[I | Q | R]
                    S = masks(R & Y, (I & ~Y).bit_count())[0]
                    require((traces[S] & Y).bit_count() == i, ("pair", I, Q, R))
                    count += 1
                require(chosen, ("no shattered point", I, Q, T))
    require(comb(k+r, r)*favorable == comb(t, r)*tested, "conditional probability")
    require(projected >= favorable and count > 0 and M == 3, "projected count")
    print("Partition and trace trials:", tested, "favorable:", favorable,
          "distinct projected hits:", projected, "shattering tests:", count)


def four_points():
    n, k, i, r, t = 41, 15, 1, 4, 10
    m, d = n-k, k-i
    M, D = m-t, d+r-t
    target = lambda h: comb(k+r, r)*sum(comb(h, j) for j in range(r))
    require(comb(m, d) < target(m), "earlier inequality")
    require(comb(M, D)*comb(t, r) > target(M), "new inequality")
    # H consists of all 15-sets avoiding the first four points of T.
    # Every 19-set contains one. All 8-sets in L are projected traces.
    I = {0}
    Q = set(range(1, 15))
    T = set(range(15, 25))
    free = T - set(range(15, 19))
    L = set(range(25, 41))
    R = set(range(25, 29))
    traces = {}
    for J in combinations(sorted(L), D):
        X = I | free | set(J)
        require(len(X) == k and not X & Q and X & L == set(J), "projection")
        traces[frozenset(X & R)] = X
    require(len(traces) == 1 << r, "shattering")
    checked = 0
    for y in combinations(sorted(I | Q | R), k):
        Y = set(y)
        for mask in combinations(sorted(R & Y), len(I-Y)):
            X = traces[frozenset(mask)]
            require(len(X & Y) == i, ("four-point trace", X, Y))
            checked += 1
    print("Four-point trace. Old and projected ratios:",
          (comb(m, d), target(m)), (comb(M, D)*comb(t, r), target(M)),
          "choices tested:", checked)


if __name__ == "__main__":
    small()
    four_points()
