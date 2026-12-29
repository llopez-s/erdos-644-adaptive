"""Finite checks for Changing the cell counts of covering triples.

Python 3.10+ without -O. These checks do not prove a large-k statement.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def masks(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]


def table(n, k, a, b, c):
    return (a, b, c, n-k-b-c, n-k-a-c, n-k-a-b, 3*k-2*n+a+b+c)


def enumerate_partitions():
    checked = 0
    for n in range(3, 10):
        for k in range((n+2)//3, n):
            full = (1 << n)-1
            by_table = Counter()
            slices = Counter()
            for a, b, c in product(masks(n, k), repeat=3):
                if a | b | c != full:
                    continue
                cells = (a & ~(b | c), b & ~(a | c), c & ~(a | b),
                         b & c & ~a, a & c & ~b, a & b & ~c, a & b & c)
                t = tuple(v.bit_count() for v in cells)
                assert t == table(n, k, *t[:3])
                by_table[t] += 1
                slices[t, cells[0]] += 1
            for t, count in by_table.items():
                x, y, z, p, q, r, w = t
                columns = (y+r, z+q, p+w)
                assert columns == (n-x-k, n-x-k, 2*k-n+x)
                assert r+q+w == k-x
                # Choose the column partition, then specify the top row.
                size = (comb(n-x, columns[0])*comb(n-x-columns[0], columns[1])
                        * comb(y+r, r)*comb(z+q, q)*comb(p+w, w))
                assert count == comb(n, x)*size
                for cell in masks(n, x):
                    assert slices[t, cell] == size
                    checked += 1
    print("Fixed-cell counts from enumerating triples", checked)


def check_masks():
    # A,B,C,X_A,X_B,X_C,T in this bit order.
    lines = (14, 21, 35, 73, 82, 100, 56)
    assert all(sum(x & l == x for l in lines) == 1 for x in masks(7, 2))
    assert all((u & v) for u, v in product(lines, repeat=2))
    req = {0: (8, 16, 32), 1: (8,), 2: (16,), 4: (32,),
           6: (72, 56), 5: (80, 56), 3: (96, 56), 7: (56,)}
    columns = set()
    for old, options in req.items():
        for forbidden in options:
            for new in range(0, 128, 8):
                if new & forbidden:
                    continue
                s = old | new
                assert any(s & l == 0 for l in lines)
                columns.add(s)
    for x, y in product(columns, repeat=2):
        assert x | y != 127
    print("Allowed columns and ordered pairs", len(columns), len(columns)**2)


def budgets():
    tested = exceptional = equal = 0
    for k in range(100, 261, 2):
        for b in range((3*k+5)//4, 5*k//6+1):
            q, g = k-b, 4*b-3*k
            for r in (0, k//33, k//10, k//8):
                for z in range(g+1):
                    n = k+b+r-z  # size of the union
                    if 2*n < 3*k or 20*n > 39*k:
                        continue
                    e = (r-z) % 2
                    v = g-e
                    if z > v:
                        continue
                    assert v >= 1
                    if v == 1:
                        assert (g, e) == (2, 1)
                        ds = [q+1]*3
                        exceptional += 1
                    else:
                        ds = [q+(v+i)//3 for i in range(3)]
                        assert sum(ds) == b-e
                    equal += z == g
                    assert (n-k-sum(ds)) % 2 == 0
                    ss = [(n-k-sum(ds))//2+d for d in ds]
                    cells = table(n, k, *ss)
                    assert min(cells) >= 1
                    assert sum(cells) == n
                    assert list(cells[3:6]) == ds
                    # Recompute requests by cell membership, not slack formulas.
                    loads = [0]*4
                    for count, mask in zip(cells, (1, 2, 4, 9, 10, 12, 7)):
                        for i in range(4):
                            if mask & (1 << i):
                                loads[i] += count
                    if v == 1:
                        loads[3] -= 1
                        loads[1] += 1
                        loads[2] += 1
                    assert max(loads) <= b
                    assert sum(b-x for x in loads[:3]) >= z
                    # First move at the two extreme singleton values.
                    middle = (3*(n-k)-k)//4
                    for x in (0, (n-k)//2):
                        tmp = table(n, k, x, middle, middle)
                        assert min(tmp[1:]) > 0
                    assert min(table(n, k, ss[0], middle, ss[2])) > 0
                    tested += 1
    print("Budget cases, exceptional repairs and equality", tested, exceptional, equal)


def bounded():
    count = 0
    for g in range(2, 501):
        minimum = 3*g + (3 if g % 4 < 2 else 1)
        allowed = []
        for t in range(g//2, g+2):
            e = (g+t) % 2
            if 2*t < g+1-e:
                continue
            r = 2*g+2*t+1-e
            if (r-g) % 2 == 0:
                r += 1
            allowed.append(r)
            count += 1
        assert min(allowed) == minimum
    print("Parity cases", count)


def frequencies():
    # Symmetrizing a prescribed trace. Count permutations via their
    # stabilizer index in the action on the union of the three sets.
    count = 0
    for n in range(2, 80):
        for h in range(n//2+1):
            for u in range(h+1):
                z = h-u
                assert comb(n, h)*comb(h, u) == comb(n, z)*comb(n-z, u)
                count += 1
    for d in range(1, 101):
        c = F(0)
        limit = F(d, 2*d+2)
        for i in range(1, 31):
            c = F(d, 4*d+2)*(1+2*c)
            assert c == limit*(1-F(2*d, 4*d+2)**i)
            assert F(1, 9+8*c) > F(d+1, 13*d+9) > F(1, 13)
    assert (F(1, 13)+F(1, 100))*10 < 1 < F(10, 9)
    print("Stabilizer indices and rational iterations", count, 3000)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the assertions active.")
    check_masks()
    enumerate_partitions()
    budgets()
    bounded()
    frequencies()
