"""Finite checks for Simultaneous traces and the excess over seven quarters.

Run using Python 3.10+ without -O. These checks do not prove a large-k result.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from random import Random


def masks(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]


def check_masks():
    # A,B,C,X_A,X_B,X_C,H in this bit order.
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


def table(n, sizes, singles):
    # The returned cells are A, B, C, BC, CA, AB, ABC.
    s = sum(singles)
    ds = tuple(n-k-s+a for a, k in zip(singles, sizes))
    t = (*singles, *ds, sum(sizes)-2*n+s)
    assert sum(t) == n
    for i, k in enumerate(sizes):
        assert k == singles[i]+sum(ds)-ds[i]+t[-1]
    return t


def check_margins():
    count = 0
    for t in product(range(5), repeat=7):
        n = sum(t)
        x, y, z, p, q, r, w = t
        a, b, c = x+q+r+w, y+p+r+w, z+p+q+w
        assert t == table(n, (a, b, c), t[:3])
        assert (r+q+w, y+z+p) == (a-x, n-a)
        assert (y+r, z+q, p+w) == (n-x-c, n-x-b, b+c-n+x)
        count += 1
    print("Unequal marginal checks", count)


def force(g):
    return g if g == 2 or g % 2 else g-1


def budgets():
    tested = exceptional = large_hole = 0
    for k in range(250, 452):
        for b in range((3*k+5)//4, (3*k+k//15)//4+1):
            q, g = k-b, 4*b-3*k
            for r in (2*g, 3*g+1, 4*g):
                for z in (0, 1, g-1, g, g+1, r, r+1):
                    n = k+b+r-z  # union size
                    e = (r-z) % 2
                    v = g-e
                    assert v >= 1
                    if v == 1:
                        assert (g, e) == (2, 1)
                        ds = [q+1]*3
                        exceptional += 1
                    else:
                        ds = [q+v%2, q+v//2, q+v//2]
                        assert sum(ds) == b-e
                    assert (n-k-sum(ds)) % 2 == 0
                    ss = [(n-k-sum(ds))//2+d for d in ds]
                    cells = table(n, (k,)*3, ss)
                    assert list(cells[3:6]) == ds
                    # Remove a fixed contribution on M and rebuild the target.
                    fixed = [((k+z+3*i+r) % 6) for i in range(7)]
                    sizes = tuple(k-fixed[i]-sum(fixed[3:])+fixed[3+i] for i in range(3))
                    residual = tuple(x-y for x, y in zip(cells, fixed))
                    assert min(residual) >= 1
                    assert table(n-sum(fixed), sizes, residual[:3]) == residual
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
                    assert 2*b-loads[0]-loads[1] >= force(g)-1
                    tested += 1
                    large_hole += z > g
    print("Trace budgets, repairs and holes above g", tested, exceptional, large_hole)


def count_steps():
    # Up to relabeling, W1 = B union P. Test all P_i in B, W_j on W1
    # and the least outside count satisfying the two required inequalities.
    tests = 0
    for s in range(1, 9):
        b = (1 << s)-1
        for p in range(1, min(5, s+1)):
            first = (1 << (s+p))-1
            q = first ^ b
            for pi in masks(s, p):
                ai = b ^ pi
                for inside in range(first+1):
                    if (inside & b).bit_count() < p:
                        continue
                    if (inside & ~pi).bit_count() < p:
                        continue
                    yj = b & ~inside
                    outside = max(0, p-((inside & b) & ~pi).bit_count())
                    wj = inside | (((1 << outside)-1) << (s+p))
                    assert (wj & ~(pi | q)).bit_count() >= p
                    l = max(first.bit_count(), wj.bit_count())
                    assert 2*(yj & ai).bit_count()-yj.bit_count() <= l+s-4*p
                    tests += 1
    print("Ordered set inequalities", tests)


def energy():
    rng = Random(644)
    tests = 0
    for h in range(1, 10):
        for s in (1, 2, 5, 11, 24):
            u = [tuple(rng.randrange(2) for _ in range(s)) for _ in range(2**h)]
            initial = F(sum(map(sum, u)), len(u))
            loss = F(0)
            least = s
            while len(u) > 1:
                nxt = []
                step = F(0)
                for x, y in zip(u[::2], u[1::2]):
                    sq = sum((a-b)**2 for a, b in zip(x, y))
                    step += sq
                    least = min(least, sq)
                    nxt.append(tuple(F(a+b, 2) for a, b in zip(x, y)))
                    tests += 1
                loss += step/(4*len(nxt))
                u = nxt
            assert loss == initial-sum(a*a for a in u[0])
            assert least*h <= 4*s
    # Compare rational and sqrt(2) coefficients independently.
    for den in range(1, 101):
        for num in range(den+1):
            x = F(num, den)
            lhs = (x*(2*x-1)+3*(1-x), -2*(1-x))
            rhs = (2*(x-1)**2+1, 2*(x-1))
            assert lhs == rhs
    print("Dyadic comparisons and square identities", tests, sum(range(2, 102)))


def rounding():
    for g in range(2, 100002):
        l = (3*force(g)+3)//4
        assert 4*(l-1) < 3*force(g) <= 4*l
        r = 2*g+2*l+(g % 2 == 0)
        assert 2*r >= 7*g
        assert 15*g <= g+4*r
        for s in (r-2, r-1, r):
            t = (s-2*g-((s-g) % 2 == 0))//2
            assert (4*t >= 3*force(g)) == (s == r)
    assert (F(9, 4)+F(43, 4*15))//1 == 2
    assert (F(9, 4)+F(43, 4*13))//1 == 3
    print("Parity cases", 100000)


def trial():
    rng = Random(644)
    p = 1024
    l = 3*p
    n = 1+isqrt(2*l*l)
    full = (1 << n)-1
    earlier = [0]
    tested = 0
    for _ in range(4):
        w = sum(1 << i for i in rng.sample(range(n), l))
        new = []
        for u, v in combinations_with_replacement(earlier, 2):
            allowed = w & ~(u | v)
            assert allowed.bit_count() >= p
            lo, hi = 0, n
            while hi-lo > 1:
                mid = (lo+hi)//2
                if (allowed & ((1 << mid)-1)).bit_count() < p:
                    lo = mid
                else:
                    hi = mid
            chosen = allowed & ((1 << hi)-1)
            assert chosen.bit_count() == p and not chosen & (u | v)
            new.append(chosen)
            tested += 1
        earlier.extend(new)
        earlier.append(full ^ w)
    print("One seeded four-round instance, pair obligations", tested)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the assertions active.")
    check_masks()
    check_margins()
    budgets()
    count_steps()
    energy()
    rounding()
    trial()
