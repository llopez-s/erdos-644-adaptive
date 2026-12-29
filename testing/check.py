"""Checks for Testing earlier replies at bounded excess.

Run with Python 3.10+ without -O. These finite checks are not a proof of
the asymptotic statement.
"""
from itertools import combinations, product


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


def costs():
    total = repairs = 0
    for g in range(2, 1002, 2):
        q = 2*g + 11
        k = 4*q + g
        b = k-q
        for r in range(4*g-2, 4*g+3):
            n = k+b+r
            for z in (0, 1, g-1, g, g+1, 2*g, r-1, r):
                e = (r-z) % 2
                ds = [q+e, q+g//2, q+g//2]
                d = sum(ds)
                w = 3*k-n+z-d
                s = n-z-k-d
                assert w % 2 == s % 2 == 0
                cells = [s//2+x for x in ds]+ds+[w//2]
                assert min(cells) >= 1 and sum(cells) == n-z
                original = (1, 2, 4, 6, 5, 3, 7)
                for i in range(3):
                    assert sum(m for m, u in zip(cells, original) if u & (1 << i)) == k
                # Explicit cell demands for X1, X2, X3 and H.
                masks4 = (1, 2, 4, 9, 10, 12, 7)
                loads = [sum(m for m, u in zip(cells, masks4) if u & (1 << i))
                         for i in range(4)]
                if e:
                    # Change one (2,3) point from X1,H to X1,X2,X3.
                    assert cells[3] > 0
                    loads[1] += 1
                    loads[2] += 1
                    loads[3] -= 1
                    repairs += 1
                assert loads == [b-g+e, b, b, b]
                assert loads[0]+g-1 <= b
                total += 1
    print("New capacity cases and odd repairs", total, repairs)


def finite_bound(r, s):
    f = 2
    for _ in range(s):
        f = 2+r*f
    return f


def longest(n, r, s):
    # Enumerate admissible lists of T_i, without fixing D_j in advance.
    # Each D_j can be chosen independently once the list is fixed.
    choices = [x for x in range(1 << n) if x.bit_count() <= s]
    tests = [x for x in range(1 << n) if x.bit_count() <= r]
    all_d = (1 << len(tests))-1
    # Bit j encodes whether D=tests[j] can witness a prescribed pair (x,y).
    ok = {(x, y): sum(1 << j for j, d in enumerate(tests) if x & d & ~y)
          for x in choices for y in choices}
    seen = 0

    def extend(ts, possible):
        nonlocal seen
        seen += 1
        m = len(ts)
        assert m <= finite_bound(r, s)
        best = m
        for t in choices:
            now = []
            valid = all_d
            for x, before in zip(ts, possible):
                if not (valid & before):
                    break
                now.append(valid & before)
                valid &= ok[x, t]
            else:
                best = max(best, extend((*ts, t), (*now, all_d)))
        return best
    result = extend((), ())
    return result, seen


def examples():
    total = 0
    for n in range(1, 4):
        for r, s in product(range(n+1), repeat=2):
            best, seen = longest(n, r, s)
            total += seen
            assert best <= finite_bound(r, s)
            if r*s == 0:
                assert best == 2
    print("Exhaustive admissible T lists", total)


def rounding():
    checked = 0
    for k in range(1000, 2000):
        base = (3*k+5)//4
        for b in range(base, base+100):
            g = 4*b-3*k
            assert g >= 2
            delta = 1+k%2
            assert k%2 == g%2
            limit = 4*g+delta
            for r in range(limit-3, limit+4):
                allowed = any(r >= 2*g+2*t+1-(g+t)%2+((r-g) % 2 == 0)
                              for t in range(g, g+4))
                assert allowed == (r >= limit)
                if allowed:
                    n = k+b+r
                    assert 17*g <= 4*n-7*k-4*delta
                    assert b <= (3*17*k+(4*n-7*k-4*delta))//68
                checked += 1
        a, rem = divmod(k, 4)
        g = 4*base-3*k
        at_least = k+base+4*g+1+k%2
        if rem == 0:
            assert at_least == 7*a+18 and base == 3*a+1
        if rem == 1:
            assert at_least == 7*a+25 and base == 3*a+2
        if rem == 2:
            assert at_least == 7*a+13 and base == 3*a+2
        if rem == 3:
            assert at_least == 7*a+20 and base == 3*a+3
    print("Rounding checks", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the assertions active.")
    check_masks()
    costs()
    examples()
    rounding()
