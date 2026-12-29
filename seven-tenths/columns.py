"""Construct columns for the six-triple lemma.

Bits encode incidences with X1, X2, X3, Y1, Y2, Y3, Z in order.
The finite tests supplement the proof in paper.tex.
"""
from itertools import product
import sys

X, Y, Z, ALL = 7, 56, 64, 127


def split(total, lower, upper):
    """Fill integer intervals up to the prescribed sum."""
    ans = list(lower)
    rem = total - sum(ans)
    assert rem >= 0
    for i, cap in enumerate(upper):
        assert cap >= ans[i]
        take = min(cap - ans[i], rem)
        ans[i] += take
        rem -= take
    assert rem == 0
    return ans


def supports():
    kinds = {X, Y}
    for i in range(3):
        xi, yi = 1 << i, 8 << i
        kinds.update([(Y-yi) | (X-xi), (Y-yi) | xi | Z, (X-xi) | Z])
    return kinds


def applicable(n, x, y, z):
    """Evaluate the four sufficient conditions using twice B."""
    if n < 1 or min(x, y, z) < 0 or 10*max(x, y, z) > 7*n:
        return False
    w = max(0, 3*y - 2*n)
    twice = 6*(n - w - x) - 3*(y - w)
    return ((z == 0 and twice >= 0)
            or twice - 2*z > 2
            or (2*twice > 3*n and z <= n-2)
            or (2*max(x, y, z) <= n and (n != 2 or x+y+z == 0)))


def realize(n, x, y, z):
    if not applicable(n, x, y, z):
        raise ValueError("Outside the sufficient conditions")
    w = max(0, 3*y - 2*n)
    p = (3*(y-w) + 1)//2
    v = n - w - p
    h = n - w - x
    sizes = [(p+i)//3 for i in range(3)]
    use = max(0, z-v)
    lower = [max(0, (a+use-h+1)//2) for a in sizes]
    second = split(use, lower, sizes)
    room = [h-a-use+2*b for a, b in zip(sizes, second)]
    third = split(z-use, [0]*3, room)
    cols = [Y]*w
    for i, (a, b, c) in enumerate(zip(sizes, second, third)):
        xi, yi = 1 << i, 8 << i
        cols.extend([(Y-yi) | (X-xi)] * (a-b))
        cols.extend([(Y-yi) | xi | Z] * b)
        cols.extend([(X-xi) | Z] * c)
    cols.extend([X] * (v-sum(third)))
    assert len(cols) == n
    for i, count in enumerate([x]*3 + [y]*3 + [z]):
        bit = 1 << i
        used = [j for j, mask in enumerate(cols) if mask & bit]
        assert len(used) >= count
        for j in used[count:]:
            cols[j] ^= bit
    return cols


def check(limit):
    if limit < 1:
        raise ValueError("Select a positive limit")
    kinds = supports()
    assert len(kinds) == 11
    allowed = {m for m in range(128) if any((m & t) == m for t in kinds)}
    assert all((u | v) != ALL for u, v in product(allowed, repeat=2))
    hits = orders = 0
    for n in range(1, limit+1):
        cap = 7*n//10
        for x, y in product(range(cap+1), repeat=2):
            # Also check the price rule at the largest permitted reply.
            if 2*x+y <= 2*n and x+2*y <= 2*n:
                twice = max(6*x+3*y-4*n, 6*x+12*y-10*n)
                paid = twice//2 if 2*twice >= n else 0
                assert applicable(n, x, y, min(cap, max(0, n-paid-2)))
                orders += 1
            for z in range(cap+1):
                if not applicable(n, x, y, z):
                    continue
                cols = realize(n, x, y, z)
                assert len(cols) == n and set(cols) <= allowed
                counts = [sum((mask >> i) & 1 for mask in cols) for i in range(7)]
                assert counts == [x]*3 + [y]*3 + [z]
                hits += 1
    print(len(allowed), "supports after deletions")
    print(hits, "realizations through n =", limit)
    print(orders, "ordered pairs checked against the price rule")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 28)
