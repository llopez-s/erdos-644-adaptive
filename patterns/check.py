"""Exact finite checks for the random Fano pattern calculation."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, permutations
from math import factorial, prod


def log_interval(x):
    """Enclose log x for x>=1 using positive powers of (x-1)/(x+1)."""
    t = Q(x-1, x+1)
    assert 0 <= t < 1
    s = sum(2*t**j/j for j in range(1, 100, 2))
    return s, s+2*t**101/(101*(1-t*t))


def multi(table):
    return factorial(sum(table.values())) // prod(factorial(i) for i in table.values())


def checks():
    labels = frozenset(range(1, 8))
    subs = [frozenset(c) for i in range(8) for c in combinations(labels, i)]
    lines = [c for c in subs if len(c) == 3 and not reduce(int.__xor__, c)]
    assert len(lines) == 7 and all(a & b for a in lines for b in lines)
    caps = [c for c in subs if not any(l <= c for l in lines)]
    assert all(any(c <= labels-l for l in lines) for c in caps)
    counts = [sum(len(c) == i for c in caps) for i in range(5)]
    assert len(caps) == 64 and counts == [1, 7, 21, 28, 7]
    group = []
    for a, b, d in permutations(labels, 3):
        g = [0, a, b, a ^ b, d, d ^ a, d ^ b, d ^ a ^ b]
        if len(set(g)) == 8:
            assert all(frozenset(g[x] for x in c) in caps for c in caps)
            group.append(g)
    assert len(group) == 168
    for s in subs[1:]:
        orbit = {frozenset(g[x] for x in s) for g in group}
        assert all(7*sum(x in a for a in orbit) == len(s)*len(orbit) for x in labels)
    print("Symbols by size", counts, "group size", len(group))
    tests = 0
    for weights in [(0, 0, 0, 0, 1), (0, 0, 0, 1, 4), (1, 2, 4, 8, 24),
                    (1, 4, 16, 64, 256), (0, 1, 2, 5, 32)]:
        table = {c: weights[len(c)] for c in caps}
        sizes = [sum(w for c, w in table.items() if x in c) for x in labels]
        assert len(set(sizes)) == 1
        size = multi(table)
        for subset in subs[1:]:
            p = Counter()
            for c, w in table.items():
                p[c & subset] += w
            assert multi(p)**7 >= size**len(subset)
            tests += 1
    print("Projection inequalities", tests)
    lo4, hi4 = log_interval(4)
    lo5, hi5 = log_interval(5)
    lo7, hi7 = log_interval(7)
    assert 7*lo5 > hi7+4*hi4
    gap = (2*lo7+lo4)/7 - (Q(5, 4)*hi5-lo4)
    assert gap > Q(12, 100)
    print("Certified endpoint gap above 0.12")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checks()
