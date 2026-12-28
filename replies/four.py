"""Exact three-block cost of all transversal pairs of four finite sets.

Use four.py n1 n2 ... n14, in increasing order of the four-bit incidence
number (A, B, R, S have weights 1, 2, 4, 8). Empty common intersection.
With --test, compare the formula with a direct search on small graphs.
"""
import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import ceil

MASKS = tuple(range(1, 8))
PRICES = tuple(sorted(set(w for p in ((1,0,0), (1,1,0), (1,1,1), (2,1,1))
                          for w in permutations(p))))
ORDER = (14, 13, 11, 7, 1, 2, 4, 8, 3, 12, 5, 10, 9, 6)
PARTNERS = tuple((i, j) for i, j in combinations(range(14), 2)
                 if ORDER[i] | ORDER[j] == 15)


@cache
def compatible(options, neighbours):
    return tuple(m for m in options if all(m & n for n in neighbours))


@cache
def upward(universe):
    """The universe itself must be upward closed."""
    return tuple(f for r in range(1, len(universe)+1) for f in combinations(universe, r)
                 if all(j in f for i in f for j in universe if i & j == i))


@cache
def rectangles(left, right):
    """All maximal compatible pairs, by mutual extension."""
    out = []
    for first in upward(left):
        second = compatible(right, first)
        if compatible(left, second) == first:
            out.append((first, second))
    return tuple(out)


@cache
def price(options):
    return tuple(min(sum(w[j] for j in range(3) if m & (1 << j)) for m in options)
                 for w in PRICES)


def groups():
    # The four triples are indexed by their missing bit.
    for t in product(upward(MASKS), repeat=4):
        if any(compatible(x, y) != x for x, y in combinations(t, 2)):
            continue
        singles = tuple(compatible(MASKS, x) for x in t)
        doubles = [compatible(singles[i], t[j]) for i, j in
                   ((0,1), (2,3), (0,2), (1,3), (0,3), (1,2))]
        pairs = tuple(rectangles(doubles[i], doubles[i+1]) for i in (0, 2, 4))
        yield t + singles, pairs


def counts_for(sets):
    """Convert four iterables of labels to the public 14-count format."""
    if len(sets) != 4:
        raise ValueError("Four sets required")
    labels = {}
    for i, edge in enumerate(sets):
        for point in edge:
            labels[point] = labels.get(point, 0) | (1 << i)
    if 15 in labels.values():
        raise ValueError("The four sets have a common point")
    return tuple(sum(t == j for t in labels.values()) for j in range(1, 15))


def active(counts):
    if len(counts) != 14 or any(type(x) is not int or x < 0 for x in counts):
        raise ValueError("Fourteen nonnegative integer counts required")
    n = [counts[t-1] for t in ORDER]
    used = {h for i, j in PARTNERS if n[i] and n[j] for h in (i, j)}
    return tuple(x if i in used else 0 for i, x in enumerate(n))


def optimum(counts):
    """Return (fractional optimum as a Fraction, exact integer optimum)."""
    n = active(counts)
    # All ten possible denominators divide twelve.
    best = 12 * sum(n)
    if best == 0:
        return Fraction(0), 0
    units = [12 // sum(w) for w in PRICES]
    for head, options in groups():
        base = tuple(sum(x*y for x, y in zip(n[:8], col))
                     for col in zip(*map(price, head)))
        if any(b*s >= best for b, s in zip(base, units)):
            continue
        # Collapse identical contributions for this particular input.
        costs = []
        for i, pairs in enumerate(options):
            a, b = n[8+2*i:10+2*i]
            costs.append({tuple(a*x+b*y for x, y in zip(price(U), price(V)))
                          for U, V in pairs})
        for r, s, t in product(*costs):
            load = 0
            for j in range(10):
                load = max(load, units[j]*(base[j]+r[j]+s[j]+t[j]))
                if load >= best:
                    break
            best = min(best, load)
    return Fraction(best, 12), (best+11)//12


def direct(sets):
    """Independent subset search for the integer optimum, on small examples."""
    vertices = sorted(set.union(*sets))
    edges = [pair for pair in combinations(vertices, 2)
             if all(e.intersection(pair) for e in sets)]
    for cap in range(len(vertices)+1):
        possible = {frozenset(pair for pair in edges if set(pair) <= set(subset))
                    for subset in combinations(vertices, cap)}
        if any(len(x | y | z) == len(edges) for x, y, z in product(possible, repeat=3)):
            return cap
    raise AssertionError("Full ground set failed")


def symmetric(a, g, delta, u, v, z):
    f = a-g
    sizes = {3: a+f+delta, 13: f+u, 14: f+v, 1: u, 2: v, 12: z,
             5: a-u, 9: a-u, 6: a-v, 10: a-v, 4: a+delta-z, 8: a+delta-z}
    return tuple(sizes.get(t, 0) for t in range(1, 15))


def test():
    groups_seen = systems = 0
    for head, (x, y, z) in groups():
        groups_seen += 1
        systems += len(x)*len(y)*len(z)
        assert all(compatible(head[i], head[j]) == head[i]
                   for i, j in PARTNERS if j < 8)
    assert (groups_seen, systems) == (6071, 296951)
    print("Triple choices", groups_seen, "systems", systems)
    small = ((1,), (1,2,4,8), (1,14), (3,12,3,12), (3,5,6,9,10,12),
             (1,2,4,8,7,11,13,14), (3,3,6,9,13,14), (7,11,13,14))
    for labels in small:
        sets = [{i for i, lab in enumerate(labels) if lab & (1 << j)} for j in range(4)]
        b, m = optimum(counts_for(sets))
        assert ceil(b) == m == direct(sets), (labels, b, m)
    for z, value in ((6, 49), (7, Fraction(199, 4)), (13, Fraction(217, 4))):
        assert optimum(symmetric(13, 3, 0, 0, 0, z)) == (value, ceil(value))
    assert optimum(symmetric(3, 1, 0, 3, 0, 0))[1] == 11
    try:
        counts_for([{0}]*4)
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted a common point")
    print("Direct subset checks", len(small), "special cases", 4, "passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", type=int, nargs="*")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        test()
    if args.counts or not args.test:
        if len(args.counts) != 14 or min(args.counts) < 0:
            parser.error("Supply fourteen nonnegative counts, or --test.")
        frac, integer = optimum(args.counts)
        print("Fractional optimum", frac, "integer optimum", integer)
