"""Independent finite checks. Run python -IB -S -X utf8 check.py."""
from itertools import permutations, product, combinations
from collections import Counter


def check(ok):
    if not ok:
        raise ArithmeticError("failed check")


def planes():
    lines = [t for t in combinations(range(1, 8), 3) if t[0] ^ t[1] ^ t[2] == 0]
    return {frozenset(sum(1 << p[i-1] for i in t) for t in lines)
            for p in permutations(range(7))}


def systems(fano):
    triples = [x for x in range(128) if x.bit_count() == 3]
    disjoint = [sum(1 << j for j,b in enumerate(triples) if not a & b)
                for a in triples]
    spoils = [sum(1 << j for j,b in enumerate(triples) if (a & b).bit_count() >= 2)
              for a in triples]
    counts = Counter()
    found = set()

    def extend(available, selected, common, used, twice, independent):
        # Extend only with later triples meeting every earlier triple.
        counts[len(selected)] += 1
        if not common and twice == 127 and not independent:
            found.add(frozenset(selected))
        while available:
            bit = available & -available
            available -= bit
            i = bit.bit_length() - 1
            a = triples[i]
            extend(available & ~disjoint[i], selected + (a,), common & a,
                   used | a, twice | (used & a), independent & ~spoils[i])

    all_triples = (1 << len(triples)) - 1
    extend(all_triples, (), 127, 0, 0, all_triples)
    check(found == fano and len(found) == 30)
    print("Intersecting triple systems by size", sorted(counts.items()))
    print("Total", sum(counts.values()), "passing all hypotheses", len(found))


def matchings():
    # A colour mask encodes a subset of {0,1,2}.
    opposites = [(a,b) for a,b in product(range(8), repeat=2)
                 if not a or not b or (a == b and a.bit_count() == 1)]
    pairs = [3,12,5,10,9,6]  # 01/23, 02/13, 03/12
    # Alternative to the T count. A valid row gives every possible omission
    # at least 7/15 of total weight, which is impossible for n < 15k/8.
    # Enumerate relabellings. Count every high triple and every 4+-set
    # as allowed even if it is disjoint from another omission.
    allowed = set()
    for row in ((3,3,3,6,5,5,5), (2,2,2,3,3,3,2),
                (4,3,3,6,4,5,5), (2,2,1,3,3,2,2)):
        for low,high in product(set(permutations(row[:3])),set(permutations(row[3:]))):
            total = sum(row)
            check(15*sum(sorted(high)[:3]) >= 7*total)
            check(15*sum(sorted(row)[:4]) >= 7*total)
            allowed.add(sum(1 << (3*j+i) for j,p in enumerate(pairs)
                            for i in range(3) if 15*(low[i]+sum(high[q] for q in range(4)
                            if p & (1<<q))) >= 7*total))
    counts = Counter()
    for pat in product(opposites, repeat=3):
        colours = [x for part in pat for x in part]
        edges = [[p for p,c in zip(pairs, colours) if c & (1 << i)] for i in range(3)]
        if not all(edges):
            counts["absent"] += 1
            continue
        used = sum(c << (3*j) for j,c in enumerate(colours))
        if any(used & ~mask == 0 for mask in allowed):
            counts["weights"] += 1
            continue
        check(all(a == b != 0 for a,b in pat) and len({a for a,b in pat}) == 3)
        counts["plane"] += 1
    check(counts["plane"] == 6 and sum(counts.values()) == 18**3)
    print("Colour supports", dict(counts))


def example(fano):
    names = "123abcd"
    boundary = [sum(1 << names.index(x) for x in s) for s in
                ("1ab","1cd","2ac","2ad","3ac","3ad","bcd","123b")]
    copies = (1,2,1,2,2,1,2,4)
    check(all(a & b for a,b in product(boundary,repeat=2)))
    check(sum(copies) == 15)
    check(all(sum(c for c,a in zip(copies,boundary) if a & (1<<i)) == 7 for i in range(7)))
    best = max(len(plane.intersection(boundary)) for plane in fano)
    check(best == 4)
    print("Maximum number of exact lines at (15,8)", best)
    masks = [sum(1 << names.index(x) for x in s) for s in
             ("1ab","1cd","2ac","2bd","3ad","3bc","123b","123c","123d","bcd")]
    check(all(a & b for a,b in product(masks,repeat=2)))
    check(not any(all(any(line & mask == line for line in plane)
                      for mask in masks) for plane in fano))
    for m in range(1,101):
        copies = [m+1, 2*m-1, 2*m, m, 2*m, m, 2*m-1, 1, 1, 1]
        points = [a for a,c in zip(masks, copies) for _ in range(c)]
        sets = [{j for j,a in enumerate(points) if not a & (1<<i)} for i in range(7)]
        check(all(len(s) == 6*m+1 for s in sets))
        n = len(set.union(*sets))
        check(n == 11*m+2 and 6*n-11*len(sets[0]) == 1)
    print("Examples checked for m from 1 to 100")


if __name__ == "__main__":
    fano = planes()
    example(fano)
    matchings()
    systems(fano)
    print("PASS")
