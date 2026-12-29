"""Exhaust all nonempty uniform families on up to six labelled points."""
from itertools import combinations
from argparse import ArgumentParser


def subsets(n, j):
    return [sum(1 << i for i in I) for I in combinations(range(n), j)]


def tally(n, k):
    edges = subsets(n, k)
    end = 1 << len(edges)
    # A family is a mask of the possible edges. A point set meets all
    # members iff its disjointness mask is disjoint from the family.
    tests = []
    cores = {}
    for t in range(1, n-k+2):
        tests.extend((t, sum(1 << i for i, e in enumerate(edges) if not e & cover))
                     for cover in subsets(n, t))
        cores[t] = []
        for core in subsets(n, t+k-1):
            sizes = [(e & ~core).bit_count() for e in edges]
            over = [sum(1 << i for i, size in enumerate(sizes) if size > b)
                    for b in range(k+1)]
            cores[t].append((end-1-over[0], over))

    good = bytearray(end)
    valid = checked = tight = 0
    for family in range(1, end):
        small = family.bit_count() <= 7
        if not small:
            # Every seven members lie in some one-edge deletion.
            remaining = family
            while remaining:
                bit = remaining & -remaining
                if not good[family ^ bit]:
                    break
                remaining ^= bit
            if remaining:
                continue
        tau = next(t for t, miss in tests if not family & miss)
        if small and tau > 2:
            continue
        valid += 1
        good[family] = 1
        # The elementary inequality u >= (tau-1)/k suffices at these
        # sizes. The fractional bound increases with u for k >= 1.
        B = tau-1
        if tau*(12*B+8*k) > (17*k+15)*B+8*k:
            raise ArithmeticError(("fractional shortcut insufficient", n, k, family))
        for inside, over in cores[tau]:
            if not inside & family:
                continue
            b = 0
            while over[b] & family:
                b += 1
            bound = (9*k+8*b+15)//12
            if tau > bound:
                raise ArithmeticError(("core bound", n, k, family, tau, b))
            checked += 1
            tight += tau == bound
    return end-1, valid, checked, tight


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, choices=range(1, 7), default=6)
    limit = parser.parse_args().limit
    total = [0]*4
    print("n, k, families, P7, eligible cores, equalities")
    for n in range(1, limit+1):
        for k in range(1, n+1):
            values = tally(n, k)
            print(n, k, *values)
            total = [u+v for u, v in zip(total, values)]
    print("Total:", *total)
    if limit == 6 and total != [1116459, 612233, 7837033, 287]:
        raise ArithmeticError(total)
