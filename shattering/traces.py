"""Independent finite experiments for the prescribed intersection lemma.

Subsets of [0,n) are bit masks. This file imports nothing from check.py.
"""
from itertools import combinations
from math import comb


def masks(V, s):
    points = [1 << i for i in range(V.bit_length()) if V & (1 << i)]
    return [sum(c) for c in combinations(points, s)]


def witness(V, H, k, i, r):
    """Follow Lemma 2, testing every available Y inside the selected U."""
    d = k - i
    m = V.bit_count() - k
    limit = sum(comb(m, j) for j in range(r))
    for I in masks(V, i):
        for Q in masks(V ^ I, d):
            link = [X for X in H if (X & I) == I and not X & Q]
            if len(link) <= limit:
                continue
            for D in masks(V ^ I ^ Q, r):
                traces = {X & D: X for X in link}
                if len(traces) != (1 << r):
                    continue
                U = I | Q | D
                count = 0
                for Y in H:
                    if Y & ~U:
                        continue
                    missing = (I & ~Y).bit_count()
                    for S in masks(Y & D, missing):
                        X = traces[S]
                        if (X & Y).bit_count() != i:
                            raise ValueError((V, H, i, I, Q, D, X, Y))
                        count += 1
                if count:
                    return count
                raise ValueError("No compatible Y and trace")
            raise ValueError("No shattered D")
    raise ValueError("No link above the threshold")


def small_families():
    families = instances = choices = 0
    for n in range(1, 7):
        V = (1 << n) - 1
        for k in range(1, n + 1):
            m = n - k
            sets = masks(V, k)
            if len(sets) > 15:
                continue
            families += 1 << len(sets)
            for r in range(m + 1):
                threshold = comb(k + r, r) * sum(comb(m, j) for j in range(r))
                targets = [k - d for d in range(1, min(m, k) + 1)
                           if comb(m, d) > threshold]
                if not targets:
                    continue
                # A family encoded by h covers W iff h has a bit in its list.
                requirements = [sum(1 << j for j, X in enumerate(sets) if X & W == X)
                                for W in masks(V, k + r)]
                for h in range(1 << len(sets)):
                    if not all(h & mask for mask in requirements):
                        continue
                    H = [X for j, X in enumerate(sets) if h & (1 << j)]
                    for i in targets:
                        choices += witness(V, H, k, i, r)
                        instances += 1
    print(f"{families} families in range, {instances} applicable instances, "
          f"{choices} trace choices")


def two_point_trace():
    # Every 8-set contains at least seven active points. The active ground
    # set is [0,17), omitting point 17. Here d=4, m=12 and r=2.
    V = (1 << 18) - 1
    H = masks((1 << 17) - 1, 6)
    if comb(12, 4) <= comb(8, 2) * (1 + 12) or witness(V, H, 6, 2, 2) != 36:
        raise ValueError("Two-point trace")
    print("Two-point trace on 18 points, 36 choices")


def nine_points():
    """Exclude seven 4-blocks covering the pairs of nine points."""
    V = (1 << 9) - 1
    pairs = masks(V, 2)
    all_pairs = (1 << len(pairs)) - 1
    blocks = {B: sum(1 << j for j, p in enumerate(pairs) if B & p == p)
              for B in masks(V, 4)}
    incident = [sum(1 << j for j, p in enumerate(pairs) if p & (1 << v))
                for v in range(9)]
    through = [[e for e in blocks.values() if e & (1 << j)] for j in range(len(pairs))]
    nodes = 0

    def possible(left, h):
        nonlocal nodes
        nodes += 1
        if not left:
            return True
        if left.bit_count() > 6 * h:
            return False
        # A new block containing v meets at most three uncovered pairs at v.
        if sum(((left & a).bit_count() + 2) // 3 for a in incident) > 4 * h:
            return False
        j = (left & -left).bit_length() - 1
        return any(possible(left & ~B, h - 1) for B in through[j])

    # A cover needs two distinct blocks. By relabelling, the first is 0123
    # and the second uses the first t of these and the first 4-t outside.
    first = (1 << 4) - 1
    for t in range(4):
        second = ((1 << t) - 1) | (((1 << (4 - t)) - 1) << 4)
        if possible(all_pairs & ~blocks[first] & ~blocks[second], 5):
            raise ValueError(f"Seven blocks would suffice with overlap {t}")
    print(f"No pair cover by seven 4-blocks on nine points, {nodes} search nodes")


if __name__ == "__main__":
    small_families()
    two_point_trace()
    nine_points()
