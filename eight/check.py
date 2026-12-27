"""Verify the finite parts of the eight-edge proof, without a solver."""
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent

# (a,b,c,d) denotes a*x+b*y+c*z <= d. All three-edge lists
# handled here have empty common intersection.
BASE = [(-1, 0, 0, 0), (1, -1, 0, 0), (0, 1, -1, 0), (0, 1, 1, 27)]
EXTRA = [
    [(1, 0, 0, 7), (0, 1, 1, 24), (0, 0, 1, 13)],
    [(-1, 0, 0, -7), (0, 1, 0, 8), (0, 0, 1, 13)],
    [(-1, 0, 0, -7), (0, -1, 0, -8), (0, 1, 0, 11), (0, 0, 1, 13)],
]


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * coeff * det([r[:i] + r[i+1:] for r in rows[1:]])
               for i, coeff in enumerate(rows[0]) if coeff)


def vertices(rows):
    ans = set()
    for active in combinations(rows, 3):
        matrix = [r[:3] for r in active]
        d = det(matrix)
        if not d:
            continue
        coords = tuple(Fraction(det([r[:i] + (r[3],) + r[i+1:3] for r in active]), d)
                       for i in range(3))
        if all(sum(a*b for a, b in zip(row, coords)) <= row[3] for row in rows):
            ans.add(coords)
    return ans


def check_tables(data, verbose=False):
    assert isinstance(data, list) and len(data) == 3
    total, comparisons = 0, 0
    for i, (table, extra) in enumerate(zip(data, EXTRA), 1):
        unseen = vertices(BASE + extra)
        assert unseen and len(unseen) == (8, 6, 8)[i-1]
        masks = table["masks"]
        assert len(masks) == 6 and all(masks)
        assert all(type(m) is int and 0 < m < 32 for group in masks for m in group)
        for j, k in [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]:
            for a, b in product(masks[j], masks[k]):
                comparisons += 1
                assert a & b, (i, a, b)
        if verbose:
            print("Region", i, len(unseen), "vertices")
        for coords, d, *amounts in table["vertices"]:
            assert type(d) is int and d > 0
            assert len(coords) == 3 and all(type(a) is int for a in coords)
            point = tuple(Fraction(a, d) for a in coords)
            assert point in unseen, (i, point)
            unseen.remove(point)
            total += 1
            x, y, z = coords
            sizes = [x, y, z, 27*d-y-z, 27*d-x-z, 27*d-x-y]
            assert len(amounts) == 6
            loads = [0]*5
            for support, weights, size in zip(masks, amounts, sizes):
                assert len(support) == len(weights)
                assert all(type(v) is int and v >= 0 for v in weights)
                assert sum(weights) == size
                for m, v in zip(support, weights):
                    for j in range(5):
                        if (m >> j) & 1:
                            loads[j] += v
            assert max(loads) <= 21*d, (i, point, loads)
        assert not unseen, (i, unseen)
    if verbose:
        print("PASS", total, "vertices and", comparisons, "three-edge mask combinations")


def check_pairs(bits, masks):
    """Include the empty type, a point outside the initial union."""
    full = (1 << bits) - 1
    assert 0 in masks and full not in masks, "The given list must have empty intersection"
    checks = 0
    for f, g in product(masks, repeat=2):
        if f <= g and (f | g) == full:
            assert masks[f] and masks[g]
            for u, v in product(masks[f], masks[g]):
                assert u & v, (f, g, u, v)
                checks += 1
    return checks


def check_four():
    # Edge bits 1,2,4 are the original edges and 8 is the fourth.
    # An empty mask at type 0 would expose any reliance on a missing
    # partner outside the union. The fourth edge misses type 7.
    count = 0
    for duplicate in [0, 1, 2, 4]:
        masks = {0: [0], 7: [15], 8: [1, 2, 4, 8]}
        for bit in (1, 2, 4):
            masks[bit] = [0]
            masks[7 ^ bit] = [bit | (8 if duplicate == bit else 0)]
            masks[8 | bit] = [bit, 8] if duplicate == bit else [bit]
        count += check_pairs(4, masks)
    # Distant X,Y, common close neighbour Z. The new edge avoids
    # X intersection Y and Z outside Y. In particular 15 is absent.
    masks = {
        0: [0], 1: [1, 2], 2: [0], 3: [1, 2], 4: [0],
        5: [1 | 8, 2 | 8], 6: [4], 7: [15],
        8: [1, 2, 4, 8], 9: [1 | 4, 2 | 4], 10: [8], 14: [3],
    }
    bridge = check_pairs(4, masks)
    print("PASS four-edge mask combinations", count, "distant and", bridge, "mixed")


def final_masks(a, flag, large):
    """Bits of flag are membership in B1,...,B4. Mask bits are blocks."""
    i, j, b3, b4 = [bool(flag & (1 << bit)) for bit in range(4)]
    initial = (int(i) + 2*j + 4*(b3 or b4)) if a else 0
    if i and j:
        # Either part of a divided point must work with any partner.
        in_s = not (b3 or b4)
        choices = set()
        if in_s and (a or large):
            choices.add(1 if large else 0)
        if not (in_s and a and large):
            choices.add(4)
    elif a and (b3 or b4):
        choices = {1} if large and b3 and b4 else {0}
    elif not (i or j or b3):
        choices = {0}  # O4 outside O3 has no possible partner.
    else:
        choices = set()
        if not i:
            choices.add(1)
        if not j:
            choices.add(2)
        if not large and not (b3 and b4):
            choices.add(4)
    assert choices
    return {initial | add for add in choices}


def check_final():
    # 0000 lies outside V and 1111 is excluded by construction.
    types = [(a, f) for a, f in product((False, True), range(1, 15))
             if not (a and ((f & 3) == 0 or (f & 7) == 7))]
    checked = 0
    for large in (False, True):
        for (a, f), (b, g) in combinations(types, 2):
            if (a or b) and (f | g) == 15:
                for u, v in product(final_masks(a, f, large), final_masks(b, g, large)):
                    assert u & v, (large, a, f, b, g, u, v)
                    checked += 1
    print("PASS", checked, "five-edge mask combinations across both branches")


def table_text(data):
    def group(xs):
        return ",".join(map(str, xs))

    def line(xs):
        return " & ".join(group(row) for row in xs) + r" \\"

    lines = ["% The checker compares these rows with certificate.json."]
    for name, table in zip(["I", "II", "III"], data):
        lines.extend([r"\begintabledata{" + name + "}",
                      r"\multicolumn{2}{l}{Masks} & " + line(table["masks"]), r"\midrule"])
        for coords, d, *weights in table["vertices"]:
            lines.append(line([coords, [d], *weights]))
        lines.append(r"\closetabledata")
    return "\n".join(lines) + "\n"


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    data = json.loads((ROOT / "certificate.json").read_text(encoding="utf-8-sig"))
    check_tables(data, verbose=True)
    assert table_text(data) == (ROOT / "tables.tex").read_text(encoding="utf-8-sig")
    print("PASS the printed table source matches the checked data")
    check_four()
    check_final()
    runpy.run_path(str(ROOT / "rounding.py"), run_name="__main__")


if __name__ == "__main__":
    main()
