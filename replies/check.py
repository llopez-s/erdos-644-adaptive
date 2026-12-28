"""Independent three-block enumeration for Erdős problem 644.

Standard Python 3.12. All decisions use integers. The paper's proof does
not rely on these calculations. Order of variables: a, g, delta, e, u, v, z.
"""
from functools import cache
from itertools import combinations, permutations, product
from math import gcd

# Edge incidences use bits 1 (A), 2 (B), 4 (R), 8 (S).
# Type order: P, X, Y, AR, AS, BR, BS, Z, A0, B0.
TYPES = (3, 13, 14, 5, 9, 6, 10, 12, 1, 2)
MASKS = tuple(range(1, 8))
BIG = (3, 5, 6, 7)
PRICES = sorted(set(p for w in ((1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 1))
                    for p in permutations(w)))


def compatible(options, neighbours):
    return tuple(i for i in options if all(i & j for j in neighbours))


def upward(universe):
    """Enumerate nonempty subsets closed under adding block indices."""
    for r in range(1, len(universe) + 1):
        for family in combinations(universe, r):
            if all(j in family for i in family for j in universe if i & j == i):
                yield family


@cache
def rectangles(left, right):
    """Inclusion-maximal pairs of mutually compatible mask families."""
    out = []
    for first in upward(left):
        second = compatible(right, first)
        if compatible(left, second) == first:
            out.append((first, second))
    return out


def assignments():
    # Allow all feasible masks, including larger masks. For X and Y we
    # only use that both have all points of a k-set as neighbours.
    for X, Y in product(upward(BIG), repeat=2):
        A, B = compatible(MASKS, Y), compatible(MASKS, X)
        P = compatible(A, X)
        cross = rectangles(A, B)
        for (p, z), (ar, bs), (a_s, br) in product(rectangles(P, MASKS), cross, cross):
            yield p, X, Y, ar, a_s, br, bs, z, A, B


def parameters(point):
    a, g, delta, e, u, v, z = point
    f = a - g
    p = a + f + delta
    return (p, f+u, f+v, a-u, a-u, a-v, a-v, z, u, v), p + 2*a + e


def criterion(point):
    a, g, delta, e, u, v, z = point
    D = g + delta + e
    s = u + v + z
    h = max(0, s - 2*g - e)
    return (s + 2*h <= 2*D,
            h <= min(u, v) + D - g and 2*h + z <= u + v + 2*(D-g))


def dot(row, point):
    return sum(a*b for a, b in zip(row, point, strict=True))


@cache
def cost(masks):
    return tuple(min(sum(w[j] for j in range(3) if m & (1 << j)) for m in masks)
                 for w in PRICES)


BASIS = [parameters(tuple(int(i == j) for j in range(7))) for i in range(7)]


@cache
def linear(prices):
    # The last entry is the sum of the three block prices.
    return tuple(dot(sizes, prices[:-1]) - limit*prices[-1] for sizes, limit in BASIS)


def tables():
    """Each table consists of necessary inequalities row.point <= 0."""
    seen = set()
    count = 0
    for assignment in assignments():
        count += 1
        columns = [cost(m) for m in assignment] + [tuple(map(sum, PRICES))]
        rows = frozenset(linear(row) for row in zip(*columns, strict=True))
        seen.add(rows)
    print("Mask systems", count, "distinct price tables", len(seen))
    assert count == 40437
    return seen


def nullray(rows):
    """Nonzero integral solution for six independent rows in seven variables."""
    m = [list(r) for r in rows]
    pivots = []
    for j in range(7):
        rank = len(pivots)
        lead = next((i for i in range(rank, 6) if m[i][j]), None)
        if lead is None:
            continue
        m[rank], m[lead] = m[lead], m[rank]
        for i in range(6):
            if i != rank and m[i][j]:
                x, y = m[rank][j], m[i][j]
                v = [x*t - y*w for t, w in zip(m[i], m[rank])]
                divisor = gcd(*v) or 1
                m[i] = [t // divisor for t in v]
        pivots.append(j)
    if len(pivots) != 6:
        return None
    free, = set(range(7)) - set(pivots)
    v = [0]*7
    v[free] = 1
    for i, j in enumerate(pivots):
        scale = v[free]
        v = [m[i][j]*x for x in v]
        v[j] = -m[i][free]*scale
    if not v[0]:
        return None
    divisor = gcd(*v) * (1 if v[0] > 0 else -1)
    return tuple(x // divisor for x in v)


def vertices(branch, zone):
    # Homogeneous inequalities, all >= 0. Normalize by a = 1.
    # By symmetry u >= v. Both tests fail, giving two strict inequalities.
    rows = [(0,1,0,0,0,0,0), (0,0,1,0,0,0,0), (0,0,0,1,0,0,0),
            (0,0,0,0,1,-1,0), (0,0,0,0,0,1,0), (1,0,0,0,-1,0,0),
            (0,0,0,0,0,0,1), (1,0,1,0,0,0,-1),
            (1,-3,-3,-3,0,0,0), (0,-6,-2,-4,3,3,3),
            [(0,-2,-1,-2,1,0,1), (0,-4,-2,-4,1,1,3)][branch]]
    strict = rows[-2:]
    if zone == 0:
        strict.append(rows[-3])
    else:
        # a = 3D > 0. No boundary exception after putting u >= v.
        rows.append(tuple(-x for x in rows[-3]))
        if zone == 1:
            strict.append((0,0,1,0,0,1,1))  # delta+v+z > 0
            rows.append(strict[-1])
        elif zone == 2:
            rows.append((0,2,2,2,-1,0,0))  # u <= 2D
        else:
            assert zone == 3
            strict.extend([(-1,0,0,1,1,0,0), (1,0,0,0,-1,0,0)])  # a-e < u < a
            rows.extend(strict[-2:])
    rays = set()
    for active in combinations(rows, 6):
        v = nullray(active)
        if v and all(dot(r, v) >= 0 for r in rows):
            assert all(dot(r, v) == 0 for r in active)
            rays.add(v)
    return sorted(rays), strict


def missing(sets, branch, zone):
    pts, strict = vertices(branch, zone)
    assert pts

    @cache
    def excludes(row):
        values = [dot(row, p) for p in pts]
        if min(values) < 0:
            return False
        return any(all(x or dot(r, p) == 0 for p, x in zip(pts, values)) for r in strict)

    remain = [m for m in sets if not any(map(excludes, m))]
    print("Region", zone, "branch", branch+1, "vertices", len(pts), "remaining", len(remain))
    if remain:
        raise AssertionError(f"Uncovered table: {sorted(remain[0])}")

def validate(sizes, pieces, limit):
    """Check all masses, loads and required pairs directly by incidence."""
    assert len(sizes) == len(pieces) == len(TYPES) == 10
    for n, group in zip(sizes, pieces):
        assert all(m in MASKS and q >= 0 for m, q in group)
        assert sum(q for m, q in group) == n
    for i, j in combinations(range(10), 2):
        if TYPES[i] | TYPES[j] == 15:
            for m, q in pieces[i]:
                for n, r in pieces[j]:
                    if q and r:
                        assert m & n
    loads = tuple(sum(q for group in pieces for m, q in group if m & b)
                  for b in (1, 2, 4))
    assert max(loads) <= limit
    return loads


def split(count, b, c, room):
    t = min(max(room, 0), count)
    return [(b, t), (c, count-t)]


def witness(point, case):
    sizes, limit = parameters(point)
    p, x, y, ar, _, br, _, z, u, v = sizes
    a, g, delta, e = point[:4]
    D = g + delta + e
    h = max(0, p+x+y+z-limit)
    common = [(1, p-h), (6, h)]
    if case == 1:
        cuts = [split(n, b, c, D-h-spent)
                for n, b, c, spent in
                [(z, 3, 5, 0), (u, 2, 4, z), (v, 2, 4, z+u)]]
        return [common, [(7,x)], [(7,y)], [(2,ar)], [(4,ar)],
                [(4,br)], [(2,br)], *cuts]
    if case == 2:
        return [common, [(3,x)], [(5,y)], [(6,ar)], [(4,ar)],
                [(6,br)], [(2,br)], split(z,3,5,D-g+v-h), [(4,u)], [(2,v)]]
    assert a == 3*D and delta == v == z == 0 and u > 2*D
    if u == a:
        return [[(3,e),(6,p-e)], [(3,D),(5,x-D)], [(6,y)], [], [],
                [(1,a)], [(1,a)], [], [(2,u)], []]
    c = a-e-u
    r = a+D-c
    return [split(p,1,2,r), [(7,x)], [(3,y)], [(5,ar)], [(6,ar)],
            [(4,br)], [(1,c),(4,br-c)], [], split(u,1,2,r-p), []]

def verify_grid():
    first = second = both = old = 0
    for u, v, z in product(range(14), repeat=3):
        q = (13, 3, 0, 0, u, v, z)
        sizes, limit = parameters(q)
        test1, test2 = criterion(q)
        first += test1
        second += test2
        both += test1 and test2
        old += (u+v <= 3 and u+v+z <= 6)
        for i, ok in enumerate((test1, test2), 1):
            if ok:
                validate(sizes, witness(q, i), limit)
    assert (first, second, both, old) == (84, 106, 64, 50)
    print("Rank 59:", first, "I,", second, "II,", both, "both,",
          first+second-both, "of", 14**3, "in the union. Prior assignment:", old)


def more_checks():
    totals = [0, 0, 0]
    for a in range(1, 13):
        for g, delta, e in product(range(a//3+1), repeat=3):
            D = g + delta + e
            if a < 3*D:
                continue
            for u, v, z in product(range(a+1), range(a+1), range(a+delta+1)):
                q = (a, g, delta, e, u, v, z)
                sizes, limit = parameters(q)
                options = criterion(q)
                for i, ok in enumerate(options):
                    if ok:
                        validate(sizes, witness(q, i+1), limit)
                        totals[i] += 1
                # One orientation suffices for the extra boundary case.
                if (a == 3*D and delta == v == z == 0
                        and (2*D < u <= a-e or u == a)):
                    assert not any(options)
                    assert validate(sizes, witness(q, 3), limit) == (limit,)*3
                    totals[2] += 1
    assert min(totals) > 0
    print("Additional assignments checked (I, II, III)", totals)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    assert len(PRICES) == 10 and len(tuple(upward(MASKS))) == 18
    verify_grid()
    more_checks()
    systems = tables()
    assert len(systems) == 4251
    for zone, branch in product(range(4), range(2)):
        missing(systems, branch, zone)
    print("All regions covered by exact price inequalities.")


if __name__ == "__main__":
    main()
