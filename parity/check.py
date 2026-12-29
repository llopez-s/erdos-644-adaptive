"""Integer checks for the parity-layer argument. Run without -O.
Standard library, Python 3.10 or later. These experiments are not a proof.
"""
from itertools import combinations, product
from math import comb
from random import Random


def bounds():
    # The two log inequalities with denominators cleared.
    assert 2**67 * 10**40 * 13**52 < 22**88
    assert 36**36 < 2**21 * 5**5 * 31**31
    assert (5*128+12)*40 < 17*12*128
    assert 2*2048+1 < 2**(2048//128)
    assert 23*2048 > (32+4)*1200
    count = 0
    for a in range(1, 120):
        for r in range(a+1):
            w = a+r
            assert comb(2*a, w)*comb(w, r) == comb(2*a, a)*comb(a, r)
            count += 1
    print("Endpoint comparisons and exterior binomial identities:", count)


# All sizes in this table are in units of k/1200.
TABLE = (
    (96, 150, 264, 300, 210, 30),
    (120, 240, 175, 342, 193, 28),
    (24, 186, 225, 108, 327, 23),
    (48, 138, 249, 180, 255, 45),
)


def margins(k, u, L, d, H, budgets):
    a, b, t, i, o = budgets
    total = a+b+t
    assert total == i+o
    return (*budgets, L-u-a, d-a, L-b, d-b, H-t, d-t,
            L-u+d-a-i, d+H-t-i, L+d-b-o, L-o,
            k-u-a-t-i-total, 2*L+d-b-o-total)


def corners():
    for row, (r, c, z) in enumerate(((0, 0, 0), (100, 0, 0), (100, 100, 0), (100, 100, 100))):
        *budgets, expected = TABLE[row]
        assert sum(budgets[:3]) == 510+r//4-c
        L, H = 300+(r-z)//2, 300-(r-z)//2
        for u in (0, 3*c-z):
            worst = min(margins(1200, u, L, 300, H, budgets))
            assert worst >= expected
        assert worst == expected
    print("All four interpolation minima:", [line[-1] for line in TABLE])


def pattern(k, r, c, z, u):
    b = (3*k+5)//4
    q, g = k-b, 4*b-3*k
    n = k+b+r
    assert n*6 <= 11*k and 0 <= z <= c <= r and u+z <= 3*c
    eta = (g-r+z) % 2
    d = q+eta
    H = (n-u-z-3*k+u+3*d)//-2
    L = k-2*d-H
    assert 2*L == 2*q+g+r-z-eta and 2*H == 2*q+g-r+z-3*eta
    assert min(H, L-u, d) > 0
    assert H+3*d+3*L-u == n-u-z
    coef = (k-12*r, 12*(r-c), 12*(c-z), 12*z)
    budgets = [sum(a*b for a, b in zip(coef, col)) for col in zip(*TABLE)]
    assert sum(budgets[:3]) == 510*k+300*r-1200*c
    assert min(margins(k*1200, u*1200, L*1200, d*1200, H*1200,
                       budgets[:5])) >= 23*k-4*1200
    # Compute requests by visiting each mask separately, with the
    # exterior points initially counted as singletons of the first row.
    cells = {1:L+z, 2:L, 4:L, 3:d, 5:d, 6:d, 7:H}
    request = [0]*4
    for mask, size in cells.items():
        for i in range(3):
            if mask in (1 << i, 7 ^ (1 << i), 7):
                request[i] += size
        if mask.bit_count() == 2:
            request[3] += size
    assert request == [k-d+z, k-d, k-d, 3*d]
    request[0] -= c
    moved = request[3] > b
    if moved:
        request[3] -= 1
        request[1] += 1
        request[2] += 1
    assert max(request) <= b
    return moved


def rounding():
    checked = moves = 0
    for k in (*range(2048, 2176), 3001, 8194, 10**8+3):
        limit = (11*k)//6-k-(3*k+5)//4
        reach = {0, 1, limit//2, limit-1, limit}
        if k <= 2063:
            reach.update(range(limit+1))
        for r in sorted(reach):
            for c in {0, r//2, max(0, r-1), r}:
                for z in {0, c//2, max(0, c-1), c}:
                    for u in {c-z, 2*c-z, 3*c-z}:
                        moves += pattern(k, r, c, z, u)
                        checked += 1
    print("Integer pattern tests:", checked, "with an extra exclusion:", moves)


def sums(items, count):
    values = [set() for _ in range(count+1)]
    values[0].add(0)
    for x in items:
        for i in range(count, 0, -1):
            values[i].update(x ^ a for a in values[i-1])
    return values[count]


def generated(vectors):
    seen = {0}
    for v in vectors:
        if v not in seen:
            seen |= {a ^ v for a in seen}
    return seen


def reserve_tests():
    # Test every assignment of an affine basis and every choice of extra
    # labels up to dimension three, with a seeded choice of later points.
    # Enumerate attainable sums independently of the disjoint pair proof.
    rng = Random(644)
    tests = 0
    for d, j in product(range(4), range(1, 4)):
        basis = [0]+[1 << i for i in range(d)]
        whole = set(range(1 << d))
        for assign in product(range(j), repeat=d+1):
            for extras in product(whole, repeat=j-1):
                bins = [[] for _ in range(j)]
                for label, destination in zip(basis, assign):
                    bins[destination].append(label)
                for extra in extras:
                    space = generated(x ^ part[0] for part in bins for x in part)
                    if len(space) < len(whole):
                        dest = next(i for i, part in enumerate(bins)
                                    if part and extra ^ part[0] not in space)
                    else:
                        dest = 0
                    bins[dest].append(extra)
                possible = {0}
                for part in bins:
                    take = len(part)+1
                    full = part+[rng.randrange(1 << d) for _ in range(take+2)]
                    choices = sums(full, take)
                    possible = {a ^ b for a in possible for b in choices}
                assert possible == whole
                tests += 1
    print("Reservations checked by exact subset sums:", tests)

def exchanges():
    # Project onto two coordinates, preserving indices even for equal labels.
    both = 0
    for x, y in product(range(4), repeat=2):
        pts = (0, 1, 2, x, y)
        if x == y == 3:
            both += 1
            assert generated([1 ^ x, 2 ^ y]) == set(range(4))
        choices = list(combinations(range(5), 2))
        assert any(len({a,b,c,d}) == 4 and len(generated(
            [pts[a] ^ pts[b], pts[c] ^ pts[d]])) == 4
                   for (a, b), (c, d) in combinations(choices, 2))
    assert both == 1
    print("All 16 two-coordinate exchanges, including the double replacement")


def masks():
    # Bits A B C XA XB XC T. On the exterior the first bit can be absent.
    lines = (14, 21, 35, 73, 82, 100, 56)
    forced = {0:8, 1:8, 2:16, 4:32, 6:72, 5:80, 3:96, 7:56}
    words = []
    for mask, exc in list(forced.items())+[(6, 56)]:
        maximal = mask | (120 ^ exc)
        assert any(not line & maximal for line in lines)
        words.append(maximal)
    assert all(x | y != 127 for x, y in product(words, repeat=2))
    print("Maximal supports after the requests:", len(words), "ordered pairs:", len(words)**2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    bounds()
    corners()
    masks()
    rounding()
    exchanges()
    reserve_tests()
