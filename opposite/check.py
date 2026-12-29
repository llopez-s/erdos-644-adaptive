"""Check the four-edge cover and the ten load bounds in Section 4.
Only Python's standard library is needed. All arithmetic is exact.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd

LABELS = "BEW REW BR EW BE RW BW RE B R".split()
MENUS = [s.split("/") for s in
         "12 13 1 1 12/3 13/23 12/23 2/13 1/3 1/2".split()]
# Price -> (coefficients of h,s,t,g, 3 * constant, p coefficient, lambda coefficient).
TABLE = {
    "001": ("0011", 11, -1, 3), "110": ("2100", 22, 1, 4),
    "010": ("1100", 7, 0, 2),   "111": ("1111", 41, 0, 4),
    "011": ("0101", 29, -1, 2), "112": ("0122", 55, -1, 5),
    "100": ("1010", 21, -1, 6), "121": ("2201", 56, 0, 5),
    "101": ("0021", 40, -2, 6), "211": ("2121", 62, -1, 10),
}


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def test_options():
    # All patterns except BRE, BRW and supersets. Empty points cannot help.
    active = ["".join(e for i, e in enumerate("BREW") if bits >> i & 1)
              for bits in range(1, 16) if bits & 3 != 3 or bits == 3]
    require(set(active) == set(LABELS) | {"E", "W"}, active)
    choices = dict(zip(LABELS, MENUS, strict=True))
    count = 0
    for a, b in combinations_with_replacement(active, 2):
        if set(a + b) == set("BREW"):
            for x, y in product(choices[a], choices[b]):
                require(set(x) & set(y), (a, b, x, y))
                count += 1
    return count


def rays():
    # Each menu wall and coordinate plane cuts the nonnegative price cone.
    normals = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
    for menu in MENUS:
        for x, y in combinations_with_replacement(menu, 2):
            normals.add(tuple(int(i in x) - int(i in y) for i in "123"))
    out = set()
    for (a, b, c), (d, e, f) in combinations_with_replacement(normals, 2):
        v = (b*f-c*e, c*d-a*f, a*e-b*d)
        divisor = gcd(*v)
        if divisor and min(v) * max(v) >= 0:
            out.add("".join(str(abs(x)//divisor) for x in v))
    return out


def load(prices, p=0, lam=0, h=0, s=0, t=0, g=0):
    b = Q(13, 3)-p+lam
    c = Q(8, 3)-lam
    sizes = [h, t, b, 0, p-h, g, s, c-t, 6-b-p-s, p-1-g]
    return sum(size*min(sum(prices[int(i)-1] for i in x) for x in menu)
               for size, menu in zip(sizes, MENUS, strict=True))


def test_prices():
    # The paper partitions by all price orderings, possibly refining the walls.
    expected = {"".join(map(str, v)) for v in product(range(3), repeat=3)
                if max(v) == 1 or sorted(v) == [1, 1, 2]}
    require(rays() <= set(TABLE) == expected, rays())
    for key, row in TABLE.items():
        prices = tuple(map(int, key))
        base = load(prices)
        cp, cl, a, x, m, n = [load(prices, **{i: 1})-base
                             for i in ("p", "lam", "h", "s", "t", "g")]
        require(min(a, x, m, n) >= 0, key)
        z = max(m, n)
        val = (3*base-3*a+10*x+11*z, cp+a-x-z, cl+2*a+3*z)
        require(tuple(map(int, row[0])) == (a, x, m, n) and val == row[1:],
                (key, a, x, m, n, val))
        # Affine over the triangle delta >= 0, 2+delta <= p <= 7/3-delta.
        # At delta>0 every point uses a positive weight of the last vertex.
        for p, delta in [(2, 0), (Q(7, 3), 0), (Q(13, 6), Q(1, 6))]:
            cost = Q(val[0], 3) + p*val[1] + Q(delta, 20)*val[2]
            margin = 5*sum(prices)-cost
            require(margin >= 0 and (not delta or margin > 0),
                    (key, p, delta, margin))


if __name__ == "__main__":
    print(f"Checked {test_options()} combinations of options for transversal pairs.")
    test_prices()
    print("Verified all 10 price bounds and strict slack for positive delta.")
