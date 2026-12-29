"""Exact integer checks for Shattered traces and transversals of seven sets.

The finite checks are safeguards. The proof in paper.tex is uniform in k.
"""
from itertools import combinations, product
from math import comb, prod


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def powers():
    # For integers t>u>0, exp(E(t,u)) is t**t / (u**u (t-u)**(t-u)).
    # Scale all the arguments of F by L so no logarithms are needed.
    L = 440
    x = 9 * L // 110
    b = (3 * L + 5 * x) // 4
    a = (L + x) // 2
    require((110 * x, 4 * b, 2 * a) == (9 * L, 3 * L + 5 * x, L + x), "scale")
    num = [b, x, b - x, x, L]
    den = [a, b - a, b, L + x]
    num.remove(b)
    den.remove(b)
    require((num, den) == ([36, 339, 36, 440], [238, 137, 476]), "exponents")
    p, q = (prod(z**z for z in v) for v in (num, den))
    require(103 * q < 100 * p < 104 * q, "F at 9/110")
    print("103/100 < exp(440 F(9/110)) < 104/100")


def parameters(kmax):
    total = nontrivial = 0
    for k in range(1, kmax + 1):
        for n in range(k, 163 * k // 88 + 1):
            total += 1
            T = (n + 2 * k + 6) // 5
            m = n - k
            r = m - T
            if r < 0:
                require(m + 1 <= T, (n, k, "direct"))
                continue
            nontrivial += 1
            i = (k - r) // 2
            d = k - i
            require(4 * m >= 3 * k + 5 * r + 2 and 110 * r <= 9 * k,
                    (n, k, "range"))
            require(0 <= i < k and d <= m - 2 * r, (n, k, "sizes"))
            tail = sum(comb(m, j) for j in range(r))
            require(comb(m, d) > comb(k + r, r) * tail, (n, k, "link"))
            require(2 * d >= k + r and 2 * k - i <= 2 * T - 1,
                    (n, k, "triple"))
    print(f"k <= {kmax}, {total} parameter pairs, {nontrivial} link checks")


def endpoints():
    # Endpoint of Lemma 3 and a theorem instance with r/k above 51/625.
    for k, m, r in [(110, 95, 9), (1936, 1650, 158)]:
        d = (k + r + 1) // 2
        require(4 * m >= 3 * k + 5 * r + 2 and 51 * k < 625 * r and 110 * r <= 9 * k,
                (k, m, r))
        if k == 1936:
            T = (m + 3 * k + 6) // 5
            require(88 * (k + m) <= 163 * k and m - T == r and k + d <= 2 * T - 1,
                    (k, m, r, "theorem"))
        tail = sum(comb(m, j) for j in range(r))
        require(comb(m, d) > comb(k + r, r) * tail, (k, m, r, "link"))
    print("Boundary checks passed for (k,r) = (110,9) and (1936,158)")


def parity(umax):
    patterns = [p for p in product(range(2), repeat=3) if sum(p) % 2 == 0]
    for i, j in combinations(range(3), 2):
        require({(p[i], p[j]) for p in patterns} == set(product(range(2), repeat=2)),
                (i, j, "patterns"))
    count = 0
    for u in range(umax + 1):
        T = u // 2 + 1  # smallest possible T with u <= 2T-1
        for a in range(u + 1):
            for b in range(u - a + 1):
                group = (a, b, u - a - b)
                sizes = [sum((z + bit) // 2 for z, bit in zip(group, p))
                         for p in patterns]
                require(max(sizes) <= T, (group, sizes))
                count += 1
    print(f"u <= {umax}, {count} ordered partitions")


def offset():
    # For a pair covering, each of the 9 degrees is at least 3.
    degrees = [3] * 8 + [7 * 4 - 8 * 3]
    require(degrees[-1] == 4 and 3 * (4 - 1) - 8 == 1, "degrees")
    upper = 7 * comb(4, 2) - comb(9, 2)
    lower = sum(comb(v, 2) for v in degrees) - comb(7, 2)
    require((lower, upper) == (9, 6), "block intersections")
    require((9 + 2 * 5 + 2 + 4) // 5 == 5 > (9 + 2 * 5 + 1 + 4) // 5, "offset")
    print("Sharpness example, incompatible intersection counts 9 > 6")


if __name__ == "__main__":
    powers()
    parameters(500)
    endpoints()
    parity(80)
    offset()
