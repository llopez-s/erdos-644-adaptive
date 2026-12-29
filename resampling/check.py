"""Finite checks for Synchronizing two witnesses. Run without -O."""
from itertools import combinations, product
from math import comb, lgamma, log, sqrt


def check_fano():
    lines = ("ABF", "CDF", "ACG", "BDG", "ADH", "BCH", "FGH")
    symbols = "ABCDFGH"
    pairs = [tuple(sorted(p)) for line in lines for p in combinations(line, 2)]
    assert sorted(pairs) == list(combinations(symbols, 2))
    for bits in product(range(2), repeat=7):
        color = dict(zip(symbols, bits))
        assert any(len({color[x] for x in line}) == 1 for line in lines)
        assert sum(color[a] == color[b] for a, b in pairs) >= 9
    for a, b in product(symbols + "-", repeat=2):
        assert any((a == "-" or a in line) and (b == "-" or b in line)
                   for line in lines)

    def contacts(a, b, c, d):
        return (a and b) or (c and d), (a and c) or (b and d), (a and d) or (b and c)

    for x, y in product(range(2), repeat=2):
        assert contacts(x, 1-x, y, 1-y) == (0, x == y, x != y)
        assert contacts(x, x, y, y) == (x or y, x and y, x and y)
    count = 0
    for k in range(1, 101):
        for f in range(k+1):
            for j in range(f+1):
                t = max(j, f-j)-(f+1)//2
                assert 2*t == abs(2*j-f)-f % 2
                assert t <= abs(j-f//2)
                cap = (k+1)//2+t
                assert cap >= max(f-j, j)
                assert cap-j + cap-(f-j) >= k-f
                count += 1
    print("Fano colorings, group pairs and capacities", 128, 64, count)


def upsets(m):
    # Boolean truth tables packed into integers, lower slice below upper.
    if not m:
        return [0, 1]
    sub = upsets(m-1)
    return [l | (h << (1 << (m-1))) for l in sub for h in sub if l & ~h == 0]


def check_agreement():
    tests = reverse = families = 0
    for m in range(1, 6):
        dim = 1 << m
        full = dim-1
        tables = upsets(m)
        assert len(tables) == (0, 3, 6, 20, 168, 7581)[m]
        for table in tables:
            if not table:
                continue
            families += 1
            good = [i for i in range(dim) if (table >> i) & 1]
            joint = [sum((table >> (x ^ (full ^ s))) & 1 for x in good)
                     for s in range(dim)]
            bysize = [0]*(m+1)
            for s in range(dim):
                bysize[s.bit_count()] += joint[s]
                for i in range(m):
                    if not s & (1 << i):
                        assert joint[s] <= joint[s | (1 << i)]
                        tests += 1
            for k in range(1, m+1):
                # Noise k/(2m). Compare P^k to density^(2m).
                num = sum(c*k**i*(2*m-k)**(m-i) for i, c in enumerate(bysize))
                den = dim*(2*m)**m
                assert num**k * dim**(2*m) >= den**k * len(good)**(2*m)
                reverse += 1
    print("Nonempty upsets, synchronizations and noise inequalities", families, tests, reverse)


def check_balance():
    couplings = steps = 0
    for n in range(1, 32):
        for a, b in product(range(n+1), repeat=2):
            twice = abs(2*a-n) + abs(2*b-n)  # 2n times the bias sum u
            assert max(0, 2*twice*n-n*n) <= twice**2
            for flip in range(2):
                joint = [(r < a, (n-1-r if flip else r) < b) for r in range(n)]
                assert sum(x for x, _ in joint) == a
                assert sum(y for _, y in joint) == b
                failures = sum((x ^ y) != flip for x, y in joint)
                assert failures == (abs(a+b-n) if flip else abs(a-b))
                assert 2*failures <= twice
                couplings += 1
    # The event q<=u can be checked at the smallest possible u, namely q.
    for w, b in product(range(41), repeat=2):
        if (w-b) % 2:
            continue
        for q, z in product(range(33), repeat=2):
            ww = w + (1 if w == 0 or z <= q else -1)
            bb = b + (1 if b == 0 or z <= 8 else -1)
            assert ww-bb <= max(0, w-b) + 2*(8 < z <= q)
            steps += 1
    assert 7*9 + 9 == 8*9
    print("Bit couplings and reflected transitions", couplings, steps)


def check_cover():
    # Normalized integer grids with the necessary condition n >= 3*b-k/2.
    # Check B via 8*m*B, and the moment exponent via 8*m*(u*z/2-m*u*u/8).
    count = 0
    for k in (12, 24, 36, 48, 60):
        for b in range(3*k//4, 5*k//6+1):
            for n in range(3*b-k//2, 2*k+1):
                r = n-b
                assert k <= r and 4*r <= 5*k
                assert comb(r, k-1) >= comb(r, k)
                for t in range(b-k//2):
                    big = n-t
                    z = big-2*b
                    d = b-t-k//2
                    assert z-d == n-3*b+k//2
                    assert 3*d <= k and z*2 <= k
                    for m in range(k-t, big+1):
                        assert 3*m >= 2*k and m <= 2*k
                        assert 2*r - 2*t - m == z+big-m
                        u = min(m, 2*z)  # m times tilt
                        scaled = min(4*z*z, m*m, k*m)
                        assert 4*u*z-u*u >= scaled
                        assert scaled >= 2*d*d
                        if m == big:
                            assert 2*m >= 3*k and scaled == 4*z*z
                            assert 12*m*(m-k) <= 24*k*k
                        count += 1
    print("Covering parameter checks", count)


def experiment():
    # Illustrate the limit. Floating point is not used in the proof.
    print("Illustrative d/sqrt(k*a) for k = h^3")
    for h in (8, 16, 32, 64, 128, 256, 512):
        k, d = h**3, h**2
        m, j = 3*k//2+d-1, 3*k//4+d
        a = m*log(2) - lgamma(m+1) + lgamma(j+1) + lgamma(m-j+1)
        term = tail = 1.0
        for i in range(j, m):
            term *= (m-i)/(i+1)
            tail += term
            if term < 1e-18*tail:
                break
        a -= log(tail)
        print(h, f"{d/sqrt(k*a):.4f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_fano()
    check_agreement()
    check_balance()
    check_cover()
    experiment()
