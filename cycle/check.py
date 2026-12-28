"""Exact finite checks for the cycle estimate. Standard Python 3.12."""
from itertools import product
from math import isqrt, prod
from random import Random


def stars():
    signs = (-1, 1)
    pairs = list(product(signs, repeat=2))
    labels = [(a, b, a*b) for a, b in pairs]
    for row, col in product(labels, repeat=2):
        assert any(p == q for p, q in zip(row, col))
    for pp, pm, qp, qm in product((0, 1), repeat=4):
        plus = (pp & qp) | (pm & qm)
        minus = (pp & qm) | (pm & qp)
        assert plus - minus == (pp - pm)*(qp - qm)
        assert plus + minus + max(plus, minus) <= pp+pm+qp+qm
        for a, b in pairs:
            if (pp if a > 0 else pm) and (qp if b > 0 else qm):
                assert (plus if a*b > 0 else minus)
    # The constant 4/3 for the larger union at equal loads can be
    # attained by four different membership patterns, each missing one bit.
    example = [((pp & qp) | (pm & qm), (pp & qm) | (pm & qp))
               for pp,pm,qp,qm in product((0,1), repeat=4) if pp+pm+qp+qm == 3]
    assert tuple(map(sum, zip(*example))) == (4,4)
    print("All pairs of anchor signs and all exterior patterns passed.")


def moments(rows, scale):
    """rows lists (r, K numerator) for every ordered pair of sign vectors."""
    n = len(rows[0][0])
    den = 3*scale
    total = diag = cross = 0
    levels = [0]*(n+3)
    best = None
    for signs, value in rows:
        assert abs(value) <= scale
        weight = prod(den - value*s for s in signs)
        residuals = [den*s + value for s in signs]
        h = sum(residuals)
        d = sum(r*r for r in residuals)
        total += weight
        diag += weight*d
        cross += weight*(h*h-d)
        best = h*h if best is None else min(best, h*h)

        # Expand by cardinality independently using the signed
        # elementary symmetric functions as coefficients.
        coeffs = [1] + [0]*n
        for sign in signs:
            for j in range(n, 0, -1):
                coeffs[j] += sign*coeffs[j-1]
        terms = [v*(-value)**j * den**(n-j) for j,v in enumerate(coeffs)]
        assert weight == sum(terms)
        factor = den**2-value**2
        assert weight*d == factor*sum((n-2*j)*v for j,v in enumerate(terms))
        off = sum(j*(j-1)*coeffs[j]*(-value)**(j-2)*den**(n-j)
                  for j in range(2, n+1))
        assert weight*(h*h-d) == factor**2*off
        # Compare the regrouped polynomial with the direct square.
        def S(j):
            return coeffs[j] if 0 <= j <= n else 0
        combined = -n*value**2*weight
        for q in range(n+3):
            T = ((q+2)*(q+1)*S(q+2) - (2*q*q+6)*S(q)
                 + (q-2)*(q-1)*S(q-2))
            term = (-value)**q * T * den**(n+2-q)
            levels[q] += term
            combined += term
        assert combined == (h*h - (n+6)*den**2)*weight

    size = den**n * len(rows)
    assert 2*total >= size
    assert 3*diag <= 5*n*den**2*size
    assert 3*abs(cross) <= 25*den**2*size
    assert levels[0] == -6*size*den**2
    for q in range(1,n+3):
        assert abs(levels[q])*3**q <= (2*q*q+6)*size*den**2
    assert diag + cross <= (n+6)*total*den**2
    assert best <= (n+6)*den**2


def cubes():
    rng = Random(644)
    count = 0
    for n in range(1, 6):
        cube = list(product((-1, 1), repeat=n))
        pairs = [(i, j, tuple(x*y for x,y in zip(u,v)))
                 for i,u in enumerate(cube) for j,v in enumerate(cube)]
        if n <= 2:
            funcs = list(product((-1,1), repeat=len(cube)))
            for F, G in product(funcs, repeat=2):
                moments([(r,F[i]*G[j]) for i,j,r in pairs], 1)
                count += 1
        for _ in range(10):
            # Two arbitrary tables of vectors from {-1,0,1}^6/sqrt(6).
            F, G = [[[rng.randrange(-1, 2) for _ in range(6)] for x in cube]
                    for _ in range(2)]
            moments([(r,sum(x*y for x,y in zip(F[i], G[j]))) for i,j,r in pairs], 6)
            count += 1
    print("Exact expansions and moments for", count, "pairs of maps.")


def reserve(d):
    # floor(4d/3 + sqrt(2d+6)), exactly.
    return (4*d + isqrt(18*d+54))//3 if d else 0


def upper(a, c, d, s):
    m = 4*((a+3)//4)
    assert 0 < a and 0 <= 4*d <= m and min(c, s) >= 0
    r = s + reserve(d)
    return max(m//2+r, (3*m+2*c+2*r+3)//4)


def allocations():
    count = 0
    for a in range(1, 90):
        m = 4*((a+3)//4)
        for d, c, s in product(range(m//4+1), range(9), range(7)):
            r = s + reserve(d)
            B = upper(a,c,d,s)
            rooms = [B-m//2, B-m//2, B-m//2-r]
            assert min(rooms) >= 0
            assert sum(rooms) >= B+c
            assert m >= 4*d and (m-4*d) % 4 == 0
            count += 1
    assert upper(120000,0,12000,0) == 98077
    assert upper(4,0,0,0) == 3
    for d in range(1, 32):
        for w, gamma in product(range(-2*d, 2*d+1, 2), range(-2*d, 2*d+1)):
            if (3*w+gamma)**2 <= 9*(2*d+6):
                for j in (-1,1):
                    assert j*w+(4*d+j*gamma)//3 <= reserve(d)
    print("Integer allocations", count, "and final query bounds passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    stars()
    cubes()
    allocations()
