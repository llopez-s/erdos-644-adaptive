"""Exact local checks for Retaining both replies on a small set.

Run python -IB -S feedback/check.py in the repository root.
This does not formalize the density inputs or the limiting argument.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd
import re
from pathlib import Path


def require(test, *msg):
    if not test:
        raise AssertionError(msg)


def fano():
    # A,B,C,X_A,X_B,Q,H are numbered 0,...,6.
    lines = [{1, 2, 3}, {2, 0, 4}, {0, 1, 5},
             {0, 3, 6}, {1, 4, 6}, {2, 5, 6}, {3, 4, 5}]
    require(all(l & r for l in lines for r in lines))
    count = 0
    for abc in product(range(2), repeat=3):
        a, b, c = abc
        if sum(abc) == 1:
            omit = {3+abc.index(1)}
        elif sum(abc) == 2:
            omit = {3+abc.index(0), 6}
        elif sum(abc) == 3:
            omit = {3, 4, 5}
        else:
            omit = set()
        for h, q in product(range(2), repeat=2):
            if (h and 6 in omit) or (q and 5 in omit):
                continue
            if a and b and not c:
                require(not h and not q)
            if a == b and (a or c):
                require(not q)
            fixed = omit & {3, 4}
            in_p = not c and a != b
            freed = in_p and not h
            if freed:
                require(len(fixed) == 1)
                fixed.clear()
            extra = not c and q and not (in_p and h)
            for x, y in product(range(2), repeat=2):
                if (x and 3 in fixed) or (y and 4 in fixed) or (extra and x and y):
                    continue
                row = (*abc, x, y, q, h)
                require(any(not any(row[i] for i in line) for line in lines), row)
                count += 1
    return count


def union_counts():
    """Check that the cell counts on R exclude both sorts of holes."""
    paper = Path(__file__).with_name("paper.tex").read_text(encoding="utf-8-sig")
    for fragment in (r"u=\abs Z+\abs{D\setminus(A\cup B)}", "e=(r-u)",
                     "n-u-k", "3k-n+u-d'", "n-u-k-d'"):
        require(fragment in paper, "total hole count", fragment)
    count = 0
    for q, g, r, outside, cells in product(
            (21, 22), (6, 7), (15, 16), (0, 1, 2), product(range(3), repeat=8)):
        # cells is a tuple of multiplicities of the eight patterns on M.
        b, k = 3*q+g, 4*q+g
        n = b+k+r
        u = outside+cells[0]
        e = (r-u) % 2
        v = g-e
        d = (q+v%2, q+v//2, q+v//2)
        total = sum(d)
        require(total == b-e and (n-u-k-total) % 2 == 0)
        profile = [0]*8
        profile[7] = (3*k-n+u-total)//2
        for bit, val in zip((1, 2, 4), d, strict=True):
            profile[7-bit] = val
            profile[bit] = (n-u-k-total)//2+val
        rest = [0] + [profile[i]-cells[i] for i in range(1, 8)]
        require(sum(rest) == n-sum(cells)-outside and min(rest) == 0)
        for j, bit in enumerate((1, 2, 4)):
            require(sum(profile[i] for i in range(8) if i & bit) == k)
            load = profile[bit] + profile[7-bit] + profile[7]
            require(load == k+2*d[j]-total)
        count += 1
    return count


def accounting():
    # Covers both parities of v0. The capacities are
    # (2*l-eps, eps, eps) for v0=2*l+eps.
    for e, eps in product(range(2), repeat=2):
        for l in (1, 2, 3):
            g = 2*l+eps+e
            a = (eps, l, l)
            cap = [g-e-2*i for i in a]
            require(cap == [2*l-eps, eps, eps], cap)
            require(sum(cap[:2]) >= g-2 and min(cap) >= 0)
    # Regionwise identities behind the use of two fresh indices.
    for a, i, j in product(range(2), repeat=3):
        require((i or j)*a == j*a + i*(1-j)*a)
        require(i*(1-j)*a == i*(1-j)-i*(1-j)*(1-a))
    n = 0
    for a, b, d, t in product(range(2), repeat=4):
        # The next union avoids d*a*b. The available part outside T
        # can therefore be subtracted with a correction for d*a*b*t.
        left = d*(a ^ b)-d*(1-t)*(1-a*b)
        right = d*(a | b)-d*(1-t)-d*a*b*t
        require(left == right, a, b, d, t)
        n += 1
    return n


# Expressions are homogeneous tuples except for the last, constant coordinate.
# A stored row denotes sum(row_i * variable_i) >= 0 or > 0.
VARS = "pPzwtLlnqihHrgUAQ"
N = len(VARS) + 1


def expr(s):
    out = [0]*N
    tokens = re.findall(r"[+-]?(?:\d+[A-Za-z]?|[A-Za-z])", s)
    require("".join(tokens) == s, ("bad expression", s))
    for raw in tokens:
        sign = -1 if raw.startswith("-") else 1
        val = raw.lstrip("+-")
        if val[-1].isalpha():
            out[VARS.index(val[-1])] += sign * int(val[:-1] or "1")
        else:
            out[-1] += sign * int(val)
    return tuple(out)


def combine(x, a, y, b):
    return tuple(a*i+b*j for i, j in zip(x, y))


def constraint(s):
    l, rel, r = re.split(r"(<=|>=|>|<)", s)
    sign = 1 if rel.startswith(">") else -1
    return combine(expr(l), sign, expr(r), -sign), len(rel) == 1


def feasible(rows):
    # Fourier-Motzkin elimination, retaining open endpoints.
    while True:
        system = {}
        for v, strict in rows:
            d = gcd(*v)
            if not any(v[:-1]):
                if v[-1] < 0 or (v[-1] == 0 and strict):
                    return False
                continue
            key = tuple(x//d for x in v)
            system[key] = system.get(key, False) or strict
        if not system:
            return True

        def score(j):
            left = sum(v[j] > 0 for v in system)
            right = sum(v[j] < 0 for v in system)
            return left*right-left-right, j

        i = min(score(j) for j in range(N-1) if any(v[j] for v in system))[1]
        rows = [(v, t) for v, t in system.items() if not v[i]]
        lower = [(v, t) for v, t in system.items() if v[i] > 0]
        upper = [(v, t) for v, t in system.items() if v[i] < 0]
        for x, tx in lower:
            for y, ty in upper:
                rows.append((combine(x, -y[i], y, x[i]), tx or ty))


def hypotheses(s):
    rows = [constraint(line) for line in s.split()]
    require(feasible(rows), ("unexpected empty case", s))
    return rows


def prove(s, claims):
    rows = hypotheses(s)
    for statement in claims.split():
        v, strict = constraint(statement)
        require(not feasible(rows+[(tuple(-a for a in v), not strict)]),
                ("implication", s, statement))
    return len(claims.split())


def implications():
    # p=p0, q=p1, h=W(U1), H=W2(U1), i=W2(I1).
    # Make the intermediate bound from the two individual W2 estimates.
    first = ("h>=1+p-z H>=1+p-w H+i<=2P-2+2z q>=h-i ")
    n = prove(first, "q>=2p-2P+4-3z-w")
    # L,l,n are L1,L2,L3.
    steps = ("L>=1+p-t l>=L+p+2-3t-z n>=l+q+2-3t-z l<=2t n<=2t ")
    n += prove(steps, "6t>=2p+3-z 9t>=2p+q+5-2z")
    n += prove(first+steps+"w<=P-1",
               "9t>=4p-3P+10-5z")
    return n


def coefficient():
    # Quadratic field with Z^2=7/11. Represent a+b*Z by (a,b).
    z2 = F(7, 11)

    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c + b*d*z2, a*d + b*c)

    # The difference of the two lower bounds after multiplication
    # by 18(1+z) is 11z^2-7.
    for z in map(F, [0, 1, 2]):
        first = 3*((3+z)*(1+z)+2)
        second = 2*((10-4*z)*(1+z)+1)
        require(first-second == 11*z*z-7)
    t = (F(17, 12), F(-9, 12))
    a, b = mul(t, (6, 6))
    require((a, b) == (5+z2, 4))
    a, b = t
    require((3*(9+8*a), 24*b) == (61, -18))
    # Z lies in (.797,.798). The first bound increases for z>=Z.
    require(F(797, 1000)**2 < z2 < F(798, 1000)**2)
    require((1+F(797, 1000))**2 > 2)
    require(F(61)-18*F(798, 1000) > 0)
    require(F(1, 17) < F(3)/(61-18*F(797, 1000)))
    require(F(3)/(61-18*F(798, 1000)) < F(1, 15))


if __name__ == "__main__":
    print("Point patterns", fano())
    print("Union count regressions", union_counts())
    print("Measured region identities", accounting())
    print("Linear implications", implications())
    coefficient()
    print("Coefficient checked")
