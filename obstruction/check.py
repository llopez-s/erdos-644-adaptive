"""Diagnostics for Two residual families at an eight-edge obstruction.

Use python -IB check.py with Python 3.10 or newer. Only the standard library is needed.
The paper contains a separate proof for arbitrary positive integers.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from random import Random


def labels():
    a, b = {"A0", "A1", "A2"}, {"B1", "B2", "B3"}
    private = {f"P{i}{j}" for i in [1, 2] for j in [1, 2, 3]}
    size = {v: 2 for v in a | b}
    size.update({v: 1 for v in private | {"D"}})
    H = {"F": a | {"D"}, "G": b | {"D"}}
    for i, j in product([1, 2], [1, 2, 3]):
        H[f"E{i}{j}"] = {f"A{i}", f"P{i}{j}"} | (b - {f"B{j}"})
    assert len(size) == 13 and len(H) == 8
    for E in H.values():
        assert sum(size[x] for x in E) == 7
    pairs = list(combinations_with_replacement(sorted(size) + ["outside"], 2))
    hits = {p: {e for e, v in H.items() if not set(p).isdisjoint(v)} for p in pairs}
    assert max(map(len, hits.values())) == 7
    for e in H:
        assert set(H) - {e} in hits.values()
    for i in [1, 2]:
        idx = {"F"} | {f"E{i}{j}" for j in (1, 2, 3)}
        assert all(f"A{i}" in p for p in pairs if idx <= hits[p])
    U, V = H["G"], H["E21"]
    assert U & V == {"B2", "B3"}
    rows = (U ^ V, H["E22"], H["E23"], H["E12"], H["E13"])
    assert all("A1" not in E for E in (U, V, *rows[1:3]))
    assert all("A2" not in E for E in rows[3:])
    weight = {v: sum(v in E for E in rows) for v in size if v not in {"A1", "A2"}}
    assert {v for v in weight if weight[v] >= 3} == {"B1"}
    assert {v for v in weight if weight[v] >= 2} == b
    layers = [sum(size[v] for v in weight if weight[v] >= j) for j in range(1, 6)]
    assert layers == [12, 6, 2, 2, 2]
    print(f"PASS. {len(pairs)} label pairs. Weights by level in units of a: {layers}.")


class Row(Counter):
    """Affine expression with integer coefficients, constant indexed by '1'."""

    def __add__(self, other):
        if type(other) is int:
            other = Row({"1": other})
        z = self.copy()
        z.update(other)
        return Row(z)

    __radd__ = __add__

    def __mul__(self, c):
        return Row({k: c*v for k, v in self.items()})

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other * (-1)


def arithmetic():
    a, s, t, b, d, p, R, g, n, z, c = [Row({k: 1}) for k in "astbdpRgnzc"]
    # b = b_1, d = b_2 + b_3, n = |M outside G union E_21|, z = |L cap M|.
    # Every listed left side is nonnegative in the main case.
    residual = (4*b + 2*d + p - 4*s) + (7*a - b - d - p - R)
    first = residual + 3*(6*a - t + 1 - b) + (4*a - d)
    assert first == 7*a + 3*(6*a - t + 1) + 4*a - 4*s - R
    second = (7*a - 2*s + g - n) + (n + b + g + R - z) + (z - s)
    proof = first + second + 2*(4*a - s + 1 - g) + (6*a - t + 1 - b)
    assert proof + 9*(s + 2*a - t) == 68*a + 6 - 13*t
    # In the small-t case this remainder equals 16a-7.
    assert 68*a + 6 - 13*t - 13*(4*a + 1 - t) == 16*a - 7
    # Check the transition from the weighted lemma to the corollary.
    h = t - 4*a - 2*c - 1
    cap = 7*a + 6*a + c - h + 3*(2*a + c - h)
    final = 7*a + 2*(4*a + c) + 2 + cap - 9*(t - 2*a - c)
    assert final == 68*a + 23*c + 6 - 13*t
    assert final - 13*(4*a + 2*c + 1 - t) == 16*a - 3*c - 7
    assert Fraction(3, 4) - Fraction(68, 91) == Fraction(1, 364)
    print("PASS. Direct inequality, small case, perturbation estimate and coefficient.")


def score_check():
    # A vertex in L and M is either outside the union, in exactly one of
    # the two edges or in both. The indicator inequalities are independent
    # of multiplicities. Bits record membership in L,M,U,V, respectively.
    for l, m, u, v in product([0, 1], repeat=4):
        assert m*u + m*v + m*(1-u)*(1-v) == m + m*u*v
        assert l*m <= m*(1-u)*(1-v) + m*u*v + l*(u ^ v)
        assert l*m + m*u + m*v <= m + 2*m*u*v + l*(u ^ v)
    # The sum after the first h weights is counted exactly by levels.
    rng = Random(644)
    for _ in range(2000):
        weights = sorted((rng.randrange(6) for _ in range(rng.randrange(90))), reverse=True)
        k, h = rng.randrange(1, 80), rng.randrange(110)
        levels = [sum(w >= j for w in weights) for j in range(1, 6)]
        assert sum(weights[h:h+k]) == sum(min(k, max(0, v-h)) for v in levels)
    for q in range(1, 257):
        k, t, h = 2*q+1, q+1, q
        U, V = set(range(k)), set(range(q, k+q))
        w = [int(x in (U ^ V)) + 4*(x in U) for x in range(3*q+1)]
        levels = [sum(v >= j for v in w) for j in range(1, 6)]
        assert levels == [3*q+1, k, k, k, q]
        assert 9*t == k + 2*len(U & V) + 2 + sum(min(k, max(0, v-h)) for v in levels)
    print("PASS. 16 indicator patterns, 2000 level counts and 256 equality examples.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    labels()
    arithmetic()
    score_check()
