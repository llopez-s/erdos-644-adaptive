#!/usr/bin/env python3
"""Check the 762 <= K < 764 obstruction using exact affine segments.

Independent review by OpenAI Codex (GPT-6). Python standard library only.
This file needs only endpoints.txt, not any formula builder or certificate.
The separate proof of inconsistency at K = 764 is outside this checker.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import sys


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@dataclass(frozen=True)
class Segment:
    left: Fraction
    right: Fraction

    def __neg__(self):
        return Segment(-self.left, -self.right)

    def __add__(self, value):
        value = as_segment(value)
        return Segment(self.left+value.left, self.right+value.right)

    __radd__ = __add__

    def __sub__(self, value):
        return self + (-as_segment(value))

    def __rsub__(self, value):
        return as_segment(value) + (-self)

    def __mul__(self, scalar):
        require(isinstance(scalar, (int, Fraction)), "non-affine product")
        return Segment(self.left*scalar, self.right*scalar)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * Fraction(1, scalar)


def as_segment(x):
    if isinstance(x, Segment):
        return x
    require(isinstance(x, (int, Fraction)), "inexact scalar")
    return Segment(Fraction(x), Fraction(x))


class SegmentProof:
    def __init__(self, columns):
        self.columns = columns
        self.aux = iter([4] + list(range(15, 52)))
        self.checked = 0
        self.minima = 0
        self.open_only = {}
        self.common = Counter()
        self.clause([1])  # constant true

    def clause(self, weak=(), strict=()):
        """At least one fixed slack must stay nonnegative or positive."""
        self.checked += 1
        admissible = []
        for is_strict, group in ((False, weak), (True, strict)):
            for raw in group:
                gap = as_segment(raw)
                if gap.left < 0 or gap.right < 0:
                    continue
                if is_strict and gap.left == 0:
                    continue
                admissible.append((gap, is_strict))
        require(admissible, f"no common literal in clause {self.checked}")
        self.common[len(admissible)] += 1
        # The right endpoint itself can fail strict tests. Distinguish such
        # clauses from those that have a different witness at that endpoint.
        if (all(as_segment(g).right < 0 for g in weak)
                and all(as_segment(g).right <= 0 for g in strict)):
            self.open_only[self.checked] = tuple(g.left for g, _ in admissible)

    def weak(self, *gaps):
        for gap in gaps:
            self.clause([gap])

    def positive(self, *gaps):
        self.clause(strict=gaps)

    def exclude(self, *allowed_slacks):
        self.positive(*(-s for s in allowed_slacks))

    def minimum(self, *args):
        # A column below every input at both ends stays below every input.
        # The last clause demands equality to one and the same input at both
        # ends, so interpolation gives the actual minimum throughout.
        idx = next(self.aux)
        m = self.columns[idx]
        self.minima += 1
        self.weak(*(arg-m for arg in args))
        self.clause([m-arg for arg in args])
        return m

    def maximum(self, *args):
        return -self.minimum(*(-arg for arg in args))


def verify(lines):
    ends = [tuple(map(Fraction, line.split())) for line in lines]
    require(len(ends) == 2 and all(len(row) == 52 for row in ends),
            "expected two rows of 52 coordinates")
    require((ends[0][0], ends[1][0]) == (762, 764), "wrong interval")
    columns = [Segment(a, b) for a, b in zip(*ends)]
    proof = SegmentProof(columns)
    minimum, maximum = proof.minimum, proof.maximum
    weak, positive, exclude = proof.weak, proof.positive, proof.exclude
    K, x, y, z = columns[:4]
    h, c, g, a, b, V, Y, Z, J, L = columns[5:15]
    f = 127
    T, Q, P, Lambda = (K-n*f for n in range(1, 5))
    U = 2*Q/3
    M, D, d = K+f-2*y, K-x-y, V+Z
    cap = U-f
    eps = K+2*f-x-b-d

    weak(x-y)
    positive(y-Lambda)
    weak(K+f-2*x-y)
    positive(z-x+f)
    positive(x+y-P-z)
    low = 2*f-maximum(0, U-M)

    def spectrum(q):
        weak(q)
        proof.clause([low-q, q-y])
        proof.clause([M-q], [q-U])

    weak(h, c-x)
    positive(y+c-P-h)
    weak(g, z+f-x-g, K-y-z+g-c, a, K-x-z-a, K-h-c-a)
    positive(y+z+h-T, c+y+z-Lambda-Q)
    weak(b-Y, Y+D-b, Y, Q/2-Y, V, K-x-z-V, Z, x+f-Q/2-Z, x+f-Y-Z)
    positive(eps)
    for q in (b, d, Y+Z):
        spectrum(q)
    positive(z+Y+Z-Q)  # C5
    positive(x+Y+Z-T, y+d-T, z+b-T, 2*(Y+Z)-x-P)  # C6
    positive(y+a+g-T, y+a+2*g+h+b+Z-2*T)  # C1
    weak(J, J-V-a+K-x-z, a-J, V-J, L, K-h-c-a-L, K-b-d-L)
    positive(y+g+b-Y+J-T, Y+h+Z-T, y+g+b+h+Z+a-2*T)  # C2
    positive(y+Y-Q)  # C3
    positive(d+z-Q, z+V+Y-x-P, 2*(z+V)-2*x-Lambda-D+b-Y)  # C4
    a1, b1, a2, b2, a3, b3 = c, b-Y, h, Z, J+L, y-Y
    exclude(T-Y-b1-a3-b3, T-Y-a2-b2, 2*T-2*Y-2*b1-a3-b3-a1,
            3*T-3*Y-K-2*b1-b3-b2)  # C8
    exclude(T-Y-a1-b1, T-Y-a2-b2, T-Y-a3-b3, 3*T-3*Y-K-b1-b2-b3)  # C7
    spectrum(J+L)
    require(proof.checked == 56, "unexpected comparison clause count")

    for name, (p1,p2,p3), (i1,i2,i3), (j1,j2,j3) in (
            ("R", (d,b,x), (J,0,h), (0,a+g-J,L)),
            ("C", (b,d,x), (Y,Z,0), (z-Z,y-Y,0))):
        gamma = i1+j2+j3+eps-y+f
        eta = maximum(0, gamma-i1)
        c3 = minimum(eta, j3) if name == "R" else 0
        c1, c2 = j1, eta-c3
        budget = T-c1-c2-c3
        t0 = maximum(gamma-eta, (p1+eps-c2-c3)/2)
        v0 = maximum(i2, (p2+eps-c1-c3)/2)
        w0 = maximum(i3, (p3+eps-c1-c2)/2)
        theta = maximum(y, P+i2+i3+j1-y)
        D1 = maximum(Q/2-eps-eta/2, Q-p1-eta)
        top = minimum(p1, cap-eta, D1)
        D2 = maximum(Q/2-eps-(c1+c3)/2, Q-p2-c1-c3)
        v = minimum(p2, D2, budget-t0-w0)
        w = maximum(w0, budget-top-v)
        prefix = j2-c2, v-v0, top-t0, p3-w
        error = w+c1+c2+p3-Q
        exclude(*prefix, Q-2*eps-2*w-c1-c2)
        exclude(*prefix, -error)
        exclude(*prefix, U-y-error, theta-(w-v+2*f+c2))

        def high_pair(amount, gain, cut2, cut3):
            high_v = minimum(p2, Q-p2-c1-cut3+U-y+gain,
                             (amount+theta-2*f-cut3+gain)/2)
            high_w = minimum(p3, Q-p3-c1-cut2+U-y+gain,
                             (amount+theta-2*f-cut2+gain)/2)
            return high_v, high_w

        rho = y-f-eps-j2-j3+eta
        bound = minimum(p1, cap-eta, budget-v0-w0,
                        budget+theta-2*f-c3+rho-2*v0,
                        budget+theta-2*f-c2+rho-2*w0)
        t = minimum(bound, D1)
        gain = minimum(rho, t-gamma+eta)
        amount = budget-t
        v1, w1 = high_pair(amount, gain, c2, c3)
        exclude(j2-c2, t-t0, gain, v1-v0, w1-w0, v1+w1-amount)

        if name == "C":
            c2 = maximum(eta, maximum(2*M-K+2*eps, cap-p1))
            amount = K-U-c1
            gain = y-f-eps-j2+minimum(c2, cap-i1)
            v1, w1 = high_pair(amount, gain, c2, 0)
            # v0 does not change, since c3 remains zero.
            w0 = maximum(i3, (p3+eps-c1-c2)/2)
            exclude(c2, j2-c2, cap-c2, p1+c2-cap, gain, K-2*eps+c2-2*M,
                    2*cap-c2-p1-eps, v1-v0, w1-w0, amount-v0-w0, v1+w1-amount)

    require((proof.checked, proof.minima) == (192, 38), "incomplete reconstruction")
    return proof


def default_path():
    root = Path(__file__).resolve().parent
    local = root / "endpoints.txt"
    return local


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path()
    result = verify(path.read_text(encoding="ascii").splitlines())
    print(f"PASS. {result.checked} clauses on [762,764), including "
          f"{result.minima} auxiliary extrema.")
    print("Clauses false for the given right endpoint:", *result.open_only)
