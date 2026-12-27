"""The necessary conditions in the paper. All comparisons use exact arithmetic."""

from fractions import Fraction
from typing import NamedTuple
from linear import System

K, T, P, Q = 37, 31, 19, 25
U = Fraction(50, 3)


class Reply(NamedTuple):
    h: object
    c: object
    j: object
    a: object
    e: object


def conditions():
    S = System()
    need, clause = S.require, S.clause
    least, pos, AND, OR = S.minimum, S.positive, S.both, S.either

    def variables(names, tag=""):
        return [S.variable(tag+n) for n in names.split()]

    x, y, z = variables("x y z")
    M = 43 - 2*y
    D = K - x - y
    need(x >= y, y > 13, 2*x + y <= 43, z > x - 6, z < x + y - P)

    def spectrum(q):
        need(q >= 0)
        clause(q <= 12, q >= y)
        clause(q <= M, q > U)

    def reply(name, l, r, shift=0):
        h, c, j, a = variables("h c j a", name)
        e = K - h - c - a
        need(h >= 0, h < l, c >= l, h < r + c - P,
             j >= 0, j <= z + 6 - l + shift, c <= K - r - z + j,
             a >= 0, a <= K - l - z, e >= 0)
        spectrum(c)
        return Reply(h, c, j, a, e)

    G = reply("G", x, y)
    I = reply("I", y, x)
    F = reply("F", x, y, pos(G.h - D))
    i = S.variable("i")
    need(i >= 0, i <= F.h, F.h - i <= D, i <= x - G.h, i <= x - D)

    # Two partitions of the surviving pairs for B,C,E,G,F.
    u = K - y - z
    A = x + u + G.j + F.j
    B = y + least(G.a, F.a) + G.j
    clause(A > T, B > T, A + B + F.h - i > 2*T)
    clause(x + u + F.j > T, B + F.h > T)
    # Three-block tests for B,C,E,F.
    clause(y + i + F.j + F.a > T, z + i + D > T, x + u + F.j > T)
    clause(y + F.a + F.j > T, z + F.h > T, x + u + F.j > T,
           K + x + F.h + F.j > 2*T, 2*K + i + 2*F.j + F.a > 3*T)

    def pivot(p, m, n, nu, delta):
        """Sufficient static or adaptive fits for a common pair of anchors."""
        static = AND(m + delta + nu <= T, n + delta + nu <= Q,
                     2*m + delta <= Q, m + n + 2*delta <= p + P,
                     2*(n + delta) <= 2*p + 13, nu + 2*m + n + 3*delta <= 2*Q)
        L = U - 6
        E = 6 + m + pos(K - p - L - 6 - m) + delta
        adaptive = AND(m <= K - U, nu + delta <= L, n + M <= T,
                       m + E + delta <= T, n + U + m + E + delta <= 2*T,
                       n + K - p + E + delta <= 2*T)
        return OR(static, adaptive)

    def low(p, b, d, eps):
        """Colour closing with a small intersection. p is the double opposite W."""
        qB, qC = d - 12 + eps, b - 12 + eps
        h0 = p + 6 - y
        hb, hc = (y + qB - qC)/2, (y + qC - qB)/2
        return AND(12 + 2*eps < y, p + 12 + eps < 2*y, h0 > 0,
                   hb > 0, hc > 0, hb <= d, hc <= b,
                   2*least(hb, 12) + qC <= Q, 2*least(hc, 12) + qB <= Q,
                   K + 2*eps <= 2*Q)

    def bridge(p, r, b, d, eps):
        """Choose an additional reply opposite the smaller of b,d."""
        N = 43 - p - r
        qW = p - 12 + eps
        side = least(b, d)
        spare = least(qW, U - N)
        for s in (0, spare):
            n = N if isinstance(s, int) else least(N + s, M)
            m = p + n - P
            delta = qW - s
            nu = pos(side - r + 6 + s)
            clause(N > U, s > r - 6, p + n + r > 44, -pivot(p, m, n, nu, delta))

    def compare(tag, l, r, R, A, span):
        """A comparison reply W. The local orientation has BE of size l, BC of size r."""
        h, c, g, a, e = R
        m, n, j, _, ext = A
        u, v = K - r - z, K - l - z
        room = T - l - u - span
        overlap = pos(-room)
        lam = least(pos(room), T - h - l - 6, ext)
        delta = ext - lam
        b, V, Y, Z, J, L = variables("b V Y Z J L", tag)
        d = V + Z
        eps = 49 - l - b - d
        need(b >= Y, b <= Y + D, 0 <= Y, Y <= r, V >= 0, V <= v,
             Z >= 0, Z <= l + 6 - r + lam, Y + Z <= l + 6 + lam, eps > 0)
        spectrum(b)
        spectrum(d)
        # Standard star inequality, and the minimum middle entry.
        clause(b > Q, d > Q,
               l + b + d < T + (2*l - Q) + pos(2*b - Q) + pos(2*d - Q))
        clause(b > U, d > U, b >= y, d >= y)
        # Two comparison covers, the pivot on A and the pivot on C.
        clause(r + a + g > T, r + a + 2*g + h + b + Z > 2*T)
        need(J >= 0, J >= V + a - v, J <= a, J <= V,
             L >= 0, L <= e, L <= K - b - d)
        clause(r + g + b - Y + J > T, Y + h + Z > T, r + g + b + h + Z + a > 2*T)
        need(-pivot(l, m, n, least(V + overlap, n), delta), r + Y > Q)
        # Gap test on B,R,W.
        q = J + L
        clause(q > 12, b > P, h - q > y - 12, q - h > y - 12,
               h + q < b + 30 - 2*y)
        # Closing tests on B,E,W.
        for p0, b0, d0 in ((l, b, d), (b, l, d), (d, l, b)):
            need(-low(p0, b0, d0, eps))
        bridge(l, r, b, d, eps)

    union = least(G.j + I.j, z + 6 - y)
    compare("GI", x, y, G, I, union)
    compare("IG", y, x, I, G, union)
    limit = z + 6 - y
    second_union = least(I.j + F.j, limit + pos(G.j + F.j - limit))
    compare("IF", y, x, I, F, second_union)
    return S
