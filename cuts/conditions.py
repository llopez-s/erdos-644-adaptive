"""Real linear necessary conditions for a counterexample, in the order of the paper."""

from fractions import Fraction
from typing import NamedTuple

from linear import System


class Reply(NamedTuple):
    h: object
    c: object
    j: object
    a: object
    e: object


def conditions():
    S = System()
    K, f = Fraction(73), Fraction(12)
    T, Q, P, L = [K - j*f for j in range(1, 5)]
    H, D_MAX = K + f, K + 2*f
    U = Fraction(2, 3)*Q

    need, clause = S.require, S.clause
    least, pos, AND, OR = S.minimum, S.positive, S.both, S.either

    def high(a, b):
        return -least(-a, -b)

    def variables(names, tag=""):
        return [S.variable(tag+n) for n in names.split()]

    x, y, z = variables("x y z")
    M = H - 2*y
    D = K - x - y
    need(x >= y, y > L, 2*x + y <= H, z > x - f, z < x + y - P)
    W = 2*f - pos(U - M)

    def spectrum(q):
        need(q >= 0)
        clause(q <= W, q >= y)
        clause(q <= M, q > U)

    def small_trace(p, q, r):
        h0 = high(2*p - Q, p + q + r - T)
        j0 = h0 + K - p - q
        c0 = Q - p
        w0 = high(y, P - q + c0)
        a0 = 2*w0 + pos(c0 - h0)
        clause(p < y, q < y, q > U, j0 >= y, p + q > P + y,
               2*q + r > Q + y, r + f > w0, q + r + 2*f > a0, p + 3*f > a0)

    def reply(name, l, r, shift=0):
        h, c, j, a = variables("h c j a", name)
        e = K - h - c - a
        need(h >= 0, h < l, c >= l, h < r + c - P, j >= 0,
             j <= z + f - l + shift, c <= K - r - z + j,
             a >= 0, a <= K - l - z, e >= 0)
        spectrum(c)
        need(h <= W)
        if name == "I":
            small_trace(c, r, h)
        if name in ("I", "G"):
            clause(r + z + h > T, c + r + z - L > Q)
        return Reply(h, c, j, a, e)

    G = reply("G", x, y)
    I = reply("I", y, x)
    F = reply("F", x, y, pos(G.h - D))
    i = S.variable("i")
    need(i >= 0, i <= F.h, F.h - i <= D, i <= x - G.h, i <= x - D)

    u = K - y - z
    B = y + least(G.a, F.a) + G.j
    C = x + u + G.j + F.j
    clause(C > T, B > T, C + B + F.h - i > 2*T)
    clause(x + u + F.j > T, B + F.h > T)
    clause(y + i + F.j + F.a > T, z + i + D > T, x + u + F.j > T)
    clause(y + F.a + F.j > T, z + F.h > T, x + u + F.j > T,
           K + x + F.h + F.j > 2*T, 2*K + i + 2*F.j + F.a > 3*T)

    def pivot(p, m, n, nu, delta):
        static = AND(m + delta + nu <= T, n + delta + nu <= Q,
                     2*m + delta <= Q, m + n + 2*delta <= p + P,
                     2*(n + delta) <= 2*p + L,
                     nu + 2*m + n + 3*delta <= 2*Q)
        E = f + m + pos(K - p - U - m) + delta
        adaptive = AND(m <= K - U, nu + delta <= U - f, n + M <= T,
                       m + E + delta <= T, n + U + m + E + delta <= 2*T,
                       n + K - p + E + delta <= 2*T)
        return OR(static, adaptive)

    def compare(tag, l, r, first, other, span):
        h, c, g, a, e = first
        m, n, j, _, ext = other
        u, v = K - r - z, K - l - z
        mu = r - Q/2
        room = T - l - u - span - mu
        lam = least(pos(room), Q - h - l, ext)
        overlap = pos(-room)
        delta = ext - lam
        b, V, Y, Z, J, O = variables("b V Y Z J O", tag)
        d = V + Z
        eps = D_MAX - l - b - d
        need(b >= Y, b <= Y + D, 0 <= Y, Y <= Q/2, 0 <= V, V <= v,
             0 <= Z, Z <= l + f - Q/2 + lam, Y + Z <= l + f + lam, eps > 0)
        spectrum(b)
        spectrum(d)
        spectrum(Y + Z)
        clause(r + a + g > T, r + a + 2*g + h + b + Z > 2*T)
        need(J >= 0, J >= V + a - v, J <= a, J <= V,
             O >= 0, O <= e, O <= K - b - d)
        clause(r + g + b - Y + J > T, Y + h + Z > T, r + g + b + h + Z + a > 2*T)
        need(-pivot(l, m, n, least(V + overlap, n), delta), r + Y > Q)

        clause(d + z > Q, 2*(z + V) > 2*l + L)
        spectrum(J + O)
        N = H - l - r
        nu = pos(least(b, d) - r + f)
        clause(N > U, -pivot(l, l + N - P, N, nu, K - b - d))

        total = h + a + g
        clause(total > T, l + J + O > T, l + d + total + O > 2*T,
               2*total + b > 2*T, 2*total > P + b, 3*total > 2*Q + b,
               2*total + l + d + O - b > 2*Q)

        def trace(p1, p2, p3, i1, i2, i3, j1, j2, j3):
            # j3 is None in the second application, where the region is empty.
            step = i2 + i3 + j1
            gamma = i1 + j2 + (0 if j3 is None else j3) + eps - y + f
            eta = pos(gamma - i1)
            c3 = 0 if j3 is None else least(eta, j3)
            c2 = eta - c3
            c1 = j1
            total = eta + c1
            t0 = high(gamma - eta, (p1 + eps - eta)/2)
            v0 = high(i2, (p2 + eps - c1 - c3)/2)
            w0 = high(i3, (p3 + eps - c1 - c2)/2)
            beta = Q/2 - eps
            theta = high(y, P + step - y)
            for mode in (0, 1):
                tmax = least(p1, U - f - eta)
                fail = [step >= y, c2 > j2]
                if mode == 0:
                    tmax = least(tmax, high(beta - eta/2, Q - p1 - eta))
                    vmax = high(beta - (c1 + c3)/2, Q - p2 - c1 - c3)
                else:
                    fail.extend([2*M > K - 2*eps + eta, 2*M > K - 2*eps + c1 + c3])
                    vmax = U - f - c1 - c3
                v = least(p2, vmax, T - total - t0 - w0)
                w = high(w0, T - total - tmax - v)
                fail.extend([v < v0, t0 > tmax, w > p3])
                # The last pair condition can be certified in three ways.
                clause(*fail, 2*w + c1 + c2 > Q - 2*eps)
                err = w + c1 + c2 + p3 - Q
                cap = K - p3 - v - c1
                clause(*fail, err > 0)
                clause(*fail, err > U - y, err + cap > theta)

        trace(d, b, l, J, 0, h, 0, a + g - J, O)
        trace(b, d, l, Y, Z, 0, z - Z, r - Y, None)

    union = least(G.j + I.j, z + f - y)
    compare("GI", x, y, G, I, union)
    compare("IG", y, x, I, G, union)
    second = least(I.j + F.j, z + f - y + pos(G.j + F.j - z - f + y))
    compare("IF", y, x, I, F, second)
    return S
