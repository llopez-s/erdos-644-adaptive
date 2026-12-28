"""Real linear necessary conditions for a counterexample, in the order of the paper."""

from fractions import Fraction
from linear import System

class SharedSystem(System):
    """Reuse an earlier minimum only for identical ordered affine inputs."""

    def __init__(self):
        super().__init__()
        self.cache = {}

    def minimum(self, *args):
        key = tuple(tuple(sorted(self.lin(a).terms.items())) for a in args)
        if key not in self.cache:
            self.cache[key] = super().minimum(*args)
        return self.cache[key]


def conditions():
    S = SharedSystem()
    K, f = Fraction(6), Fraction(1)
    T, Q, P, L = [K - j*f for j in range(1, 5)]
    H, D_MAX = K + f, K + 2*f
    U = Fraction(2, 3)*Q

    need, clause = S.require, S.clause
    least, pos = S.minimum, S.positive

    def high(a, b):
        return -least(-a, -b)

    def variables(names):
        return [S.variable(n) for n in names.split()]

    x, y, z = variables("x y z")
    M = H - 2*y
    D = K - x - y
    need(x >= y, y > L, 2*x + y <= H, z > x - f, z < x + y - P)
    W = 2*f - pos(U - M)

    def spectrum(q):
        need(q >= 0)
        clause(q <= W, q >= y)
        clause(q <= M, q > U)

    # First reply G.
    h, c, g, a = variables("h c g a")
    e = K - h - c - a
    need(h >= 0, c >= x, h < y + c - P, g >= 0, g <= z + f - x,
         c <= K - y - z + g, a >= 0, a <= K - x - z, e >= 0)
    clause(y + z + h > T, c + y + z - L > Q)

    # Second reply W.
    l, r = x, y
    b, V, Y, Z, J, O = variables("b V Y Z J O")
    d = V + Z
    eps = D_MAX - l - b - d
    need(b >= Y, b <= Y + D, 0 <= Y, Y <= Q/2, 0 <= V, V <= K - l - z,
         0 <= Z, Z <= l + f - Q/2, Y + Z <= l + f, eps > 0)
    spectrum(b)
    spectrum(d)
    spectrum(Y + Z)
    # C5, C6.
    need(Y + Z + z > Q)
    clause(l + Y + Z > T, r + d > T, z + b > T, 2*(Y + Z) > l + P)
    clause(r + a + g > T, r + a + 2*g + h + b + Z > 2*T)
    need(J >= 0, J >= V + a - (K - l - z), J <= a, J <= V,
         O >= 0, O <= e, O <= K - b - d)
    clause(r + g + b - Y + J > T, Y + h + Z > T, r + g + b + h + Z + a > 2*T)
    need(r + Y > Q)

    # C4 and the two product assignments C7 and C8.
    clause(d + z > Q, z + V + Y > l + P, 2*(z + V) > 2*l + L + D - b + Y)
    b1 = b - Y
    a2, b2, a3, b3 = J + O, r - Y, h, Z
    clause(Y + b1 + a2 + b2 > T, Y + a3 + b3 > T,
           2*Y + 2*b1 + a2 + b2 + c > 2*T, 3*Y + K + 2*b1 + b2 + b3 > 3*T)
    clause(b + c > T, Y + h + Z > T, r + J + O > T, 3*Y + K + b1 + Z + r - Y > 3*T)

    spectrum(J + O)

    # Force CH > T-l and BH > Q-r with a third query.
    tX = l - r + z - f
    tY = 2*r - Q
    sup = f + l + tY
    # Colour B,E,W. The first marked double lies outside BH.
    clause(tY > Y, sup + eps > T, 2*(sup - (Q-r)) > Q,
           2*tY + 2*K-l-r-Y-d > Q,
           2*tX + D-b+Y + K-l-z-V > Q,
           sup + f + z + K-l-b > 2*Q,
           sup + T - r + K-l-d > 2*Q,
           2*sup + K - b - d > 2*Q)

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
        # First choice. The improved endpoint uses the first double's actual trace.
        D1 = high(beta - eta/2, P + y - p1 - eps - j2 - (0 if j3 is None else j3))
        tmax = least(p1, U - f - eta, D1)
        vmax = high(beta - (c1 + c3)/2, Q - p2 - c1 - c3)
        v = least(p2, vmax, T - total - t0 - w0)
        w = high(w0, T - total - tmax - v)
        fail = [c2 > j2, v < v0, t0 > tmax, w > p3]
        # Three ways to control the last index. The last uses a conjunction.
        clause(*fail, 2*w + c1 + c2 > Q - 2*eps)
        err = w + c1 + c2 + p3 - Q
        cap = K - p3 - v - c1
        clause(*fail, err > 0)
        clause(*fail, err > U - y, err + cap > theta)

        # Second choice, with two simultaneous intervals.
        rho = y - f - eps - j2 - (0 if j3 is None else j3) + eta
        budget = T - total
        d2, d3 = theta - 2*f - c3, theta - 2*f - c2
        bound = least(p1, U - f - eta, budget - v0 - w0,
                      budget + d2 + rho - 2*v0, budget + d3 + rho - 2*w0)
        t = least(bound, D1)
        gain = least(rho, t - (gamma - eta))
        amount = budget - t
        V1 = least(p2, Q - p2 - c1 - c3 + U - y + gain, (amount + d2 + gain)/2)
        W1 = least(p3, Q - p3 - c1 - c2 + U - y + gain, (amount + d3 + gain)/2)
        clause(c2 > j2, t < t0, gain < 0, V1 < v0, W1 < w0, V1 + W1 < amount)

        # Third choice, only for the earlier edge C.
        if j3 is None:
            cap = U - f
            amount = K - U - j1
            C2 = least(j2, 2*cap - p1 - eps)
            gain = y - f - eps - j2 + least(C2, cap - i1)
            V1 = least(p2, Q - p2 - j1 + U - y + gain,
                       (amount + theta - 2*f + gain)/2)
            W1 = least(p3, Q - p3 - j1 - C2 + U - y + gain,
                       (amount + theta - 2*f - C2 + gain)/2)
            vlo = high(i2, (p2 + eps - j1)/2)
            wlo = high(i3, (p3 + eps - j1 - C2)/2)
            clause(C2 < 0, C2 > j2, C2 > cap, cap > p1 + C2,
                   gain < 0, least(M, U) > Q + y - p1 - eps - j2 + C2, C2 + p1 + eps > 2*cap,
                   vlo > V1, wlo > W1, vlo + wlo > amount, V1 + W1 < amount)

    trace(d, b, l, J, 0, h, 0, a + g - J, O)
    trace(b, d, l, Y, Z, 0, z - Z, r - Y, None)

    return S
