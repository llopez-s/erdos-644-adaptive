"""Selected local arithmetic implications from the proof, checked with Z3.

Each test uses the local hypotheses in the argument. In particular these
checks do not supply a proof that a configuration satisfies the hypotheses.
"""

from z3 import And, If, Implies, Not, Or, Reals, SolverFor, is_false, unsat

K, f, T, Q, P, U = 413, 67, 346, 279, 212, 186
x, y, z, p, q, r, h, a, b, d, c, j, w, g, alpha, s = Reals("x y z p q r h a b d c j w g alpha s")


def pos(a):
    return If(a > 0, a, 0)


def mm(a, b):
    return If(a > b, a, b)


def m(a, b):
    return If(a < b, a, b)


count = 0


def verify(label, hyps, *claims):
    global count
    test = SolverFor("QF_LRA")
    test.add(*hyps)
    test.add(Not(And(*claims)))
    result = test.check()
    if result != unsat:
        print(label, result, test.model())
        for i, cl in enumerate(claims):
            if is_false(test.model().eval(cl)):
                print("failed", i, cl)
        raise AssertionError
    count += len(claims)


def row1(p, q, r, h, a, b, d, T=346):
    return And(q + h + b <= T, r + h + d <= T, p + a <= T, K + p + 2 * h + b + d <= 3 * T)


def row2(p, q, r, h, a, b, d, T=346):
    return And(
        q + r + h + d <= T,
        p + a <= T,
        q <= T,
        K + p + h + d <= 2 * T,
        2 * q + r + h + d + b <= 2 * T,
        K + p + q + h + d + b <= 3 * T,
    )


def row3(p, q, r, h, a, b, d, T=346):
    return And(r + h + d <= T, p + a <= T, q + b <= T, K + p + h + d <= 2 * T)


def row4(p, q, r, h, a, b, d, T=346):
    return And(
        p + a <= T,
        r + h + b + d <= T,
        q + r + 2 * h + 2 * b + d <= 2 * T,
        K + p + 2 * h + 2 * b + d <= 3 * T,
    )


def valid(p, q, r, h, a, b, d):
    return [
        p >= 0,
        q >= 0,
        r >= 0,
        h >= 0,
        a >= 0,
        b >= 0,
        d >= 0,
        h <= p,
        a <= K - q - r,
        b <= K - p - r,
        d <= K - p - q,
        h + a + b + d <= K,
    ]


sig = p + q + r
t = T + alpha
terms = valid(p, q, r, h, a, b, d) + [
    alpha > 0,
    p <= U + alpha,
    p <= Q,
    p > f,
    p >= q,
    q >= r,
    2 * q <= Q,
    sig < mm(T, 2 * p + f),
    h <= pos(sig - T),
    Implies(sig <= T, b <= f + q),
]
verify("middle initial", terms, h + q + b <= T, h + r + d <= T)
verify("middle row I", terms + [h > 0, p + a <= t], row1(p, q, r, h, a, b, d, t))
ell = p + a - t
verify(
    "middle duplicated",
    terms + [ell > 0],
    ell <= a,
    sig + h + b + d + 2 * ell <= 2 * t,
    K + 2 * p + h + b + d + ell <= 3 * t,
)
for Q0, R0, B0, D0 in ((q, r, b, d), (r, q, d, b)):
    verify(
        "middle overflow",
        terms + [ell > 0, h + Q0 + B0 + ell > t],
        D0 < p + Q0 - Q - 2 * alpha,
        p + R0 + D0 <= t,
        2 * p + R0 + D0 + a <= 2 * t,
        K + 2 * p + h + B0 + D0 <= 3 * t,
    )
lo = 480 - 2 * p
terms = [p > U, p >= q, q >= r, r >= 0, q <= lo]
verify(
    "lexicographic large",
    terms + [p >= P + q],
    lo <= 56,
    p + 2 * lo <= 324,
    2 * p + f + 2 * lo <= 2 * T,
    5 * p + 2 * f + 2 * lo + 2 * m(lo, p - P) <= 1362,
)
verify(
    "lexicographic small",
    terms + [p < P + q, a >= p, a <= 480 - p - q, h + b <= K - a, Implies(p >= P, h + b <= lo)],
    K - p + r < T,
    h + q + b <= T,
    2 * p + a <= 2 * T,
    K + 2 * p + h + b <= 3 * T,
)
mini = [x >= y, 2 * y > Q, 2 * x + y <= 480, z >= 0, z < x + y - P]
M = 480 - 2 * y
S0 = 134 - pos(U - M)
V = 480 - p - U
n = K - p
verify(
    "band",
    mini + [M < U, S0 < p, p <= 134, b >= y, d >= y, b <= M, d <= V],
    V > 0,
    V <= U,
    M + V <= T,
    b + U >= n,
    d + V >= n,
    p + b + d <= 480,
    3 * K + p + b + d - 2 * T <= 3 * T,
)
g = z + f - x
verify(
    "G nonpositive",
    mini
    + [g <= 0, c >= x, c <= 480 - x - y, h >= 0, h < y + c - P, h + a <= K - x, a <= K - x - z],
    If(y + z + h <= T, row2(x, y, z, h, c, a, 0), row3(x, y, z, h, c, a, 0)),
)
rg = mini + [g > 0]
verify("range", rg, x + y < K, 2 * x < 335, y <= 160, y > 145, z < 108)
D = K - x - y
ell = pos(h - D)
verify("F budget", rg + [h >= 0, h < 268 - x], D < x, ell < y - 145, 2 * g + ell < z)
verify(
    "F total",
    rg + [h >= 0, h < 268 - x, p >= x, p <= 480 - x - y + ell, q >= 0, q < x, Or(p <= M, p > U)],
    p + q + y < 491,
)
for l, r0 in ((x, y), (y, x)):
    inner = rg + [
        h >= 0,
        h < 268 - l,
        c >= l,
        c <= 480 - x - y,
        r0 + z + h <= T,
        c + r0 + z - 145 <= Q,
        a >= 0,
        b >= 0,
        a <= K - r0 - z,
        b <= z + f,
    ]
    verify(
        "J first",
        inner + [a >= y, b < r0 + a - P, 0 <= j, j <= b, w <= K - l - z],
        row3(l, r0, z, j, a, w, b - j),
    )
    verify(
        "J second",
        inner + [b >= l, a < r0 + b - P, j >= 0, j <= a, w <= K - a - b],
        If(r0 + h + a <= T, row2(c, r0, h, j, b, w, a - j), row3(c, r0, h, j, b, w, a - j)),
    )
    verify(
        "C3",
        rg + [b >= 0, r0 + b <= Q],
        z + b <= T,
        2 * z <= Q,
        z + r0 <= l + P,
        2 * r0 <= 2 * l + 145,
        b + 2 * z + r0 <= 2 * Q,
    )
    verify(
        "GM",
        rg
        + [
            h >= 0,
            h < 268 - l,
            q >= 0,
            q <= S0,
            b > U,
            b <= T - S0,
            h - q <= y - 134,
            q - h <= y - 134,
            h + q >= b + 335 - 2 * y,
        ],
        K - h - q > y,
        row1(b, q, h, b - y + f, S0, K - b - h, K - b - q),
    )
p = c
q = x
r = w
h0 = mm(2 * p - Q, p + q + r - T)
j0 = h0 + K - p - q
c0 = Q - p
w0 = mm(y, P - q + c0)
a0 = 2 * w0 + pos(c0 - h0)
base = rg + [
    p >= y,
    p <= 480 - x - y,
    q >= y,
    r >= 0,
    r < x + p - P,
    r < y,
    q <= U,
    j0 < y,
    p + q <= P + y,
    2 * q + r <= Q + y,
    r + f <= w0,
    q + r + 2 * f <= a0,
    p + 3 * f <= a0,
]
verify("small trace", base, h0 >= 0, h0 <= p, q + r + p - h0 + pos(K - q - r - (T - p)) <= T)
C = h + d
base = base + valid(p, q, r, h, a, b, d) + [h <= h0, a <= T - p, a >= y, C <= 134, C < q + a - P]
verify(
    "small trace II-IV",
    base,
    If(
        C <= c0,
        If(q + r + C <= T, row2(p, q, r, h, a, b, d), row3(p, q, r, h, a, b, d)),
        row4(p, q, r, h, a, b, d),
    ),
)
p, q, r = Reals("p q r")
eps = 547 - p - q - r
qB = K - p - q
qE = K - p - r
qW = K - q - r
h0 = p + f - y
ub = (y + qB - qE) / 2
ue = (y + qE - qB) / 2
base = rg + [
    eps > 0,
    134 + 2 * eps <= y,
    p + 134 + eps <= 2 * y,
    K + 2 * eps <= 2 * Q,
    h0 > 0,
    0 < ub,
    ub <= r,
    0 < ue,
    ue <= q,
    2 * m(ub, S0) + qE <= Q,
    2 * m(ue, S0) + qB <= Q,
    h >= 0,
    h <= h0,
    0 <= a,
    a <= qB,
    0 <= b,
    b <= qE,
    0 <= j,
    j <= ub,
    0 <= w,
    w <= ue,
    j + w <= S0,
]
s = h + j + w + a + b
verify(
    "Low",
    base,
    s <= T - eps,
    2 * h + a + b <= Q,
    2 * j + b <= Q,
    2 * w + a <= Q,
    s + j + w - h + qW <= 2 * Q,
    s + a + h + w - j + qB <= 2 * Q,
    s + b + h + j - w + qE <= 2 * Q,
)
print("Verified", count, "local arithmetic implications.")
