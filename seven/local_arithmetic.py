"""Selected local arithmetic implications from the proof, checked with Z3.

Each test uses the local hypotheses in the argument. In particular these
checks do not supply a proof that a configuration satisfies the hypotheses.
"""

from z3 import And, If, Implies, Not, Or, Reals, SolverFor, is_false, unsat

K, f, T, Q, P, U = 80, 13, 67, 54, 41, 36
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


def row1(p, q, r, h, a, b, d, T=67):
    return And(q + h + b <= T, r + h + d <= T, p + a <= T, K + p + 2 * h + b + d <= 3 * T)


def row2(p, q, r, h, a, b, d, T=67):
    return And(
        q + r + h + d <= T,
        p + a <= T,
        q <= T,
        K + p + h + d <= 2 * T,
        2 * q + r + h + d + b <= 2 * T,
        K + p + q + h + d + b <= 3 * T,
    )


def row3(p, q, r, h, a, b, d, T=67):
    return And(r + h + d <= T, p + a <= T, q + b <= T, K + p + h + d <= 2 * T)


def row4(p, q, r, h, a, b, d, T=67):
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
lo = 93 - 2 * p
terms = [p > U, p >= q, q >= r, r >= 0, q <= lo]
verify(
    "lexicographic large",
    terms + [p >= P + q],
    lo <= 11,
    p + 2 * lo <= 63,
    2 * p + f + 2 * lo <= 2 * T,
    5 * p + 2 * f + 2 * lo + 2 * m(lo, p - P) <= 264,
)
verify(
    "lexicographic small",
    terms + [p < P + q, a >= p, a <= 93 - p - q, h + b <= K - a, Implies(p >= P, h + b <= lo)],
    K - p + r < T,
    h + q + b <= T,
    2 * p + a <= 2 * T,
    K + 2 * p + h + b <= 3 * T,
)
mini = [x >= y, 2 * y > Q, 2 * x + y <= 93, z >= 0, z < x + y - P]
M = 93 - 2 * y
S0 = 26 - pos(U - M)
V = 93 - p - U
n = K - p
verify(
    "band",
    mini + [M < U, S0 < p, p <= 26, b >= y, d >= y, b <= M, d <= V],
    V > 0,
    V <= U,
    M + V <= T,
    b + U >= n,
    d + V >= n,
    p + b + d <= 93,
    3 * K + p + b + d - 2 * T <= 3 * T,
)
g = z + f - x
verify(
    "G nonpositive",
    mini
    + [g <= 0, c >= x, c <= 93 - x - y, h >= 0, h < y + c - P, h + a <= K - x, a <= K - x - z],
    If(y + z + h <= T, row2(x, y, z, h, c, a, 0), row3(x, y, z, h, c, a, 0)),
)
rg = mini + [g > 0]
verify("range", rg, x + y < K, 2 * x < 65, y <= 31, y > 28, z < 21)
D = K - x - y
ell = pos(h - D)
verify("F budget", rg + [h >= 0, h < 52 - x], D < x, ell < y - 28, 2 * g + ell < z)
verify(
    "F total",
    rg + [h >= 0, h < 52 - x, p >= x, p <= 93 - x - y + ell, q >= 0, q < x, Or(p <= M, p > U)],
    p + q + y < 95,
)
for l, r0 in ((x, y), (y, x)):
    inner = rg + [
        h >= 0,
        h < 52 - l,
        c >= l,
        c <= 93 - x - y,
        r0 + z + h <= T,
        c + r0 + z - 28 <= Q,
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
        2 * r0 <= 2 * l + 28,
        b + 2 * z + r0 <= 2 * Q,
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
    p <= 93 - x - y,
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
base = base + valid(p, q, r, h, a, b, d) + [h <= h0, a <= T - p, a >= y, C <= 26, C < q + a - P]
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
eps = 106 - p - q - r
qB = K - p - q
qE = K - p - r
qW = K - q - r
rB, rE, rW, A1, A2, A3, H1, H2, H3, cB, cE, cW, J, L, loss = Reals("rB rE rW A1 A2 A3 H1 H2 H3 cB cE cW J L loss")
beta = 27 - eps
gamma = loss + eps - y + f
H0 = A1+A2+A3+H1+H2+H3
trace = rg + [
    eps > 0, p >= y, p <= x,
    q >= 0, r >= 0, qB >= 0, qE>=0, qW>=0,
    gamma <= J, J >= 0, J <= r, J <= loss, h>=0,
    rW>=h,rW>=20,rW<=beta,
    2*rE>=q+eps,rE<=q,rE<=beta,
    rB>=gamma,2*rB>=r+eps,rB<=r,rB<=beta,rB<=U-f,
    rW+rE+rB==T, cW>=h, cW>=0, 2*cW>=p+eps,
    cB>=rB,cE>=rE,cW+cE>=rW+rE,cW+cB>=rW+rB,
    H1>=0,H1<=r-cB,H2>=0,H2<=q-cE,H3>=0,H3<=p-cW,
    A1>=0,A1<=qB,A2>=0,A2<=qE,A3>=0,A3<=qW,
]
verify("trace cuts", trace, 3*eps<=14, 2*rW>=p+eps, rW<=p,
       H2+H3+A1 <= U,loss-m(J,rB)<=y-f-eps,
       2*H1+A2+A3<=Q,2*H2+A1+A3<=Q,2*H3+A1+A2<=Q,
       H0+A1+H2+H3-H1+qB<=2*Q,
       H0+A2+H1+H3-H2+qE<=2*Q,
       H0+A3+H1+H2-H3+qW<=2*Q)
verify("external", trace+[y<=K-H0+loss-m(J,rB)],H0<=T-eps)
print("Verified", count, "local arithmetic implications.")
