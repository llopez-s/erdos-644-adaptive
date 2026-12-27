"""Cross-check the paper directly using z3-solver and the geometric coordinates.

Place this file next to endpoints.json and run python direct_model.py.
Optionally pass the directory containing endpoints.json as the first argument.
The solver never reads the certificate nor the affine row implementation.
"""

from pathlib import Path
import sys, json, time
import z3 as Z
from z3 import Or, And, Not, Implies, If
from functools import reduce
from types import SimpleNamespace

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run without -O so that all checks are active")
data = json.loads((root / "endpoints.json").read_text())
coords = {n: Z.Real(n) for n in data if not n.startswith("_")}
names = {"K", "x", "y", "z", "i"}
names.update(t + c for t in ("G", "I", "F") for c in "hcja")
names.update(t + c for t in ("GI", "IG", "IF") for c in "bVYZJO")
assert set(coords) == names
assert data["K"] == ["4129999/10000", "413"]
K = coords["K"]
f = 67
T = K - f
Q = T - f
P = Q - f
U = 2 * Q / 3
H = K + f
L = K - 4 * f
x, y, z = (coords[n] for n in "xyz")
M = H - 2 * y
D = K - x - y


def mx(a, b):
    return If(a >= b, a, b)


def mn(*a):
    return reduce(lambda x, y: If(x <= y, x, y), a)


def pos(a):
    return mx(a, 0)


def get(tag, keys):
    return SimpleNamespace(**{k: coords[tag + k] for k in keys})


S0 = 2 * f - pos(U - M)


def spectrum(a):
    return And(0 <= a, Or(a >= y, a <= S0), Or(a <= M, a > U))


tests = {}


def add(tag, *cs):
    for i, c in enumerate(cs):
        key = tag + str(i)
        assert key not in tests
        tests[key] = c


# Initial range, the replies G, I, F, and the two uses of (J).
add("range", x >= y, y > L, 2 * x + y <= H, x - f < z, z < x + y - P)
G, I, F = (get(n, "hcja") for n in "GIF")
ell = pos(G.h - D)
for name, A, l, r, shift in [("G", G, x, y, 0), ("F", F, x, y, ell), ("I", I, y, x, 0)]:
    A.e = K - A.h - A.c - A.a
    add(
        name,
        A.h >= 0,
        A.h < l,
        A.c >= l,
        A.h < r + A.c - P,
        A.j >= 0,
        A.j <= z + f - l + shift,
        A.c <= K - r - z + A.j,
        A.a >= 0,
        A.a <= K - l - z,
        A.e >= 0,
        spectrum(A.c),
    )
    if A is not F:
        add(name + "joint", Or(r + z + A.h > T, A.c + r + z - L > Q))
# Small trace test for I.
p, q, r = I.c, x, I.h
h0 = mx(2 * p - Q, p + q + r - T)
j0 = h0 + K - p - q
c0 = Q - p
w0 = mx(y, P - q + c0)
a0 = 2 * w0 + pos(c0 - h0)
add(
    "small",
    Not(
        And(
            p >= y,
            q >= y,
            q <= U,
            j0 < y,
            p + q <= P + y,
            2 * q + r <= Q + y,
            r + f <= w0,
            q + r + 2 * f <= a0,
            p + 3 * f <= a0,
        )
    ),
)
# The disjoint traces and the four forbidden assignments (R1)-(R4).
i = coords["i"]
add("i", 0 <= i, i <= F.h, F.h - i <= D, i <= x - mx(G.h, D))
u = K - y - z
A = x + u + G.j + F.j
B = y + mn(G.a, F.a) + G.j
add(
    "R",
    Not(And(A <= T, B <= T, A + B + F.h - i <= 2 * T)),
    Not(And(x + u + F.j <= T, B + F.h <= T)),
    Not(And(y + i + F.j + F.a <= T, z + i + D <= T, x + u + F.j <= T)),
    Not(
        And(
            y + F.a + F.j <= T,
            z + F.h <= T,
            x + u + F.j <= T,
            K + x + F.h + F.j <= 2 * T,
            2 * K + i + 2 * F.j + F.a <= 3 * T,
        )
    ),
)


# The two alternative fits for a shared pair of edges.
def Fit(p, m, n, nu, t):
    stat = And(
        m + t + nu <= T,
        n + t + nu <= Q,
        2 * m + t <= Q,
        m + n + 2 * t <= p + P,
        2 * (n + t) <= 2 * p + L,
        nu + 2 * m + n + 3 * t <= 2 * Q,
    )
    Dstar = U - f
    estar = mx(K - p - Dstar, f + m) + t
    ad = And(
        m <= K - U,
        nu + t <= Dstar,
        n + M <= T,
        m + estar + t <= T,
        n + U + m + estar + t <= 2 * T,
        n + K - p + estar + t <= 2 * T,
    )
    return Or(stat, ad)


# Colour test using the lower gap.
def Low(p, b, d, eps):
    q_B = d - 2 * f + eps
    q_E = b - 2 * f + eps
    h = p + f - y
    ub = (y + q_B - q_E) / 2
    ue = (y + q_E - q_B) / 2
    return And(
        2 * f + 2 * eps <= y,
        p + 2 * f + eps <= 2 * y,
        K + 2 * eps <= 2 * Q,
        h > 0,
        0 < ub,
        ub <= d,
        0 < ue,
        ue <= b,
        2 * mn(ub, S0) + q_E <= Q,
        2 * mn(ue, S0) + q_B <= Q,
    )


# Fresh variables for each comparison. O in the data denotes L in the paper.
s1 = mn(G.j + I.j, z + f - y)
s2 = mn(I.j + F.j, mx(z + f - y, G.j + F.j))
for tag, l, r, R, A, s in [("GI", x, y, G, I, s1), ("IG", y, x, I, G, s1), ("IF", y, x, I, F, s2)]:
    u = K - r - z
    v = K - l - z
    h, c, g, a, e = R.h, R.c, R.j, R.a, R.e
    rho = T - l - u - s
    omega = pos(-rho)
    lam = mn(pos(rho), Q - h - l, A.e)
    delta = A.e - lam
    b, V, Y, Z0, J, L0 = (coords[tag + w] for w in "bVYZJO")
    d = V + Z0
    q = J + L0
    eps = K + 2 * f - l - b - d
    add(
        tag,
        0 <= Y,
        Y <= r,
        Y <= b,
        b <= Y + D,
        0 <= V,
        V <= v,
        0 <= Z0,
        Z0 <= l + f - r + lam,
        Y + Z0 <= l + f + lam,
        mx(0, V + a - v) <= J,
        J <= mn(a, V),
        0 <= L0,
        L0 <= mn(e, K - b - d),
        spectrum(b),
        spectrum(d),
        spectrum(Y + Z0),
        spectrum(q),
        Or(r + a + g > T, r + a + 2 * g + h + b + Z0 > 2 * T),
        Or(r + g + b - Y + J > T, r + g + b + h + Z0 + a > 2 * T),
        Not(Fit(l, A.h, A.c, mn(A.c, V + omega), delta)),
        r + Y > Q,
        Or(q > S0, b > T - S0, h - q > y - 2 * f, q - h > y - 2 * f, h + q < b + 5 * f - 2 * y),
    )
    N = H - l - r
    add(
        tag + "end",
        eps > 0,
        Implies(
            mx(mx(l, b), d) <= Q, l + b + d - T < pos(2 * l - Q) + pos(2 * b - Q) + pos(2 * d - Q)
        ),
        Implies(mx(b, d) <= U, mx(b, d) >= y),
        Not(Low(l, b, d, eps)),
        Not(Low(b, l, d, eps)),
        Not(Low(d, l, b, eps)),
        Implies(N <= U, Not(Fit(l, l + N - P, N, pos(mn(b, d) - r + f), K - b - d))),
        Or(4 * eps > 3 * (U - M), mx(l, mx(b, d)) + eps > 2 * (U - f)),
    )


# Interpolate only the 34 geometric coordinates and K. The minima and maxima
# above are evaluated literally, with no auxiliary endpoint data.
def witness():
    t = Z.Real("scale")
    sub = {}
    for n, v in coords.items():
        a, b = map(Z.RealVal, data[n])
        sub[v] = (1 - t) * a + t * b
    segment = {k: Z.simplify(Z.substitute(v, *sub.items())) for k, v in tests.items()}
    at_right = lambda c: Z.simplify(Z.substitute(c, (t, Z.RealVal(1))))
    print(
        "independent right endpoint violations",
        [k for k, v in segment.items() if not Z.is_true(at_right(v))],
        flush=True,
    )
    s = Z.SolverFor("QF_LRA")
    s.add(0 <= t, t < 1, Not(And(*segment.values())))
    result = s.check()
    print("independent check segment violation", result, flush=True)
    if result == Z.sat:
        print("at", s.model())
    assert result == Z.unsat


if __name__ == "__main__":
    assert len(tests) == 139
    print(
        "Z3",
        Z.get_version_string(),
        len(coords) - 1,
        "geometric coordinates plus K,",
        len(tests),
        "predicates",
    )
    witness()
    s = Z.SolverFor("QF_LRA")
    start = time.monotonic()
    s.add(*[Z.simplify(Z.substitute(c, (K, Z.RealVal(413)))) for c in tests.values()])
    print("Testing system with 413", flush=True)
    res = s.check()
    print("independent model K=413", res, "time", time.monotonic() - start, flush=True)
    if res == Z.sat:
        print(s.model())
    assert res == Z.unsat
