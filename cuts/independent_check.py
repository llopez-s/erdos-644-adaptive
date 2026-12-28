"""Independent arithmetic and propositional check for the 61/73 bound.

Usage (Python 3.9+, standard library only):
    python independent_check.py
    python independent_check.py --compare
    python independent_check.py --certificate path/to/certificate.txt

Place this file beside certificate.txt.
The default check reconstructs the inequalities directly in dense integer
coordinates and reads the certificate. It never imports the main compiler or
verifier. The optional --compare step additionally imports conditions.py from
the source directory to compare every primitive row and every initial clause,
in order. This is a second implementation of the arithmetic reduction. It
does not by itself establish the set-theoretic lemmas of the paper.
"""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE
CERTIFICATE = SOURCE / "certificate.txt"
WIDTH = 155  # constant, followed by 154 real coordinates


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


class Vec(tuple):
    """Rational affine vectors, converted to primitive integers by atom()."""

    def __add__(self, other):
        return Vec(a + b for a, b in zip(self, vector(other)))

    __radd__ = __add__

    def __neg__(self):
        return Vec(-a for a in self)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, n):
        require(type(n) in (int, Fraction), "expected a rational multiplier")
        return Vec(a * n for a in self)

    __rmul__ = __mul__


def vector(x):
    if type(x) in (int, Fraction):
        return Vec((x,) + (0,) * (WIDTH - 1))
    require(type(x) is Vec and len(x) == WIDTH, "invalid affine vector")
    return x


columns = ["constant"]
symbols = {1: True}  # True, a dense row, or None for a Boolean abbreviation
row_ids = {}
base = [None, (1,)]  # clause numbers start at 1


def var(name):
    k = len(columns)
    require(k < WIDTH and name not in columns, "invalid coordinate")
    columns.append(name)
    return Vec(int(i == k) for i in range(WIDTH))


def atom(slack):
    """The positive sign denotes slack >= 0. Its negation denotes slack < 0."""
    v = vector(slack)
    if not any(v[1:]):
        return 1 if v[0] >= 0 else -1
    scale = lcm(*(c.denominator for c in v))
    v = tuple(int(c*scale) for c in v)
    divisor = gcd(*v)
    key = tuple(a // divisor for a in v)
    if key not in row_ids:
        number = len(symbols) + 1
        symbols[number] = key
        row_ids[key] = number
    return row_ids[key]


def gt(a, b):
    return -atom(b - a)


def add(*literals):
    require(all(abs(q) in symbols for q in literals), "invalid initial clause")
    base.append(tuple(dict.fromkeys(literals)))


def units(*literals):
    for q in literals:
        add(q)


def forbid(*slacks):
    """Rule out the simultaneous nonnegativity of the given slacks."""
    add(*(-atom(s) for s in slacks))


def minimum(name, *values):
    t = var(name)
    units(*(atom(a - t) for a in values))
    add(*(atom(t - a) for a in values))
    return t


def maximum(name, *values):
    return -minimum(name, *(-a for a in values))


def pos(name, value):
    return maximum(name, 0, value)


def logical_or(*values):
    k = len(symbols) + 1
    symbols[k] = None
    add(-k, *values)
    for a in values:
        add(k, -a)
    return k


def simultaneous(*slacks):
    return -logical_or(*(-atom(s) for s in slacks))


# K = 73, T = 61, Q = 49, P = 37, L = 25.
x, y, z = map(var, ("x", "y", "z"))
D = 73 - x - y
M = 85 - 2*y
U = Fraction(98, 3)
half = Fraction(1, 2)
units(atom(x-y), gt(y, 25), atom(85-y-2*x), gt(z, x-12), gt(x+y-37, z))
S0 = 24 - pos("upper_gap", U-M)


def spectrum(a):
    units(atom(a))
    add(atom(S0-a), atom(a-y))
    add(atom(M-a), gt(a, U))


def small_trace(p, q, r):
    h0 = maximum("h0", 2*p-49, p+q+r-61)
    j0 = h0 + 73 - p - q
    c0 = 49 - p
    w0 = maximum("w0", y, 37-q+c0)
    a0 = 2*w0 + pos("extra", c0-h0)
    add(-atom(p-y), -atom(q-y), -atom(U-q), atom(j0-y), -atom(37+y-p-q),
        -atom(49+y-2*q-r), -atom(w0-r-12), -atom(a0-q-r-24), -atom(a0-p-36))


def reply(tag, l, r, overflow=0):
    h, c, j, a = [var(tag+key) for key in "hcja"]
    ext = 73 - h - c - a
    units(atom(h), gt(l, h), atom(c-l), gt(r+c-37, h), atom(j),
          atom(z+12-l+overflow-j), atom(73-r-z+j-c), atom(a),
          atom(73-l-z-a), atom(ext))
    spectrum(c)
    units(atom(S0-h))
    if tag == "I":
        small_trace(c, r, h)
    if tag != "F":
        forbid(61-r-z-h, 74-c-r-z)  # J
    return h, c, j, a, ext


G = reply("G", x, y)
I = reply("I", y, x)
F = reply("F", x, y, pos("ell", G[0]-D))
i = var("i")
hf, cf, jf, af, ef = F
hg, cg, jg, ag, eg = G
units(atom(i), atom(hf-i), atom(D-hf+i), atom(x-hg-i), atom(x-D-i))
u = 73 - y - z
cost_b = y + minimum("private_intersection", ag, af) + jg
cost_a = x + u + jg + jf
forbid(61-cost_a, 61-cost_b, 122-cost_a-cost_b-hf+i)
forbid(61-x-u-jf, 61-cost_b-hf)
forbid(61-y-i-jf-af, 61-z-i-D, 61-x-u-jf)
forbid(61-y-af-jf, 61-z-hf, 61-x-u-jf, 49-x-hf-jf, 37-i-2*jf-af)


def fits(tag, p, m, n, v, t):
    static = simultaneous(61-m-t-v, 49-n-t-v, 49-2*m-t, p+37-m-n-2*t,
                          2*p+25-2*n-2*t, 98-v-2*m-n-3*t)
    eh = 12 + m + t + pos(tag+"/EH", Fraction(121, 3)-p-m)
    adaptive = simultaneous(Fraction(121, 3)-m, Fraction(62, 3)-v-t,
                            61-n-M, 61-m-eh-t, Fraction(268, 3)-n-m-eh-t,
                            49-n+p-eh-t)
    return logical_or(static, adaptive)


def interval(tag, dims, dbl, priv, eps):
    p, q, r = dims
    i, j, k = dbl
    a, b, c = priv
    contact = a+j+k
    required = i+b+c+eps-y+12
    paid = pos(tag+"/extra", required-i)
    last = 0 if tag.endswith("C") else minimum(tag+"/third", paid, c)
    mid = paid - last
    delta = (mid+last, a+last, a+mid)
    budget = 61 - a - paid
    t0 = maximum(tag+"/t0", required-paid, half*(p+eps-delta[0]))
    v0 = maximum(tag+"/v0", j, half*(q+eps-delta[1]))
    w0 = maximum(tag+"/w0", k, half*(r+eps-delta[2]))
    bound = maximum(tag+"/theta", y, 37+contact-y)
    for u in (0, 1):
        name = f"{tag}/{u}"
        limit = Fraction(62, 3)
        tmax = minimum(name+"t", p, limit-paid)
        fail = [atom(contact-y), gt(mid, b)]
        if u == 0:
            dt = maximum(name+"D1", half*(49-2*eps-delta[0]), 49-p-delta[0])
            tmax = minimum(name+"t2", tmax, dt)
            vmax = maximum(name+"D2", half*(49-2*eps-delta[1]), 49-q-delta[1])
        else:
            fail.extend(gt(2*M+2*eps, 73+z) for z in delta[:2])
            vmax = limit-delta[1]
        v = minimum(name+"v", q, vmax, budget-t0-w0)
        w = maximum(name+"w", w0, budget-tmax-v)
        fail.extend((gt(v0, v), gt(t0, tmax), gt(w, r)))
        add(*fail, gt(2*w+delta[2]+2*eps, 49))
        add(*fail, gt(w+delta[2]+r, 49))
        add(*fail, gt(w+delta[2]+r+y, 49+U), gt(w+mid-v+24, bound))



def compare_row(tag, l, r, R, A, s):
    h, c, j, a, e = R
    m, n, ja, private, ext = A
    room = z - l + Fraction(25, 2) - s
    lam = minimum(tag+"/lambda", pos(tag+"/budget", room), 49-h-l, ext)
    omega = pos(tag+"/omega", -room)
    delta = ext - lam
    b, V, Y, Z, J, O = [var(tag+key) for key in "bVYZJO"]
    d = Z + V
    eps = 97 - l - b - d
    units(atom(b-Y), atom(Y+D-b), atom(Y), atom(49-2*Y), atom(V), atom(73-l-z-V),
          atom(Z), atom(2*(l+lam-Z)-25), atom(l+12+lam-Y-Z), gt(eps, 0))
    spectrum(b)
    spectrum(d)
    spectrum(Y+Z)
    forbid(61-r-a-j, 122-r-a-2*j-h-b-Z)
    units(atom(J), atom(J-V-a+73-l-z), atom(a-J), atom(V-J),
          atom(O), atom(e-O), atom(73-b-d-O))
    forbid(61-r-j-b+Y-J, 61-Y-h-Z, 122-r-j-b-h-Z-a)
    v = minimum(tag+"/EAW", V+omega, n)
    units(-fits(tag, l, m, n, v, delta), gt(r+Y, 49))
    forbid(49-d-z, 2*l+25-2*z-2*V)
    spectrum(J+O)
    N = 85 - l - r
    q = pos(tag+"/bridge_over", minimum(tag+"/lighter", b, d)-r+12)
    cutoff = gt(N, U)
    add(cutoff, -fits(tag+"/bridge", l, 48-r, N, q, 73-b-d))
    er = h + j + a
    forbid(61-er, 61-l-J-O, 122-l-d-er-O, 122-2*er-b, 37+b-2*er,
           98+b-3*er, 98-2*er-l-d-O+b)
    interval(tag+"/R", (d,b,l), (J,0,h), (0,a+j-J,O), eps)
    interval(tag+"/C", (b,d,l), (Y,Z,0), (z-Z,r-Y,0), eps)


gi = minimum("GI union", jg+I[2], z+12-y)
compare_row("GI", x, y, G, I, gi)
compare_row("IG", y, x, I, G, gi)
gp = z + 12 - y
other = minimum("IF union", I[2]+jf, gp+pos("past cap", jg+jf-gp))
compare_row("IF", y, x, I, F, other)
require((len(columns), len(row_ids), len(base), len(symbols)) == (155, 917, 682, 936),
        "unexpected system dimensions")


def arithmetic(data, counts):
    require(len(data) >= 2 and len(data) % 2 == 0, "missing literal or weight")
    pairs = list(zip(data[0::2], data[1::2]))
    for lit, weight in pairs:
        require(weight > 0, "invalid weight")
        require(type(symbols.get(abs(lit))) is tuple, "invalid arithmetic literal")
    coeffs = [sum((w if q > 0 else -w)*symbols[abs(q)][j] for q, w in pairs)
              for j in range(WIDTH)]
    require(not any(coeffs[1:]), "uncancelled variable")
    require(coeffs[0] < 0 or (coeffs[0] == 0 and any(q < 0 for q, w in pairs)),
            "no signed contradiction")
    counts["negative" if coeffs[0] else "strict_zero"] += 1
    return frozenset(-q for q, w in pairs)


def propagation(data, clauses, counts):
    require(0 in data, "missing delimiter")
    k = data.index(0)
    clause = frozenset(data[:k])
    require(all(abs(q) in symbols for q in clause), "invalid proposed literal")
    hints = data[k+1:]
    require(hints and all(0 < j < len(clauses) for j in hints), "bad clause reference")
    # Negating a proposed clause makes all its literals false.
    false = set(clause)
    for j in hints[:-1]:
        only = clauses[j] - false
        require(len(only) == 1, "expected a unit")
        false.add(-next(iter(only)))
        counts["units"] += 1
    require(clauses[hints[-1]] <= false, "expected a conflict")
    counts["rup"] += 1
    return clause


def replay(lines):
    clauses = [None] + [frozenset(c) for c in base[1:]]
    counts = Counter()
    for no, line in enumerate(lines, 1):
        try:
            require(clauses[-1], "step after empty clause")
            command, *args = line.split()
            data = list(map(int, args))
            if command == "F":
                clause = arithmetic(data, counts)
            elif command == "R":
                clause = propagation(data, clauses, counts)
            else:
                raise ValueError("invalid command")
            clauses.append(clause)
        except ValueError as exc:
            raise ValueError(f"line {no}: {exc}") from exc
    require(clauses[-1] == frozenset(), "missing final empty clause")
    return counts, len(clauses)-1


def compare_implementation():
    """Only invoked after standalone replay and only on explicit request."""
    sys.path.insert(0, str(SOURCE))
    try:
        from conditions import conditions
        model = conditions()
    finally:
        sys.path.pop(0)
    expected = {k: tuple((j, c) for j, c in enumerate(row) if c)
                for row, k in row_ids.items()}
    require(len(model.variables) == WIDTH-1, "variable count differs")
    require(model.rows == expected, "arithmetic rows differ")
    require(model.clauses == base[1:], "initial clauses differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=CERTIFICATE)
    parser.add_argument("--compare", action="store_true")
    args = parser.parse_args()
    with args.certificate.open(encoding="ascii") as proof:
        counts, last = replay(proof)
    print(f"PASS. {len(columns)-1} variables, {len(row_ids)} arithmetic rows, "
          f"{len(base)-1} initial clauses.")
    print(f"F: {counts['negative']} negative constants, {counts['strict_zero']} strict zeros.")
    print(f"R: {counts['units']} unit steps, {counts['rup']} conflicts. Empty clause {last}.")
    if args.compare:
        compare_implementation()
        print("PASS. All primitive rows and initial clauses match in order.")


if __name__ == "__main__":
    main()
