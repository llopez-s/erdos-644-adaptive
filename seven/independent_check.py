"""Independent arithmetic and propositional check for the 67/80 bound.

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
from itertools import product
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE
CERTIFICATE = SOURCE / "certificate.txt"
WIDTH = 68  # constant, followed by 67 real coordinates


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


class Vec(tuple):
    """Integer affine vectors. Division is avoided by scaling all intervals by 2."""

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
        require(type(n) is int, "expected an integer multiplier")
        return Vec(a * n for a in self)

    __rmul__ = __mul__


def vector(x):
    if type(x) is int:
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


# Sections 3 and 5. All slacks are derived using K=80, T=67, Q=54, P=41.
x, y, z = map(var, ("x", "y", "z"))
D = 80 - x - y
M = 93 - 2*y
units(atom(x-y), gt(y, 28), atom(93-y-2*x), gt(z, x-13), gt(x+y-41, z))
S0 = 26 - pos("upper_gap", 36-M)


def spectrum(a):
    units(atom(a))
    add(atom(S0-a), atom(a-y))
    add(atom(M-a), gt(a, 36))


def small_trace(p, q, r):
    h0 = maximum("h0", 2*p-54, p+q+r-67)
    j0 = h0 + 80 - p - q
    c0 = 54 - p
    w0 = maximum("w0", y, 41-q+c0)
    a0 = 2*w0 + pos("extra", c0-h0)
    # The j0 < y hypothesis is strict, so its failure is a weak inequality.
    add(-atom(p-y), -atom(q-y), -atom(36-q), atom(j0-y), -atom(41+y-p-q),
        -atom(54+y-2*q-r), -atom(w0-r-13), -atom(a0-q-r-26), -atom(a0-p-39))


def reply(tag, l, r, overflow=0):
    h, c, j, a = [var(tag+key) for key in "hcja"]
    ext = 80 - h - c - a
    units(atom(h), gt(l, h), atom(c-l), gt(r+c-41, h), atom(j),
          atom(z+13-l+overflow-j), atom(80-r-z+j-c), atom(a),
          atom(80-l-z-a), atom(ext))
    spectrum(c)
    if tag == "I":
        small_trace(c, r, h)
    if tag != "F":
        forbid(67-r-z-h, 82-c-r-z)  # (J)
    return h, c, j, a, ext


G = reply("G", x, y)
I = reply("I", y, x)
F = reply("F", x, y, pos("ell", G[0]-D))
i = var("i")
hf, cf, jf, af, ef = F
hg, cg, jg, ag, eg = G
units(atom(i), atom(hf-i), atom(D-hf+i), atom(x-hg-i), atom(x-D-i))
u = 80 - y - z
cost_b = y + minimum("private_intersection", ag, af) + jg
cost_a = x + u + jg + jf
forbid(67-cost_a, 67-cost_b, 134-cost_a-cost_b-hf+i)               # R1
forbid(67-x-u-jf, 67-cost_b-hf)                                    # R2
forbid(67-y-i-jf-af, 67-z-i-D, 67-x-u-jf)                          # R3
forbid(67-y-af-jf, 67-z-hf, 67-x-u-jf, 54-x-hf-jf, 41-i-2*jf-af)  # R4


def fits(tag, p, m, n, v, t):
    """Section 4, with v for the shared trace and t for the outside portion."""
    static = simultaneous(67-m-t-v, 54-n-t-v, 54-2*m-t, p+41-m-n-2*t,
                          2*p+28-2*n-2*t, 108-v-2*m-n-3*t)
    eh = 13 + m + t + pos(tag+"/EH", 44-p-m)
    adaptive = simultaneous(44-m, 23-v-t, 67-n-M, 67-m-eh-t,
                            98-n-m-eh-t, 54-n+p-eh-t)
    return logical_or(static, adaptive)


def interval(h, a, j, b, d, eps, J, L):
    """Section 7.1, in twice the original units. Endpoints are inclusive."""
    beta = 54 - 2*eps
    gamma = 2*(a+j+L+eps-y+13)
    lower = ((2*h, 40), (b+eps,), (gamma, d+eps))
    upper = ((beta,), (2*b, beta), (2*d, beta, 46))
    slacks = [2*J-gamma]
    for lows, highs in zip(lower, upper):
        for left in lows:
            for right in highs:
                slacks.append(right-left)
    slacks.extend(134-sum(q) for q in product(*lower))
    slacks.extend(sum(q)-134 for q in product(*upper))
    forbid(*slacks)


def compare_row(tag, l, r, R, A, s):
    """Sections 6 and 7. The orientation belongs to the current row."""
    h, c, j, a, e = R
    m, n, ja, private, ext = A
    room = r + z - l - 13 - s
    omega = pos(tag+"/omega", -room)
    lam = minimum(tag+"/lambda", pos(tag+"/budget", room), 54-h-l, ext)
    delta = ext - lam
    b, V, Y, Z, J, L = [var(tag+key) for key in "bVYZJL"]
    d = Z + V
    eps = 106 - l - b - d
    units(atom(b-Y), atom(Y+D-b), atom(Y), atom(r-Y), atom(V), atom(80-l-z-V),
          atom(Z), atom(l+13-r+lam-Z), atom(l+13+lam-Y-Z), gt(eps, 0))
    spectrum(b)
    spectrum(d)
    forbid(67-r-a-j, 134-r-a-2*j-h-b-Z)  # C1
    units(atom(J), atom(J-V-a+80-l-z), atom(a-J), atom(V-J),
          atom(L), atom(e-L), atom(80-b-d-L))
    forbid(67-r-j-b+Y-J, 67-Y-h-Z, 134-r-j-b-h-Z-a)  # weakened C2
    v = minimum(tag+"/EAW", V+omega, n)
    units(-fits(tag, l, m, n, v, delta), gt(r+Y, 54))  # includes C3
    spectrum(J+L)

    er = h + j + a
    forbid(67-er, 67-l-J-L, 134-l-d-er-L, 134-2*er-b, 41+b-2*er,
           108+b-3*er, 108-2*er-l-d-L+b)
    interval(h, a, j, b, d, eps, J, L)

    N = 93 - l - r
    q = pos(tag+"/bridge_over", minimum(tag+"/lighter", b, d)-r+13)
    cutoff = gt(N, 36)
    add(cutoff, -fits(tag+"/bridge", l, 52-r, N, q, 80-b-d))


gi = minimum("GI union", jg+I[2], z+13-y)
compare_row("GI", x, y, G, I, gi)
compare_row("IG", y, x, I, G, gi)
gp = z + 13 - y
other = minimum("IF union", I[2]+jf, gp+pos("past cap", jg+jf-gp))
compare_row("IF", y, x, I, F, other)
require((len(columns), len(row_ids), len(base), len(symbols)) == (68, 480, 361, 499),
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
