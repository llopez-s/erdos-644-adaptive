#!/usr/bin/env python3
"""Independent arithmetic audit of the 5/6 manuscript.

Written by OpenAI Codex (GPT-6) for the numerical review of the manuscript.
Python 3.9+ standard library. The default check reads just certificate.txt.
A hand transcription of the mathematical tests follows the certificate's
numbering convention. It does not import the author's formula builder.
Optional --compare runs the author's generator in a child process *after*
the independent proof check, so use that flag only with trusted source files.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from math import gcd, lcm
from pathlib import Path
import re
import subprocess
import sys


class AuditError(ValueError):
    """The input is malformed, the proof fails, or the two systems differ."""


def check(ok, message):
    if not ok:
        raise AuditError(message)


# Column 0 is the constant. All entries of a linear form are exact rationals.
WIDTH = 1 + 13 + 38


class Form(tuple):
    """Dense vectors, in order to make all cancellations explicit."""

    def __add__(self, other):
        return Form(a + b for a, b in zip(self, vector(other)))

    __radd__ = __add__

    def __neg__(self):
        return Form(-a for a in self)

    def __sub__(self, other):
        return self + (-vector(other))

    def __rsub__(self, other):
        return vector(other) + (-self)

    def __mul__(self, other):
        check(isinstance(other, (int, Fraction)), "nonlinear or inexact factor")
        return Form(a * other for a in self)

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * Fraction(1, n)


def vector(x):
    if isinstance(x, Form):
        return x
    check(isinstance(x, (int, Fraction)), "inexact or unknown constant")
    return Form((x,) + (0,) * (WIDTH - 1))


def integer_row(form):
    den = lcm(*(c.denominator for c in form))
    nums = tuple(c.numerator * (den // c.denominator) for c in form)
    scale = gcd(*nums) or 1
    return tuple(a // scale for a in nums)


class Numerics:
    def __init__(self):
        self.columns = []
        self.rows = {}  # all columns, even zeros
        self.clauses = [(1,)]
        self._number = {}
        self._minima = {}

    def fresh(self, name):
        self.columns.append(name)
        k = len(self.columns)
        check(k < WIDTH and self.columns.count(name) == 1, "invalid columns")
        return Form(int(j == k) for j in range(WIDTH))

    def le(self, a, b):
        """Return the literal for a <= b. A minus sign means strict negation."""
        row = integer_row(vector(b) - a)
        if not any(row[1:]):
            return 1 if row[0] >= 0 else -1
        if row not in self._number:
            i = len(self.rows) + 2
            self.rows[i] = row
            self._number[row] = i
        return self._number[row]

    def disjunction(self, *lits):
        check(lits and all(1 <= abs(q) <= len(self.rows) + 1 for q in lits),
              "invalid initial clause")
        self.clauses.append(tuple(dict.fromkeys(lits)))

    def require_all(self, *lits):
        for q in lits:
            self.disjunction(q)

    def lower(self, *args):
        key = tuple(map(vector, args))
        if key not in self._minima:
            m = self.fresh("_" + str(len(self.columns)))
            for arg in key:
                self.disjunction(self.le(m, arg))
            self.disjunction(*(self.le(arg, m) for arg in key))
            self._minima[key] = m
        return self._minima[key]

    def upper(self, *args):
        return -self.lower(*(-x for x in args))


# The values below come from the identities in "Blocks, queries and triples".
K, f, T, Q, P, Lambda, U = 6, 1, 5, 4, 3, 2, Fraction(8, 3)
H, H2, C, halfQ = 7, 8, Fraction(5, 3), 2


def reconstruct():
    check((K-f, K-2*f, K-3*f, K-4*f, 2*Q, K+f, K+2*f, U-f, 2*halfQ) ==
          (T, Q, P, Lambda, 3*U, H, H2, C, Q), "scale identities")
    A = Numerics()
    le, unit, either = A.le, A.require_all, A.disjunction
    lo, hi = A.lower, A.upper

    x, y, z = map(A.fresh, ("x", "y", "z"))
    # Range and the two spectral gaps. A strict a > b is written -le(a,b).
    unit(le(y, x), -le(y, Lambda), le(2*x+y, H), -le(z, x-f), -le(x+y-P, z))
    D = K-x-y
    M = H-2*y
    S0 = 2*f-hi(0, U-M)

    def gaps(s):
        unit(le(0, s))
        either(le(s, S0), le(y, s))
        either(le(s, M), -le(s, U))

    # Reply G. The coordinate named g is the trace g_0, not z+f-x.
    h, c, g0, a = map(A.fresh, ("h", "c", "g", "a"))
    u, v_private = K-y-z, K-x-z
    e = K-(h+c+a)
    unit(le(0, h), le(x, c), -le(y+c-P, h), le(0, g0), le(g0, z+f-x),
         le(c, u+g0), le(0, a), le(a, v_private), le(0, e))
    either(-le(y+z+h, T), -le(c+y+z-Lambda, Q))  # J

    # Reply W. L is the outside overlap, called O in the published numbering.
    b, V, Y, Z, J, L = map(A.fresh, ("b", "V", "Y", "Z", "J", "O"))
    d = V+Z
    eps = H2-(x+b+d)
    unit(le(Y, b), le(b, Y+D), le(0, Y), le(Y, halfQ), le(0, V),
         le(V, v_private), le(0, Z), le(Z, x+f-halfQ), le(Y+Z, x+f),
         -le(eps, 0))
    for size in (b, d, Y+Z):
        gaps(size)
    unit(-le(z+Y+Z, Q))  # C5
    either(-le(x+Y+Z, T), -le(y+d, T), -le(z+b, T), -le(2*(Y+Z), x+P))  # C6
    either(-le(y+a+g0, T), -le(y+a+2*g0+h+b+Z, 2*T))  # C1
    unit(le(0, J), le(V+a-v_private, J), le(J, a), le(J, V),
         le(0, L), le(L, e), le(L, K-b-d))
    either(-le(y+g0+b-Y+J, T), -le(Y+h+Z, T),
           -le(y+g0+b+h+Z+a, 2*T))  # C2 with the extra alternative
    unit(-le(y+Y, Q))  # C3
    either(-le(d+z, Q), -le(z+V+Y, x+P), -le(2*(z+V), 2*x+Lambda+D-b+Y))  # C4

    # Use the product indices of the paper. Define the allowed fits first.
    a1, b1 = c, b-Y
    a2, b2 = h, Z
    a3, b3 = J+L, y-Y
    c8 = (le(Y+b1+a3+b3, T), le(Y+a2+b2, T),
          le(2*Y+2*b1+a3+b3+a1, 2*T), le(3*Y+K+2*b1+b3+b2, 3*T))
    c7 = (le(Y+a1+b1, T), le(Y+a2+b2, T), le(Y+a3+b3, T),
          le(3*Y+K+b1+b2+b3, 3*T))
    either(*(-q for q in c8))
    either(*(-q for q in c7))
    gaps(J+L)

    # C9. Negate the eight simultaneous hypotheses of the extra query.
    left_x = x-y+z-f
    left_y = 2*y-Q
    s_bound = f+x+left_y
    q1, q2, q3 = K-x-b, K-x-d, K-b-d
    c9 = (
        le(left_y, Y),
        le(s_bound+eps, T),
        le(2*(s_bound-Q+y), Q),
        le(2*(left_y+b-Y)+(D-b+Y)+q3, Q),
        le(2*left_x+(D-b+Y)+(v_private-V), Q),
        le(s_bound+(f+z)+q1, 2*Q),
        le(s_bound+(T-y)+q2, 2*Q),
        le(2*s_bound+q3, 2*Q),
    )
    either(*(-q for q in c9))

    # A tuple describes the ordered triple and its earlier edge, as in the
    # table preceding "One query controlling both remaining colours".
    cases = (
        ("R", (d, b, x), (J, 0, h), (0, a+g0-J, L)),
        ("C", (b, d, x), (Y, Z, 0), (z-Z, y-Y, 0)),
    )
    for earlier, (p1, p2, p3), (i1, i2, i3), (j1, j2, j3) in cases:
        gamma = i1+j2+j3+eps-y+f
        eta = hi(0, gamma-i1)
        c1 = j1
        c3 = lo(eta, j3) if earlier == "R" else 0
        c2 = eta-c3
        m = c1+c2+c3
        D1, D2, D3 = m-c1, m-c2, m-c3  # the three Delta_i
        budget = T-m
        t0 = hi(gamma-eta, (p1+eps-D1)/2)
        v0 = hi(i2, (p2+eps-D2)/2)
        w0 = hi(i3, (p3+eps-D3)/2)
        theta = hi(y, P+i2+i3+j1-y)

        def safe_bound(p, delta):
            return hi(halfQ-eps-delta/2, Q-p-delta)

        # First choice. Each way to finish the construction is forbidden.
        # At index 1, cancel the marked double against the earlier trace.
        bound1 = hi(halfQ-eps-D1/2, P+y-p1-eps-j2-j3)
        tmax = lo(p1, C-eta, bound1)
        vmax = safe_bound(p2, D2)
        v = lo(p2, vmax, budget-t0-w0)
        w = hi(w0, budget-tmax-v)
        prefix = (le(c2, j2), le(v0, v), le(t0, tmax), le(w, p3))
        err3 = w+D3+p3-Q
        for finish in ((le(2*w+D3, Q-2*eps),), (le(err3, 0),),
                       (le(err3, U-y), le(err3+K-p3-v-c1, theta))):
            either(*(-q for q in prefix+finish))

        # Second choice. The three upper bounds on each interval come
        # respectively from size, excess, and the difference of the cuts.
        def interval_high(p, delta, difference, amount, gain):
            return lo(p, Q-p-delta+U-y+gain, (amount+difference+gain)/2)

        rho = y-f-eps-j2-j3+eta
        d2, d3 = theta-2*f-c3, theta-2*f-c2
        t_hat = lo(p1, C-eta, budget-v0-w0,
                   budget+d2+rho-2*v0, budget+d3+rho-2*w0)
        t = lo(t_hat, bound1)
        gain = lo(rho, t-gamma+eta)
        amount = budget-t
        v_max = interval_high(p2, D2, d2, amount, gain)
        w_max = interval_high(p3, D3, d3, amount, gain)
        # v0+w0 <= amount follows from t <= t_hat <= budget-v0-w0.
        fit = (le(c2, j2), le(t0, t), le(0, gain),
               le(v0, v_max), le(w0, w_max), le(amount, v_max+w_max))
        either(*(-q for q in fit))

        if earlier == "C":
            # Third choice. Here c3=j3=0. Recompute the dependent endpoints.
            c2 = lo(j2, 2*C-p1-eps)
            amount = K-U-c1
            gain = y-f-eps-j2+lo(c2, C-i1)
            D2, D3 = c1, c1+c2
            v_max = interval_high(p2, D2, theta-2*f, amount, gain)
            w_max = interval_high(p3, D3, theta-2*f-c2, amount, gain)
            v0 = hi(i2, (p2+eps-D2)/2)
            w0 = hi(i3, (p3+eps-D3)/2)
            fit = (le(0, c2), le(c2, j2), le(c2, C), le(C, p1+c2),
                   le(0, gain), le(lo(M, U), Q+y-p1-eps-j2+c2), le(c2+p1+eps, 2*C),
                   le(v0, v_max), le(w0, w_max), le(v0+w0, amount),
                   le(amount, v_max+w_max))
            either(*(-q for q in fit))
    check((len(A.columns), len(A.rows), len(A.clauses)) == (51, 299, 193),
          "unexpected dimensions after reconstruction")
    return A


@dataclass
class ProofStats:
    combinations: int = 0
    strict_zero: int = 0
    propagations: int = 0
    hints: int = 0


def refute(rows, pairs):
    """Check all variable columns independently and then the constant."""
    check(pairs and len(pairs) % 2 == 0, "expected literal/weight pairs")
    literals = pairs[::2]
    selected = []
    for q, weight in zip(literals, pairs[1::2]):
        check(weight > 0, "nonpositive weight")
        check(abs(q) in rows, "unknown arithmetic literal")
        selected.append((rows[abs(q)], weight if q > 0 else -weight))
    totals = [sum(row[j]*w for row, w in selected) for j in range(WIDTH)]
    check(not any(totals[1:]), "nonconstant combination")
    if totals[0] == 0:
        check(any(q < 0 for q in literals), "zero without a strict summand")
    else:
        check(totals[0] < 0, "positive constant")
    return tuple(-q for q in literals), totals[0]


def derive(book, highest, tokens):
    """Falsify the target clause and propagate through prior clauses only."""
    check(tokens.count(0) == 1, "expected one separator")
    sep = tokens.index(0)
    target = tuple(tokens[:sep])
    hints = tokens[sep+1:]
    check(hints, "missing contradiction")
    check(all(1 <= abs(q) <= highest for q in target), "unknown literal")
    # Keep a partial truth assignment. A hint can force an already true unit.
    values = {}
    for q in target:
        check(abs(q) not in values or values[abs(q)] == (q < 0),
              "tautological target")
        values[abs(q)] = q < 0
    for step, index in enumerate(hints, 1):
        check(1 <= index <= len(book), "invalid reference")
        live = [q for q in book[index-1] if values.get(abs(q)) != (q < 0)]
        if step == len(hints):
            check(len(live) == 0, "last hint is not a conflict")
        else:
            check(len(live) == 1, "expected a unit")
            q, = live
            values[abs(q)] = q > 0
    return target, len(hints)


def replay(system, lines):
    book = list(system.clauses)
    stats = ProofStats()
    for number, line in enumerate(lines, 1):
        try:
            check(book[-1], "trailing data after empty clause")
            fields = line.split()
            check(fields and fields[0] in ("F", "R"), "invalid step")
            check(all(re.fullmatch(r"-?[0-9]+", w) for w in fields[1:]),
                  "expected decimal integers")
            data = [int(w) for w in fields[1:]]
            if fields[0] == "F":
                clause, constant = refute(system.rows, data)
                stats.combinations += 1
                stats.strict_zero += int(constant == 0)
            else:
                clause, nhints = derive(book, max(system.rows), data)
                stats.propagations += 1
                stats.hints += nhints
            book.append(clause)
        except ValueError as exc:
            raise AuditError(f"line {number}: {exc}") from exc
    check(book[-1] == (), "no empty clause")
    return stats


def compare(system, folder):
    """Optional exact cross-check of every coordinate, row and ordered clause."""
    other = """
import json, sys
sys.path.insert(0, ".")
from conditions import conditions
s = conditions()
print(json.dumps([s.variables, s.rows, s.clauses]))
"""
    child = subprocess.run([sys.executable, "-I", "-B", "-S", "-c", other], cwd=folder,
                           check=True, stdout=subprocess.PIPE, text=True)
    names, sparse_rows, clauses = json.loads(child.stdout)
    check(system.columns == names, "different column names or numbering")
    check({str(k) for k in system.rows} == set(sparse_rows), "different atom IDs")
    for number, row in system.rows.items():
        sparse = [[j, c] for j, c in enumerate(row) if c]
        check(sparse == sparse_rows[str(number)], f"different row {number}")
    check(len(clauses) == len(system.clauses), "different clause counts")
    for number, clause in enumerate(system.clauses, 1):
        check(list(clause) == clauses[number-1], f"different clause {number}")


def default_certificate():
    here = Path(__file__).resolve().parent
    local = here / "certificate.txt"
    return local


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=default_certificate())
    parser.add_argument("--compare", action="store_true",
                        help="also run the trusted generator next to the certificate")
    args = parser.parse_args()
    try:
        system = reconstruct()
        with args.certificate.open(encoding="ascii") as lines:
            stats = replay(system, lines)
        print(f"PASS. {len(system.columns)} columns, {len(system.rows)} rows, "
              f"{len(system.clauses)} initial clauses.")
        print(f"{stats.combinations} combinations ({stats.strict_zero} strict zeros), "
              f"{stats.propagations} propagations, {stats.hints} hints. Empty clause.")
        if args.compare:
            compare(system, args.certificate.resolve().parent)
            print("MATCH. All column names, numbered rows and ordered clauses agree.")
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"FAIL. {exc}\n")


if __name__ == "__main__":
    main()
