"""Independent symbolic comparison of the 61/73 paper and Statement.lean.

Run with Python 3.10+ and no dependencies. By default read Statement.lean
beside this script. An explicit file or export directory is also accepted.
The optional --export checks the formulas in Atoms.lean and Clauses.lean.
The optional --certificate replays an integer proof against an export.
No Lean or Python generator, solver or external package is loaded.
This is a checker for the restricted syntax of this particular statement,
not a Lean elaborator or a proof of the hypergraph reduction.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import argparse
import re


def check(ok, why):
    if not ok:
        raise ValueError(why)


# Affine combinations over rational constants, distinct real variables, and
# recursively interned absolute values. All rewriting rules are identities.
# In particular, abs(t) = abs(c) * abs(t/c) when c is nonzero.
ABS = {}


class E:
    def __init__(self, value=0):
        if isinstance(value, E):
            self.terms = value.terms
        elif isinstance(value, dict):
            self.terms = {k: v for k, v in value.items() if v}
        elif isinstance(value, str):
            self.terms = {value: F(1)}
        else:
            check(isinstance(value, (int, F)), "expected an exact scalar")
            self.terms = {"": F(value)} if value else {}

    def __add__(self, other):
        d = self.terms.copy()
        for k, v in E(other).terms.items():
            d[k] = d.get(k, 0) + v
        return E(d)

    __radd__ = __add__

    def __neg__(self):
        return E({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def scalar(self):
        check(self.terms.keys() <= {""}, "expected a constant")
        return self.terms.get("", F(0))

    def __mul__(self, other):
        if self.terms.keys() <= {""} and E(other).terms.keys() - {""}:
            return E(other) * self.scalar()
        factor = E(other).scalar()
        return E({k: factor * v for k, v in self.terms.items()})

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * (1 / E(other).scalar())

    def key(self):
        return tuple(sorted(self.terms.items()))

    def magnitude(self):
        if not self.terms.keys() - {""}:
            return E(abs(self.scalar()))
        factor = self.key()[0][1]
        argument = (self / factor).key()
        symbol = ABS.setdefault(argument, f"@{len(ABS)}")
        return E(symbol) * abs(factor)

    def compare(self, strict):
        # The ordered pair stands for expr >= 0 or expr > 0.
        factor = abs(self.key()[0][1]) if self.terms else 1
        return (strict, (self / factor).key())

    def __le__(self, other):
        return (other - self).compare(False)

    def __lt__(self, other):
        return (other - self).compare(True)

    def __ge__(self, other):
        return (self - other).compare(False)

    def __gt__(self, other):
        return (self - other).compare(True)


def lo(a, b):
    return (E(a) + b - (E(a) - b).magnitude()) / 2


def hi(a, b):
    return (E(a) + b + (E(a) - b).magnitude()) / 2


def pos(a):
    return hi(a, 0)


def opposite(lit):
    strict, form = lit
    return (not strict, tuple((name, -value) for name, value in form))


def paper():
    """Transcription of section 8 using sections 3-7 in manuscript notation."""
    coords = ["x", "y", "z"]
    coords += [name + sub for name in ("G", "I", "F") for sub in "hcja"]
    coords += ["i"]
    coords += [name + sub for name in ("GI", "IG", "IF") for sub in "bVYZJO"]
    expected = []

    def any_of(label, *lits):
        expected.append((label, frozenset(lits)))

    def all_of(label, *lits):
        for lit in lits:
            any_of(label, lit)

    def forbidden(label, *lits):
        any_of(label, *map(opposite, lits))

    K, f, T, Q, P, U = 73, 12, 61, 49, 37, F(98, 3)
    x, y, z, i = map(E, ("x", "y", "z", "i"))
    D = K - x - y
    M = 85 - 2*y
    S0 = 24 - pos(U - M)
    all_of("(1)", x >= y, y > 25, 2*x + y <= 85, x - f < z, z < x + y - P)

    def band(tag, s):
        all_of(tag, s >= 0)
        any_of(tag, s <= S0, s >= y)
        any_of(tag, s <= M, s > U)

    replies = {}
    for name, l, r in (("G", x, y), ("F", x, y), ("I", y, x)):
        h, c, j, a = (E(name+t) for t in "hcja")
        e = K - h - c - a
        replies[name] = (h, c, j, a, e)
        shift = pos(E("Gh") - D) if name == "F" else 0
        all_of(name, 0 <= h, h < l, c >= l, h < r + c - P,
               0 <= j, j <= z + f - l + shift, c <= K - r - z + j,
               0 <= a, a <= K - l - z, e >= 0, h <= S0)
        band(name + " c", c)
        if name != "F":
            any_of(name + " (J)", r + z + h > T, c + r + z - 25 > Q)

    # Lemma 10. The condition j0 < y, unlike the other upper bounds, is strict.
    p, q, r = E("Ic"), x, E("Ih")
    h0 = hi(2*p - Q, p + q + r - T)
    j0, c0 = h0 + K - p - q, Q - p
    w0 = hi(y, P - q + c0)
    a0 = 2*w0 + pos(c0 - h0)
    forbidden("Lemma 10", p >= y, q >= y, q <= U, j0 < y,
              p + q <= P + y, 2*q + r <= Q + y, r + f <= w0,
              q + r + 2*f <= a0, p + 3*f <= a0)

    hg, _, jg, ag, _ = replies["G"]
    hf, _, jf, af, _ = replies["F"]
    ji = E("Ij")
    all_of("i", 0 <= i, i <= hf, hf - i <= D, i + hg <= x, i + D <= x)
    u = K - y - z
    A, B = x + u + jg + jf, y + lo(ag, af) + jg
    forbidden("R1", A <= T, B <= T, A + B + hf - i <= 2*T)
    forbidden("R2", x + u + jf <= T, B + hf <= T)
    forbidden("R3", y + i + jf + af <= T, z + i + D <= T, x + u + jf <= T)
    forbidden("R4", y + af + jf <= T, z + hf <= T, x + u + jf <= T,
              K + x + hf + jf <= 2*T, 2*K + i + 2*jf + af <= 3*T)

    def exclude_fit(label, p, m, n, nu, delta, *guard):
        # Propositions 7 and 8 must each fail whenever the guard holds.
        forbidden(label + " static", *guard, m + delta + nu <= T,
                  n + delta + nu <= Q, 2*m + delta <= Q,
                  m + n + 2*delta <= p + P, 2*(n + delta) <= 2*p + 25,
                  nu + 2*m + n + 3*delta <= 2*Q)
        Dstar = U - f
        estar = hi(K - p - Dstar, f + m) + delta
        forbidden(label + " adaptive", *guard, m <= K - U, nu + delta <= Dstar,
                  n + M <= T, m + estar + delta <= T,
                  n + U + m + estar + delta <= 2*T, n + K - p + estar + delta <= 2*T)

    # Spans (2) and (3), with the latter expressed as a maximum.
    gp = z + f - y
    span = lo(jg + ji, gp)
    span_if = lo(ji + jf, hi(gp, jg + jf))
    for row, l, r, s in (("GI", x, y, span), ("IG", y, x, span), ("IF", y, x, span_if)):
        h, _, g, a, e = replies[row[0]]
        m, n, _, _, eA = replies[row[1]]
        b, V, Y, Z, J, L = (E(row + sub) for sub in "bVYZJO")
        d = V + Z
        eps = 97 - l - b - d
        v = K - l - z
        rho = z - l + F(Q, 2) - f - s
        omega = pos(-rho)
        lam = lo(pos(rho), lo(Q - h - l, eA))
        all_of(row, 0 <= Y, Y <= F(Q, 2), Y <= b, b <= Y + D,
               0 <= V, V <= v, 0 <= Z, Z <= l + f - F(Q, 2) + lam,
               Y + Z <= l + f + lam, J >= 0, J >= V + a - v,
               J <= a, J <= V, L >= 0, L <= e, L <= K - b - d, eps > 0)
        for t in (b, d, J + L, Y + Z):
            band(row + " spectrum", t)
        any_of(row + " C1", r + a + g > T, r + a + 2*g + h + b + Z > 2*T)
        any_of(row + " C2 (allowance in section 8)", r + g + b - Y + J > T,
               r + g + b + h + Z + a > 2*T, Y + h + Z > T)
        all_of(row + " C3", r + Y > Q)
        any_of(row + " C4", d + z > Q, 2*(z + V) > 2*l + 25)
        exclude_fit(row, l, m, n, lo(n, V + omega), eA - lam)
        N = 85 - l - r
        exclude_fit(row + " (12)", l, l + N - P, N, pos(lo(b, d) - r + f),
                    K - b - d, N <= U)
        sr = h + a + g
        forbidden(row + " Lemma 13", sr <= T, l + J + L <= T, l + d + sr + L <= 2*T,
                  2*sr + b <= 2*T, 2*sr <= P + b, 3*sr <= 2*Q + b,
                  2*sr + l + d + L - b <= 2*Q)

        # Lemma 14. Both orders and both rows of its table. No numerical
        # search. The third alternative in (8) is itself a conjunction.
        for anchor, doubles, ins, priv in (
                ("R", (d,b,l), (J,0,h), (0,a+g-J,L)),
                ("C", (b,d,l), (Y,Z,0), (z-Z,r-Y,0))):
            i1, i2, i3 = ins
            j1, j2, j3 = priv
            p1, p2, p3 = doubles
            s0 = i2 + i3 + j1
            gamma = i1 + j2 + j3 + eps - y + f
            eta = pos(gamma - i1)
            theta = hi(y, P + s0 - y)
            c1 = j1
            c3 = lo(eta, j3) if anchor == "R" else 0  # min(eta,0)=0
            c2 = eta - c3
            total = c1 + c2 + c3
            d1, d2, d3 = (total - c for c in (c1,c2,c3))
            beta = F(Q, 2) - eps
            D1 = hi(beta - d1/2, Q - p1 - d1)
            D2 = hi(beta - d2/2, Q - p2 - d2)
            t0 = hi(gamma - eta, (p1 + eps - d1)/2)
            v0 = hi(i2, (p2 + eps - d2)/2)
            w0 = hi(i3, (p3 + eps - d3)/2)
            for mode in (0,1):
                tmax = lo(p1, U - f - eta)
                extra = []
                if mode == 0:
                    tmax, vmax = lo(tmax, D1), D2
                else:
                    vmax = U - f - d2
                    extra = [2*M <= K - 2*eps + Dn for Dn in (d1,d2)]
                cut_v = lo(p2, lo(vmax, T - total - t0 - w0))
                cut_w = hi(w0, T - total - tmax - cut_v)
                estar = cut_w + d3 + p3 - Q
                astar = K - p3 - cut_v - c1
                common = [s0 < y, *extra, c2 <= j2, cut_v >= v0, t0 <= tmax, cut_w <= p3]
                label = f"{row} Lemma 14 {anchor} row {mode}"
                forbidden(label + " (8a)", *common, 2*cut_w + d3 <= Q - 2*eps)
                forbidden(label + " (8b)", *common, estar <= 0)
                forbidden(label + " (8c)", *common, estar <= U - y, estar + astar <= theta)
    return coords, expected


class Parser:
    """Parse only the fully parenthesized arithmetic and prefix min used here."""
    token = re.compile(r"p\.[A-Za-z]+|m[0-9]+ p|min|[0-9]+|[-+*/()≤<]")

    def __init__(self, source, symbols):
        self.rest = source
        self.symbols = symbols

    def take(self):
        match = self.token.match(self.rest)
        check(match, f"unrecognized token near {self.rest[:60]!r}")
        self.rest = self.rest[match.end():].lstrip()
        return match[0]

    def expr(self):
        token = self.take()
        if token.isdigit():
            return E(int(token)), None
        if token in self.symbols:
            return self.symbols[token], None
        if token == "-":
            return -self.expr()[0], None
        if token == "min":
            a, _ = self.expr()
            b, args = self.expr()
            return lo(a, b), [a] + (args or [b])
        check(token == "(", f"unexpected symbol {token!r}")
        left, args = self.expr()
        op = self.take()
        if op == ")":
            return left, args
        check(op in "+-*/", f"unexpected operator {op!r}")
        right = self.expr()[0]
        check(self.take() == ")", "unbalanced parenthesis")
        value = {"+": E.__add__, "-": E.__sub__, "*": E.__mul__, "/": E.__truediv__}
        return value[op](left, right), None

    def done(self):
        check(not self.rest, f"unexpected trailing text {self.rest[:60]!r}")

    def relation(self):
        a = self.expr()[0]
        sign = self.take()
        check(sign in ("<", "≤"), f"unexpected relation {sign!r}")
        b = self.expr()[0]
        self.done()
        return ("atom", a < b if sign == "<" else a <= b)


def cnf(formula, neg=False):
    """Expand Boolean abbreviations. Use De Morgan and distributivity."""
    op, child = formula
    if op == "atom":
        return [frozenset([opposite(child) if neg else child])]
    if op == "not":
        return cnf(child, not neg)
    check(op == "or" and child, "bad disjunction")
    if neg:
        return [clause for member in child for clause in cnf(member, True)]
    acc = [frozenset()]
    for member in child:
        acc = [left | right for right in cnf(member) for left in acc]
    return acc


def parse_statement(source, coords, raw=False):
    # Fail closed on extra declarations or unsupported syntax.
    start = """import Mathlib.Basic.Real.Basic

-- Generated by statement.py. Do not edit by hand.
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Erdos644

/-! Necessary numerical conditions on the geometric coordinates.
Names follow cuts/conditions.py. The auxiliary functions are
definitions. The only free parameters are the 34 fields of Profile. -/

structure Profile where
"""
    check(source.startswith(start), "unexpected header, imports, options or Profile")
    src = source[len(start):]
    fields, src = src.split("\n\n", 1)
    check(fields.splitlines() == [f"  {field} : ℝ" for field in coords],
          "unexpected fields or types in Profile")
    symbols = {"p." + name: E(name) for name in coords}
    minima, aux, reqs = {}, {}, {}
    head, src = src.split("\n\n", 1)
    for line in head.splitlines():
        match = re.fullmatch(r"noncomputable def m(\d+) \(p : Profile\) : ℝ := (.+)", line)
        check(match, f"bad minimum {line[:50]}")
        num = int(match[1])
        check(num not in minima, f"duplicate m{num}")
        parser = Parser(match[2], symbols)
        result, args = parser.expr()
        parser.done()
        check(args and len(args) in (2,3), f"unexpected arity m{num}")
        minima[num] = args
        symbols[f"m{num} p"] = E(f"#{num}") if raw else result

    def disjunction(s):
        children = []
        for term in s.split(" ∨ "):
            hit = re.fullmatch(r"(¬ )?aux(\d+) p", term)
            if hit:
                ref = aux[int(hit[2])]
                children.append(("not", ref) if hit[1] else ref)
            else:
                children.append(Parser(term, symbols).relation())
        return ("or", tuple(children))

    aux_text, req = src.split("structure Requirements (p : Profile) : Prop where\n")
    for section in aux_text.strip().split("\n\n"):
        first, rest = section.split("\n", 1)
        match = re.fullmatch(r"def aux(\d+) \(p : Profile\) : Prop :=", first)
        check(match, f"unknown definition {first[:50]}")
        num = int(match[1])
        check(num not in aux, f"duplicate aux{num}")
        aux[num] = disjunction(rest.strip().replace("\n  ", " "))
    check(req.endswith("\n\nend Erdos644\n"), "unexpected trailing declarations")
    req = req.removesuffix("\n\nend Erdos644\n")
    for line in req.replace("\n    ", " ").splitlines():
        match = re.fullmatch(r"  req(\d+) : (.+)", line)
        check(match, f"unexpected requirement {line[:50]}")
        num = int(match[1])
        check(num not in reqs, f"duplicate req{num}")
        reqs[num] = disjunction(match[2])
    return symbols, minima, aux, reqs


def match_clauses(expected, actual):
    left = Counter(clause for _, clause in expected)
    right = Counter(clause for _, clause in actual)
    if left == right:
        return
    missing, extra = left - right, right - left
    labels = [tag for tag, clause in expected if clause in missing]
    extras = [tag for tag, clause in actual if clause in extra]
    raise ValueError(f"{sum(missing.values())} unmatched paper clauses {labels[:12]}, "
                     f"{sum(extra.values())} unmatched Lean clauses {extras[:12]}")


def check_statement(source):
    names, expected = paper()
    _, mins, aux, reqs = parse_statement(source, names)
    actual = [(f"req{num}", clause) for num, formula in reqs.items() for clause in cnf(formula)]
    match_clauses(expected, actual)
    check(len(mins) == 120 and len(aux) == 18, "unexpected number of definitions")
    return len(names), len(mins), len(aux), len(reqs), len(actual)


def check_export(root, source):
    """Compare expanded clauses before substitution of the 120 minimum coordinates.

    This independent part reads declarations, NOT Lean proof terms. Kernel
    verification of those terms must be performed separately.
    """
    def read(name):
        return (root / f"{name}.lean").read_text(encoding="utf-8")

    check(read("Statement") == source, "export has another Statement.lean")
    names, _ = paper()
    symbols, minima, aux, reqs = parse_statement(source, names, raw=True)
    vector = read("Transfer").split("noncomputable def vector (p : Profile) : Vars\n")[1]
    vector, _ = vector.split("  | _ => 0\n\nnoncomputable def pt (p : Profile) : Point := realPoint (vector p)")
    indexes = {}
    for j, line in enumerate(vector.splitlines()):
        prefix = f"  | {j} => "
        check(line.startswith(prefix), "nonconsecutive vector")
        name = line[len(prefix):]
        check(name == "1" if j == 0 else name in symbols, f"bad vector index {j}")
        indexes[j] = E(1) if not j else symbols[name]
        if name.startswith("m"):
            check(name == f"m{j} p", "mismatched index of minimum")
    check(Counter(v.key() for v in indexes.values()) ==
          Counter(v.key() for v in [E(1), *symbols.values()]), "vector is not bijective")

    atoms, raw_rows, bool_defs = {}, {}, {}

    def or_refs(text):
        out = []
        for term in text.split(" ∨ "):
            hit = re.fullmatch(r"(¬ )?a(\d+) x", term)
            check(hit, f"bad reference {term}")
            ref = atoms[int(hit[2])]
            out.append(("not", ref) if hit[1] else ref)
        return ("or", tuple(out))

    for line in read("Atoms").splitlines():
        if line.startswith("def r"):
            hit = re.fullmatch(r"def r(\d+) : Row := \[(.*)\]", line)
            check(hit, f"bad row {line}")
            num = int(hit[1])
            check(num not in raw_rows, f"duplicate row {num}")
            row = E(0)
            for pair in hit[2].split(", "):
                match = re.fullmatch(r"\((\d+),(-?\d+)\)", pair)
                check(match, f"bad coordinate {pair}")
                row += indexes[int(match[1])] * int(match[2])
            raw_rows[num] = ("atom", row >= 0)
        elif line.startswith("def a"):
            hit = re.fullmatch(r"def a(\d+) \(x : Point\) : Prop := (.*)", line)
            check(hit, f"bad atom {line}")
            num = int(hit[1])
            check(num not in atoms, f"duplicate a{num}")
            if num in raw_rows:
                check(hit[2] == f"x.test r{num}", f"bad row link a{num}")
                atoms[num] = raw_rows[num]
            else:
                atoms[num] = bool_defs[num] = or_refs(hit[2])

    check(len(raw_rows) == 917 and len(atoms) == 935, "wrong atom counts")
    check(bool_defs.keys() == aux.keys(), "different Boolean auxiliaries")
    for num, formula in bool_defs.items():
        # A negated weak row is printed as a strict inequality in Statement.
        check(cnf(formula) == cnf(aux[num]), f"a{num} differs from aux{num}")
    parts, groups = read("Clauses").split("structure Constraints (x : Point) : Prop where\n")
    groups = groups.split("\n\n", 1)[0].splitlines()
    current, actual = [], {}
    for line in parts.splitlines():
        if line.startswith("structure "):
            j = len(current)
            check(line == f"structure Part{j} (x : Point) : Prop where", "bad Part")
            current.append(f"  p{j} : Part{j} x")
        elif line.startswith("  h"):
            hit = re.fullmatch(r"  h(\d+) : (.*)", line)
            check(hit and current, "malformed Part field")
            num = int(hit[1])
            check(num not in actual, f"duplicate h{num}")
            actual[num] = or_refs(hit[2])
    check(groups == current, "missing or extra Part in Constraints")
    for num, formula in reqs.items():
        check(cnf(actual.pop(num)) == cnf(formula), f"h{num} differs from req{num}")
    bounds = []
    for num, args in minima.items():
        m = symbols[f"m{num} p"]
        bounds.extend((f"m{num} upper", frozenset([m <= a])) for a in args)
        bounds.append((f"m{num} attained", frozenset(a <= m for a in args)))
    match_clauses(bounds, [(f"h{n}", c) for n, form in actual.items() for c in cnf(form)])
    check(len(bounds) == len(actual), "additional constraints")
    goal = read("Infeasible")
    check("theorem noCounterprofile (p : Profile) : ¬ Requirements p :=\n"
          "  fun h => impossible (pt p) (transfer p h)\n" in goal, "changed conclusion")
    check("theorem noRealSolution (x : Vars) : ¬ Constraints (realPoint x) :=\n"
          "  impossible (realPoint x)\n" in goal, "changed real conclusion")
    return len(raw_rows), len(actual), len(reqs) + len(actual)


def reference(text):
    if text in ("True", "¬ True"):
        return 1 if text == "True" else -1
    match = re.fullmatch(r"(¬ )?a(\d+) x", text)
    check(match, f"invalid literal {text}")
    return int(match[2]) * (-1 if match[1] else 1)


def replay(root, certificate):
    """Replay the certificate with ONLY exported Lean data and Python integers.

    All initial clauses must be justified by a field, by the truth constant,
    or by the two directions of an actual disjunction definition. Compare
    derived types, integer weights, and propagation references to Lean.
    """
    def read(name):
        return (root / f"{name}.lean").read_text(encoding="utf-8")

    rows, definitions, hypotheses = {}, Counter(), {}
    for line in read("Atoms").splitlines():
        if line.startswith("def r"):
            hit = re.fullmatch(r"def r(\d+) : Row := \[(.*)\]", line)
            cells = re.findall(r"\((\d+),(-?\d+)\)", hit[2])
            rows[int(hit[1])] = [(int(j), int(c)) for j, c in cells]
        elif line.startswith("def a") and "x.test" not in line:
            hit = re.fullmatch(r"def a(\d+) \(x : Point\) : Prop := (.*)", line)
            j = int(hit[1])
            members = tuple(map(reference, hit[2].split(" ∨ ")))
            definitions[(-j, *members)] += 1
            for v in members:
                definitions[(j, -v)] += 1
    for line in read("Clauses").splitlines():
        if line.startswith("  h"):
            hit = re.fullmatch(r"  h(\d+) : (.*)", line)
            hypotheses[int(hit[1])] = tuple(map(reference, hit[2].split(" ∨ ")))

    def theorems(module):
        result = {}
        for paragraph in read(module).split("\n\n"):
            if not paragraph.startswith("theorem c"):
                continue
            head, proof = paragraph.split("\n", 1)
            hit = re.fullmatch(r"theorem c(\d+) \(x : Point\)(?: \(_?h : Constraints x\))? : (.*) :=", head)
            check(hit, f"bad theorem declaration {head}")
            index = int(hit[1])
            check(index not in result, f"duplicate c{index}")
            terms = hit[2].split(" → ")
            check(terms.pop() == "False", f"bad theorem conclusion c{index}")
            result[index] = (tuple(-reference(v) for v in terms), proof)
        return result

    base = theorems("Clauses")
    arith = theorems("Arithmetic")
    prop = theorems("Propagation")
    check(set(base) == set(range(1,682)), "initial clause indices")
    check(base[1][0] == (1,), "missing True")
    for number, body in hypotheses.items():
        check(base[number][0] == body, f"bad initial c{number}")
    extras = Counter(base[n][0] for n in base if n != 1 and n not in hypotheses)
    check(extras == definitions, "initial clauses beyond requirements and minima")
    clauses = {n: body for n, (body, _) in base.items()}
    stats = Counter()
    for line in certificate.read_text(encoding="ascii").splitlines():
        number = len(clauses) + 1
        tag, *items = line.split()
        values = list(map(int, items))
        if tag == "F":
            check(values and len(values) % 2 == 0, f"bad F c{number}")
            total = Counter()
            negative = False
            terms = []
            for literal, weight in zip(values[::2], values[1::2]):
                check(weight > 0 and abs(literal) in rows, f"invalid weight or row c{number}")
                sign = 1 if literal > 0 else -1
                negative |= sign == -1
                for j, coefficient in rows[abs(literal)]:
                    total[j] += sign * coefficient * weight
                terms.append(f"⟨r{abs(literal)}, {str(literal > 0).lower()}, {weight-1}⟩")
            value = total.pop(0, 0)
            check(not any(total.values()), f"nonconstant c{number}")
            check(value < 0 or value == 0 and negative, f"noncontradiction c{number}")
            if value < 0:
                terms.append(f"⟨negOne, false, {-value-1}⟩")
            stats["zero" if value == 0 else "negative"] += 1
            body = tuple(-v for v in values[::2])
            exported, proof = arith.pop(number)
            check("refute x [" + ", ".join(terms) + "] rfl rfl" in proof, f"wrong terms c{number}")
        else:
            check(tag == "R" and values.count(0) == 1, f"bad tag or delimiter c{number}")
            boundary = values.index(0)
            body = tuple(values[:boundary])
            hints = values[boundary+1:]
            check(hints and all(0 < abs(v) <= 936 for v in body), f"bad R c{number}")
            forced = {-v for v in body}
            for step, prev in enumerate(hints):
                check(prev in clauses, f"bad reference c{prev} in c{number}")
                alive = [v for v in clauses[prev] if -v not in forced]
                if step + 1 < len(hints):
                    check(len(alive) == 1, f"non-unit c{prev} in c{number}")
                    forced.add(alive[0])
                else:
                    check(not alive, f"missing conflict c{number}")
            exported, proof = prop.pop(number)
            used = list(map(int, re.findall(r"\bc(\d+) x\b", proof)))
            check(hints == used, f"wrong chain c{number}")
            stats["R"] += 1
        check(exported == body, f"different conclusion c{number}")
        clauses[number] = body
    check(not arith and not prop and len(clauses) == 1380 and clauses[1380] == (),
          "certificate or export incomplete")
    return stats


def check_rounding():
    """Exact vertex check for the overflow case of Lemma 14, p. 14.

    In a fixed branch let i be the rounded-down double, j its competitor,
    k the private index. Fractional parts are ri,rj,rk,c. The closed domain
    ri <= rj, ri+rj+rk+c <= 1, all nonnegative, is the convex hull of
    0, e_j, e_k, e_c, (e_i+e_j)/2: barycentric weights are respectively
    1-sum, rj-ri, rk, c, 2ri. All checked changes are affine. Vertices
    on the boundary are evaluated by continuation from the overflow case.
    """
    count = 0
    for k in (1, 2):  # zero based, the first private count is integral
        for i in set(range(3)) - {k}:
            j, = set(range(3)) - {k, i}
            for ri, rj, rk, c in ((0,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
                                  (F(1,2),F(1,2),0,0)):
                a, b = [0]*3, [0]*3
                a[i], a[j], a[k], b[k] = -ri, 1-rj, 1-rk, 1-c
                check(sum(a) + sum(b) == 3 - (ri + rj + rk + c), "wrong total")
                for t in range(3):
                    check(sum(a) - a[t] >= 0, "decreasing pair sum")
                    check(2*a[t] + sum(b) - b[t] >= 0, "decreasing (9)")
                check(a[0] + 2*a[1] + b[0] + b[2] >= 0, "decreasing combined bound")
                count += 1
    return count


def self_test(source):
    """Negative controls. No file is edited."""
    cases = (
        ("  IFJ : ℝ", "  IFJ : ℕ"),
        ("p.y ≤ p.x", "p.y < p.x"),
        ("(min (p.Ga) (p.Fa))", "(min (p.Ga) (p.Ia))"),
        ("(98 / 3)", "(97 / 3)"),
        ("req143 : ¬ aux182 p", "req143 : aux182 p"),
        ("¬ aux170 p ∨", "aux170 p ∨"),
        ("(98 / 3) < ((85 - p.x) - p.y) ∨", "((85 - p.x) - p.y) < (98 / 3) ∨"),
        ("(p.GIY + p.Gh) + p.GIZ", "(p.GIY + p.Gh) + p.IGZ"),
        ("req681 : p.y ≤", "req681 : p.y <"),
        ("(-m145 p) <", "(-m145 p) ≤"),
    )
    for before, after in cases:
        check(before in source, f"self-test pattern not found: {before}")
        altered = source.replace(before, after, 1)
        try:
            check_statement(altered)
        except ValueError:
            continue
        raise RuntimeError(f"undetected alteration: {before} -> {after}")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement", nargs="?", type=Path,
                        default=Path(__file__).with_name("Statement.lean"))
    parser.add_argument("--export", type=Path)
    parser.add_argument("--certificate", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.certificate and not args.export:
        parser.error("--certificate requires --export")
    file = args.statement / "Statement.lean" if args.statement.is_dir() else args.statement
    source = file.read_text(encoding="utf-8")
    n, m, b, r, c = check_statement(source)
    print(f"PASS Statement: {n} real fields, {m} minima, {b} Boolean definitions, "
          f"{r} requirements, {c} matched clauses after expansion.")
    if args.export:
        a, t, u = check_export(args.export, source)
        print(f"PASS export: {a} row atoms, {t} minimum clauses, "
              f"{u} fields of Constraints via its parts.")
        if args.certificate:
            stats = replay(args.export, args.certificate)
            print(f"PASS replay: {stats['negative']} negative constants, "
                  f"{stats['zero']} strict zeros, {stats['R']} propagation chains. "
                  "Final clause c1380 is empty.")
    print(f"PASS Lemma 14: {check_rounding()} vertex tests over the four overflow branches.")
    if args.self_test:
        print(f"PASS self-test: rejected {self_test(source)} altered statements.")
    print("Scope: source formulas and overflow rounding. No kernel compilation or geometric proof.")


if __name__ == "__main__":
    main()
