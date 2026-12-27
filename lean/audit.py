"""Cross-check the Lean sources for the fixed numerical system K = 413.

Run python -B audit.py from the lean directory, or give the repository root
as the sole argument. Only the Python standard library is needed.

This is a diagnostic for this particular layout of the sources. It parses
a small fragment of Statement.lean and compares it with a transcription
of the paper made separately by a second AI context. It then recovers the integer rows,
checks every positive scale factor, and replays the certificate from
the Lean text. The final comparison imports supplement/conditions.py.
The generators and the certificate verifier are never imported.

The script assumes the meanings of ordinary arithmetic and logic in the
Lean text. It cannot replace type checking in Lean or independent review
of the paper's combinatorial deductions.
"""

import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction
import operator
from pathlib import Path
import re
import sys


# An expression is a rational linear combination of coordinates, constants
# (index 0), and absolute values of earlier expressions (negative indices).
# Reuse an absolute value after normalizing its argument up to sign and
# positive scale. This recognizes, for instance, max(a,b) = a + (b-a)_+.
abs_symbols = {}


def normalized(terms):
    if not terms:
        return ()
    scale = abs(terms[min(terms)])
    return tuple((j, x / scale) for j, x in sorted(terms.items()))


def constant(a):
    return a if isinstance(a, Expr) else Expr({0: a})


def variable(j):
    return Expr({j: 1})


class Expr:
    def __init__(self, terms):
        self.terms = {j: Fraction(v) for j, v in terms.items() if v}

    def scalar(self):
        assert not set(self.terms) - {0}
        return self.terms.get(0, Fraction(0))

    def __neg__(self):
        return self * (-1)

    def __add__(self, other):
        d = self.terms.copy()
        for j, c in constant(other).terms.items():
            d[j] = d.get(j, 0) + c
        return Expr(d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, Expr):
            if set(other.terms) - {0}:
                return other * self.scalar()
            other = other.scalar()
        return Expr({j: c * other for j, c in self.terms.items()})

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * (1 / constant(other).scalar())

    def __le__(self, other):
        return nonnegative(constant(other) - self)

    def __ge__(self, other):
        return nonnegative(self - other)

    def __lt__(self, other):
        return negate(self >= other)

    def __gt__(self, other):
        return negate(self <= other)


def absolute(t):
    if not set(t.terms) - {0}:
        return constant(abs(t.scalar()))
    key = min(normalized(t.terms), normalized((-t).terms))
    j = abs_symbols.setdefault(key, -1 - len(abs_symbols))
    return variable(j) * abs(t.terms[min(t.terms)])


def minimum(a, b, *rest):
    if rest:
        b = minimum(b, *rest)
    return (constant(a) + b - absolute(constant(a) - b)) / 2


def maximum(a, b):
    return (constant(a) + b + absolute(constant(a) - b)) / 2


def pos(a):
    return maximum(a, 0)


# A leaf represents a nonnegative or strictly negative rational row.
# Push negations to leaves, evaluate constants and discard repeated
# operands. Different requirement fields are compared separately, so the
# inconsistency of the full system cannot mask a transcription error.
def nonnegative(t):
    if not set(t.terms) - {0}:
        return t.scalar() >= 0
    return ("ge", normalized(t.terms))


def negate(t):
    if type(t) is bool:
        return not t
    kind, value = t
    if kind in ("ge", "lt"):
        return ("lt" if kind == "ge" else "ge", value)
    return join("and" if kind == "or" else "or", *(negate(x) for x in value))


def join(kind, *args):
    identity = kind == "and"
    children = set()
    for arg in args:
        if type(arg) is bool:
            if arg != identity:
                return not identity
        elif arg[0] == kind:
            children.update(arg[1])
        else:
            children.add(arg)
    if not children:
        return identity
    if len(children) == 1:
        return next(iter(children))
    return (kind, frozenset(children))


def OR(*args):
    return join("or", *args)


def AND(*args):
    return join("and", *args)


# Read only the fully parenthesized arithmetic used in Statement.lean.
def parse(s):
    tokens = re.findall(r"m\d+ p|p\.\w+|min|\d+|[-+*/()]", s)
    assert "".join(tokens).replace(" ", "") == s.replace(" ", ""), s
    stream = iter(tokens)

    def expression():
        a = next(stream)
        if a.isdigit():
            return int(a)
        if a.startswith("p.") or re.fullmatch(r"m\d+ p", a):
            return a
        if a == "min":
            return ("min", expression(), expression())
        if a == "-":
            return ("neg", expression())
        assert a == "(", s
        x = expression()
        op = next(stream)
        if op == ")":
            return x
        assert op in ("+", "-", "*", "/"), s
        y = expression()
        assert next(stream) == ")", s
        return (op, x, y)

    tree = expression()
    assert next(stream, None) is None, s
    return tree


operations = {
    "min": minimum, "neg": operator.neg, "+": operator.add,
    "-": operator.sub, "*": operator.mul, "/": operator.truediv,
}


def evaluate(tree, env):
    if isinstance(tree, int):
        return constant(tree)
    if isinstance(tree, str):
        return env[tree]
    return operations[tree[0]](*(evaluate(a, env) for a in tree[1:]))


def arguments(tree):
    if isinstance(tree, tuple) and tree[0] == "min":
        return arguments(tree[1]) + arguments(tree[2])
    return [tree]


def inequality(s, env):
    a, cmp, b = re.split(r" (≤|<) ", s)
    a, b = evaluate(parse(a), env), evaluate(parse(b), env)
    return a <= b if cmp == "≤" else a < b


def disjuncts(s, env, refs, ids=None):
    for text in s.split("∨"):
        p = text.strip()
        m = re.fullmatch(r"(¬ )?aux(\d+) p", p)
        if m:
            index = int(m[2])
            if ids is None:
                yield negate(refs[index]) if m[1] else refs[index]
            else:
                yield -index if m[1] else index
        else:
            test = inequality(p, env)
            yield test if ids is None else ids[test]


def paper_conditions(env):
    """Transcribe the displayed formulas, keyed by their req numbers."""

    def take(tag, keys):
        return [env["p." + tag + k] for k in keys]

    def group(index, *items):
        for j, item in enumerate(items, index):
            assert j not in paper
            paper[j] = item

    def spectrum(a):
        return [a >= 0, OR(a >= y, a <= S0), OR(a > 186, a <= M)]

    def fit(p, m, n, nu, t):
        static = AND(
            m + t + nu <= 346, n + t + nu <= 279, 2*m + t <= 279,
            m + n + 2*t <= p + 212, 2*(n + t) <= 2*p + 145,
            nu + 2*m + n + 3*t <= 558,
        )
        upper = maximum(413 - p - 119, 67 + m) + t
        adaptive = AND(
            m <= 227, nu + t <= 119, n + M <= 346,
            m + upper + t <= 346, n + 186 + m + upper + t <= 692,
            n + 413 - p + upper + t <= 692,
        )
        return OR(static, adaptive)

    def low(p, b, d, eps):
        qB, qE = d - 134 + eps, b - 134 + eps
        hb, he = (y + qB - qE)/2, (y + qE - qB)/2
        return AND(
            134 + 2*eps <= y, p + 134 + eps <= 2*y, 413 + 2*eps <= 558,
            p + 67 - y > 0, hb > 0, hb <= d, he > 0, he <= b,
            2*minimum(hb, S0) + qE <= 279, 2*minimum(he, S0) + qB <= 279,
        )

    paper = {}
    x, y, z = take("", "xyz")
    M = 480 - 2*y
    S0 = 134 - pos(186 - M)
    D = 413 - x - y
    group(2, x >= y, y > 145, 2*x + y <= 480, z > x - 67, z < x + y - 212)

    # Three replies, the joint tests, and the small trace test.
    G, I, F = [take(t, "hcja") for t in "GIF"]
    replies = [(10, G, x, y, 0), (24, I, y, x, 0), (51, F, x, y, pos(G[0] - D))]
    for offset, (h, c, j, a), l, r, delta in replies:
        group(
            offset, h >= 0, h < l, c >= l, h < r + c - 212,
            j >= 0, j <= z + 67 - l + delta, c <= 413 - r - z + j,
            a >= 0, a <= 413 - l - z, 413 - h - c - a >= 0, *spectrum(c),
        )
        if offset != 51:
            group(23 if offset == 10 else 47, OR(r + z + h > 346, c + r + z - 145 > 279))

    p, q, r = I[1], x, I[0]
    h0 = maximum(2*p - 279, p + q + r - 346)
    j0 = h0 + 413 - p - q
    c0 = 279 - p
    w0 = maximum(y, 212 - q + c0)
    a0 = 2*w0 + pos(c0 - h0)
    group(46, negate(AND(
        p >= y, q >= y, q <= 186, j0 < y, p + q <= 212 + y,
        2*q + r <= 279 + y, r + 67 <= w0, q + r + 134 <= a0, p + 201 <= a0,
    )))

    # Disjoint traces. Split i <= x - max(h_G,D) into its two bounds.
    # The next four fields forbid the simultaneous fits (R1) through (R4).
    i = env["p.i"]
    group(64, i >= 0, i <= F[0], F[0] - i <= D, i <= x - G[0], i <= x - D)
    u = 413 - y - z
    A = x + u + G[2] + F[2]
    B = y + minimum(G[3], F[3]) + G[2]
    fh, _, fj, fa = F
    group(
        72,
        negate(AND(A <= 346, B <= 346, A + B + fh - i <= 692)),
        negate(AND(x + u + fj <= 346, B + fh <= 346)),
        negate(AND(y + i + fj + fa <= 346, z + i + D <= 346, x + u + fj <= 346)),
        negate(AND(
            y + fa + fj <= 346, z + fh <= 346, x + u + fj <= 346,
            413 + x + fh + fj <= 692, 826 + i + 2*fj + fa <= 1038,
        )),
    )

    # Rows of the comparison table in responses.tex. L is named O in Lean.
    s1 = minimum(G[2] + I[2], z + 67 - y)
    s2 = minimum(I[2] + F[2], maximum(z + 67 - y, G[2] + F[2]))
    comparisons = [
        ("GI", x, y, G, I, s1, 89, 170),
        ("IG", y, x, I, G, s1, 243, 323),
        ("IF", y, x, I, F, s2, 402, 482),
    ]
    for tag, l, r, R, A, s, start, lower in comparisons:
        h, c, g, a = R
        m, n, _, aA = A
        e, ext = 413 - h - c - a, 413 - m - n - aA
        u, v = 413 - r - z, 413 - l - z
        rho = 346 - l - u - s
        w = pos(-rho)
        lam = minimum(pos(rho), 279 - h - l, ext)
        t = ext - lam
        b, V, Y, Z, J, L = take(tag, "bVYZJO")
        d, q = V + Z, J + L
        eps = 547 - l - b - d
        group(
            start, b >= Y, b <= Y + D, Y >= 0, Y <= r, V >= 0, V <= v,
            Z >= 0, Z <= l + 67 - r + lam, Y + Z <= l + 67 + lam,
            eps > 0, *spectrum(b), *spectrum(d),
        )
        # In (S), 145 < l < 167.5 follows from the initial range.
        # Thus l <= 279 and pos(2*l-279) = 2*l-279.
        group(
            start + 22,
            OR(b > 279, d > 279, l + b + d - 346 < 2*l - 279 + pos(2*b - 279) + pos(2*d - 279)),
            OR(b > 186, d > 186, b >= y, d >= y),
            OR(r + a + g > 346, r + a + 2*g + h + b + Z > 692),
            J >= 0, J >= V + a - v, J <= a, J <= V,
            L >= 0, L <= e, L <= 413 - b - d,
            # The extra disjunct in (C2) is impossible by Y+Z <= l+67+lam
            # and lam <= 279-h-l, as observed in closing.tex.
            OR(r + g + b - Y + J > 346, Y + h + Z > 346, r + g + b + h + Z + a > 692),
        )
        group(
            start + 56,
            negate(fit(l, m, n, minimum(n, V + w), t)), r + Y > 279,
            *spectrum(Y + Z), *spectrum(q),
            OR(q > S0, b > 346 - S0, h - q > y - 134, q - h > y - 134, h + q < b + 335 - 2*y),
        )
        # Colour tests, second use of the shared-pair tests and (H).
        for k, args in enumerate([(l, b, d), (b, l, d), (d, l, b)]):
            group(lower + 17*k, negate(low(*args, eps)))
        N = 480 - l - r
        group(
            lower + 61,
            OR(N > 186, negate(fit(l, l + N - 212, N, pos(minimum(b, d) - r + 67), 413 - b - d))),
            OR(4*eps > 3*(186 - M), l + eps > 238, b + eps > 238, d + eps > 238),
        )
    return paper


def read_statement(st, tr):
    # Reject unexpected fields in the two structures. This reader targets
    # the current layout, including the indentation of the disjunctions.
    profile = st.split("structure Profile where\n")[1].split("\n\n")[0]
    fields = [re.fullmatch(r"  (\w+) : ℝ", line)[1] for line in profile.splitlines()]
    mapping = {int(i): n for i, n in re.findall(r"^  \| (\d+) => (.*)$", tr, re.M)}
    assert mapping.pop(0) == "1"
    assert set(mapping) == set(range(1, 92)) and len(set(mapping.values())) == 91
    assert [p[2:] for p in mapping.values() if p.startswith("p.")] == fields
    assert len(fields) == len(set(fields)) == 34
    env = {p: variable(i) for i, p in mapping.items()}

    minimum_pattern = r"^noncomputable def m(\d+) \(p : Profile\) : ℝ := (.*)$"
    trees = {int(i): parse(v) for i, v in re.findall(minimum_pattern, st, re.M)}
    assert {f"m{j} p" for j in trees} == set(env) - {"p." + v for v in fields}
    assert len(trees) == 57
    body, requirements = st.split("structure Requirements (p : Profile) : Prop where\n")
    aux_pattern = r"def aux(\d+) \(p : Profile\) : Prop :=\n(.*?)\n\n"
    defs = {int(i): v.strip() for i, v in re.findall(aux_pattern, body, re.S)}
    assert len(defs) == 27
    requirements, end = requirements.split("\n\nend Erdos644")
    assert not end.strip()
    req = {}
    for line in requirements.replace(" ∨\n    ", " ∨ ").splitlines():
        m = re.fullmatch(r"  req(\d+) : (.+)", line)
        assert m and int(m[1]) not in req, line
        req[int(m[1])] = m[2]

    # Expand all minima and Boolean definitions in the 34 input variables.
    expanded = {p: x for p, x in env.items() if p.startswith("p.")}
    for i, tree in trees.items():
        expanded[f"m{i} p"] = evaluate(tree, expanded)
    aux = {}
    for j, v in defs.items():
        aux[j] = OR(*disjuncts(v, expanded, aux))
    lean = {j: OR(*disjuncts(v, expanded, aux)) for j, v in req.items()}
    paper = paper_conditions(expanded)
    assert paper.keys() == lean.keys(), paper.keys() ^ lean.keys()
    bad = [i for i in sorted(paper) if paper[i] != lean[i]]
    assert not bad, f"Requirements differing from the paper transcription: {bad}"
    print(f"Matched {len(req)} requirements, using {len(fields)} free coordinates, "
          f"{len(trees)} minima and {len(defs)} auxiliary disjunctions.")
    return mapping, env, trees, defs, req


def literal(s):
    m = re.fullmatch(r"(¬ )?(?:a(\d+) x|True)", s.strip())
    assert m, s
    return (-1 if m[1] else 1) * int(m[2] or 1)


def clause(v):
    return tuple(literal(t) for t in v.split("∨"))


def theorem_clauses(txt):
    result = {}
    pattern = r"^theorem c(\d+) \(x : Point\)(?: \(_?h : Constraints x\))? : (.*?) :=$"
    for i, conclusion in re.findall(pattern, txt, re.M):
        premises = conclusion.split(" → ")
        assert premises.pop() == "False"
        assert int(i) not in result
        result[int(i)] = tuple(-literal(p) for p in premises)
    return result


def check_scales(tr, rows, env):
    pattern = (
        r"^theorem sem(\d+) \(p : Profile\) : a(\d+) \(pt p\) ↔ (.*?) := by\n"
        r"  change .*\n  apply compareReal _ _ _ (.*?) \(by norm_num\)$"
    )
    scales = {}
    for i, j, expression, d in re.findall(pattern, tr, re.M):
        i = int(i)
        assert i == int(j) and i not in scales
        a, b = expression.split(" ≤ ")
        diff = evaluate(parse(b), env) - evaluate(parse(a), env)
        scale = evaluate(parse(d), env).scalar()
        assert scale > 0 and (scale * diff).terms == dict(rows[i]), (i, d)
        scales[i] = str(scale)
    assert set(scales) == set(rows)
    print("Positive scale factors", dict(Counter(scales.values())))


def check_clauses(at, cl, tr, env, trees, defs, req):
    # Here each m_i has its own coordinate. Identify literals by positive
    # scaling only, keeping strict and weak inequalities distinct.
    rows = {
        int(i): tuple(ast.literal_eval(v))
        for i, v in re.findall(r"^def r(\d+) : Row := (.*)$", at, re.M)
    }
    assert len(rows) == 604
    for i, r in rows.items():
        assert len(dict(r)) == len(r) and all(0 <= j <= 91 and c != 0 for j, c in r)
        assert f"def a{i} (x : Point) : Prop := x.test r{i}\n" in at
    ids = {nonnegative(Expr(dict(r))): i for i, r in rows.items()}
    assert len(ids) == len(rows)
    for t, i in list(ids.items()):
        ids[negate(t)] = -i

    pattern = r"^def a(\d+) \(x : Point\) : Prop := (?!x\.test)(.*)$"
    dmap = {int(i): clause(v) for i, v in re.findall(pattern, at, re.M)}
    assert dmap == {i: tuple(disjuncts(v, env, {}, ids)) for i, v in defs.items()}
    clauses = theorem_clauses(cl)
    assert set(clauses) == set(range(1, 545))
    parts = {int(i): clause(v) for i, v in re.findall(r"^  h(\d+) : (.+)$", cl, re.M)}
    assert all(clauses[i] == parts[i] for i in parts)
    assert all(parts[i] == tuple(disjuncts(v, env, {}, ids)) for i, v in req.items())

    # Check every structural clause, including both directions of all definitions.
    min_cs = []
    for i, tree in trees.items():
        args = [evaluate(a, env) for a in arguments(tree)]
        min_cs.extend((ids[variable(i) <= a],) for a in args)
        min_cs.append(tuple(ids[variable(i) >= a] for a in args))
    assert Counter(min_cs) == Counter(parts[i] for i in parts if i not in req)
    def_cs = []
    for i, d in dmap.items():
        def_cs += [(-i, *d)] + [(i, -v) for v in d]
    assert clauses[1] == (1,)
    assert Counter(def_cs) == Counter(clauses[i] for i in clauses if i != 1 and i not in parts)
    print(f"{len(clauses)} clauses = {len(req)} requirements + {len(min_cs)} minimum clauses "
          f"+ {len(def_cs)} definition clauses + true.")
    check_scales(tr, rows, env)
    return rows, dmap, clauses


def replay(arth, prop, proofs, rows, clauses):
    """Recover weighted sums and propagation hints from the Lean terms."""
    coeffs = theorem_clauses(arth)
    steps = theorem_clauses(prop)
    assert set(coeffs) == set(range(545, 1386)) and set(steps) == set(range(1386, 1722))
    assert len(proofs) == len(coeffs) + len(steps)
    strict_zero = slack = 0
    for i, block in enumerate(arth.split("\ntheorem c")[1:], 545):
        assert i == int(block.split(" ")[0])
        terms = re.findall(r"⟨(r\d+|negOne), (true|false), (\d+)⟩", block)
        acc = defaultdict(int)
        vals = []
        literals = []
        strict = False
        for j, (r, p, n) in enumerate(terms):
            coeff = (1 + int(n)) * (1 if p == "true" else -1)
            strict |= coeff < 0
            if r == "negOne":
                assert p == "false" and j == len(terms) - 1
                acc[0] -= coeff
                slack += 1
            else:
                row = int(r[1:])
                v = row if p == "true" else -row
                vals.extend([v, abs(coeff)])
                literals.append(-v)
                for k, c in rows[row]:
                    acc[k] += coeff * c
        if terms[-1][0] != "negOne":
            strict_zero += 1
        assert strict and not any(acc.values()) and tuple(literals) == coeffs[i], i
        assert proofs[i-545].split() == ["F", *map(str, vals)], i
        clauses[i] = tuple(literals)
    print(f"Replayed {len(coeffs)} combinations, {slack} with slack "
          f"and {strict_zero} with zero sum and a strict term.")

    hints_count = 0
    for i, block in enumerate(prop.split("\ntheorem c")[1:], 1386):
        assert i == int(block.split(" ")[0])
        block = block.split("\ntheorem impossible")[0]
        hints = list(map(int, re.findall(r"\bc(\d+) x\b", block)))
        conclusion = steps[i]
        assert proofs[i-545].split() == ["R", *map(str, conclusion), "0", *map(str, hints)], i
        asserted = [literal(t) for t in re.findall(r"^  have t\d+ : (.*?) := ", block, re.M)]
        assert len(hints) == len(asserted) + 1
        # Falsify the proposed clause. Each hint except the last must
        # force exactly the literal asserted in the corresponding have.
        false = set(conclusion)
        for k, j in enumerate(hints):
            assert 0 < j < i
            remaining = [v for v in clauses[j] if v not in false]
            if k == len(hints) - 1:
                assert not remaining, (i, j)
            else:
                assert remaining == [asserted[k]], (i, j)
                false.add(-asserted[k])
            hints_count += 1
        clauses[i] = conclusion
    assert clauses[1721] == ()
    print(f"Replayed {len(steps)} propagations with {hints_count} hints through empty c1721.")


def check_python(root, mapping, rows, dmap, clauses):
    # Import the original system only after the independent replay.
    sys.path.insert(0, str(root / "supplement"))
    import conditions

    orig = conditions.conditions()
    assert len(orig.variables) == 91
    for i, name in enumerate(orig.variables, 1):
        assert mapping[i] == (f"m{i} p" if name.startswith("_") else "p." + name)
    assert orig.rows == rows and {v: k for k, v in orig.definitions.items()} == dmap
    assert orig.clauses == [clauses[i] for i in range(1, 545)]
    print("Matched conditions.py on 91 coordinates, 604 arithmetic rows, "
          "27 definitions and 544 clauses.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=Path(__file__).resolve().parents[1],
                        help="repository containing lean and supplement")
    root = parser.parse_args().root.resolve()

    def read(name):
        return (root / "lean" / (name + ".lean")).read_text(encoding="utf-8")

    tr = read("Transfer")
    mapping, env, trees, defs, req = read_statement(read("Statement"), tr)
    rows, dmap, clauses = check_clauses(read("Atoms"), read("Clauses"), tr, env, trees, defs, req)
    proofs = (root / "supplement" / "certificate.txt").read_text(encoding="ascii").splitlines()
    replay(read("Arithmetic"), read("Propagation"), proofs, rows, clauses)
    check_python(root, mapping, rows, dmap, clauses)


if __name__ == "__main__":
    main()
