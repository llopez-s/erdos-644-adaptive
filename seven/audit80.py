"""Source audit of the numerical step for the 67/80 bound.

Run python -IB -X utf8 audit80.py beside lean_check.py. The default makes
a fresh source-only export. Pass --exported DIR to audit an existing export.
The arithmetic normalizer, source parser and proof-term reader are adapted
from ../lean/audit.py. The paper formulas are transcribed afresh. Only after
replaying the Lean terms does this process import conditions.py to compare
the Python system. This diagnostic assumes the given Lean syntax and ordinary
arithmetic and logic. It neither typechecks Lean nor proves the combinatorial
implications in the paper.
"""

from contextlib import contextmanager
import subprocess
from tempfile import TemporaryDirectory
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
    """Translate the seven-edge paper directly. Each field is checked separately."""
    paper = {}
    def fields(tag, letters):
        return [env["p." + tag + s] for s in letters]

    def record(start, *predicates):
        for j, p in enumerate(predicates, start):
            assert j not in paper
            paper[j] = p

    x, y, z = fields("", "xyz")
    K, f, T, Q, P, U = 80, 13, 67, 54, 41, 36
    M = 93 - 2*y
    S0 = 26 - pos(36 - M)
    D = K - x - y
    record(2, y <= x, y > 28, 2*x + y <= 93, x - f < z, z < x + y - P)

    def spectrum(q):
        return (q >= 0, OR(q >= y, q <= S0), OR(q > U, q <= M))

    G, I, F = [fields(tag, "hcja") for tag in "GIF"]
    # Reply definitions, the final section, and (J).
    for start, (h,c,j,a), l, r, shift in (
        (10, G, x, y, 0), (24, I, y, x, 0), (51, F, x, y, pos(G[0] - D))
    ):
        record(start, h >= 0, h < l, l <= c, h < r+c-P,
               j >= 0, j <= z+f-l+shift, c <= K-r-z+j,
               a >= 0, a <= K-l-z, h+c+a <= K, *spectrum(c))
        if start != 51:
            record({10: 23, 24: 47}[start], OR(r+z+h > T, c+r+z-28 > Q))

    # Small trace.
    p, q, r = I[1], x, I[0]
    h0 = maximum(2*p-Q, p+q+r-T)
    j0, c0 = h0+K-p-q, Q-p
    w0 = maximum(y, P-q+c0)
    a0 = 2*w0 + pos(c0-h0)
    record(46, negate(AND(p >= y, q >= y, q <= U, j0 < y, p+q <= P+y,
                          2*q+r <= Q+y, r+f <= w0, q+r+2*f <= a0, p+3*f <= a0)))

    # Trace i of F and four forbidden fits (R1)...(R4).
    i = env["p.i"]
    fh, _, fj, fa = F
    record(64, i >= 0, i <= fh, fh-i <= D, i <= x-G[0], i <= x-D)
    u = K-y-z
    A, B = x+u+G[2]+fj, y+minimum(G[3], fa)+G[2]
    record(72, negate(AND(A <= T, B <= T, A+B+fh-i <= 2*T)),
           negate(AND(x+u+fj <= T, B+fh <= T)),
           negate(AND(y+i+fj+fa <= T, z+i+D <= T, x+u+fj <= T)),
           negate(AND(y+fa+fj <= T, z+fh <= T, x+u+fj <= T,
                      K+x+fh+fj <= 2*T, 2*K+i+2*fj+fa <= 3*T)))

    def fit(p, m, n, nu, t):
        st = AND(m+t+nu <= T, n+t+nu <= Q, 2*m+t <= Q, m+n+2*t <= p+P,
                 2*(n+t) <= 2*p+28, nu+2*m+n+3*t <= 2*Q)
        dstar = U-f
        estar = maximum(K-p-dstar, f+m)+t
        ad = AND(m <= K-U, nu+t <= dstar, n+M <= T, m+estar+t <= T,
                 n+U+m+estar+t <= 2*T, n+K-p+estar+t <= 2*T)
        return OR(st, ad)

    # Directly eliminate the three intervals as in the final section.
    from itertools import product
    def trace():
        beta = 27 - eps
        gamma = a + g + L + eps - y + f
        lower = [(h,20), ((b+eps)/2,), (gamma,(d+eps)/2)]
        upper = [(beta,), (b,beta), (d,beta,U-f)]
        pairs = [lo <= hi for j in range(3) for lo,hi in product(lower[j],upper[j])]
        return AND(gamma <= J, *pairs, *(sum(terms) <= T for terms in product(*lower)),
                   *(sum(terms) >= T for terms in product(*upper)))

    # The comparison rows use O as the field name for the paper's L.
    s1 = minimum(G[2]+I[2], z+f-y)
    s2 = minimum(I[2]+F[2], maximum(z+f-y, G[2]+F[2]))
    for tag,l,r,R,A,s,start,after,pivot,bridge in (
        ("GI", x,y,G,I,s1,89,105,137,170),
        ("IG", y,x,I,G,s1,181,197,229,262),
        ("IF", y,x,I,F,s2,279,295,327,360),
    ):
        h,c,g,a = R
        m,n,_,aA = A
        e, eA = K-h-c-a, K-m-n-aA
        u,v = K-r-z, K-l-z
        rho = T-l-u-s
        omega = pos(-rho)
        lam = minimum(pos(rho), Q-h-l, eA)
        t = eA-lam
        b,V,Y,Z,J,L = fields(tag,"bVYZJO")
        d = V+Z
        eps = 106-l-b-d
        record(start, Y <= b, b <= Y+D, Y >= 0, Y <= r, V >= 0, V <= v,
               Z >= 0, Z <= l+f-r+lam, Y+Z <= l+f+lam, eps > 0,
               *spectrum(b), *spectrum(d))
        # C1 and C2. The middle disjunct of C2 in the numerical system is
        # explicitly allowed in the paper. Its impossibility follows from
        # Y+Z <= l+f+lambda and lambda <= Q-h-l.
        record(after, OR(r+a+g > T, r+a+2*g+h+b+Z > 2*T),
               J >= 0, J >= V+a-v, J <= a, J <= V, L >= 0, L <= e, L <= K-b-d,
               OR(r+g+b-Y+J > T, Y+h+Z > T, r+g+b+h+Z+a > 2*T))
        sr = h+a+g
        direct = AND(sr <= T, l+J+L <= T, l+d+sr+L <= 2*T, 2*sr+b <= 2*T,
                     2*sr <= P+b, 3*sr <= 2*Q+b, 2*sr+l+d+L-b <= 2*Q)
        record(pivot, negate(fit(l,m,n,minimum(n,V+omega),t)), r+Y > Q,
               *spectrum(J+L), negate(direct), negate(trace()))
        N = 93-l-r
        record(bridge, OR(N > U, negate(fit(l,l+N-P,N,pos(minimum(b,d)-r+f),K-b-d))))
    return paper


def read_statement(st, tr):
    # Reject unexpected fields in the two structures. This reader targets
    # the current layout, including the indentation of the disjunctions.
    profile = st.split("structure Profile where\n")[1].split("\n\n")[0]
    fields = [re.fullmatch(r"  (\w+) : ℝ", line)[1] for line in profile.splitlines()]
    mapping = {int(i): n for i, n in re.findall(r"^  \| (\d+) => (.*)$", tr, re.M)}
    assert mapping.pop(0) == "1"
    assert set(mapping) == set(range(1, 68)) and len(set(mapping.values())) == 67
    assert [p[2:] for p in mapping.values() if p.startswith("p.")] == fields
    assert len(fields) == len(set(fields)) == 34
    env = {p: variable(i) for i, p in mapping.items()}

    minimum_pattern = r"^noncomputable def m(\d+) \(p : Profile\) : ℝ := (.*)$"
    trees = {int(i): parse(v) for i, v in re.findall(minimum_pattern, st, re.M)}
    assert {f"m{j} p" for j in trees} == set(env) - {"p." + v for v in fields}
    assert len(trees) == 33
    body, requirements = st.split("structure Requirements (p : Profile) : Prop where\n")
    aux_pattern = r"def aux(\d+) \(p : Profile\) : Prop :=\n(.*?)\n\n"
    defs = {int(i): v.strip() for i, v in re.findall(aux_pattern, body, re.S)}
    assert len(defs) == 18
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
    assert len(rows) == 480
    from math import gcd
    for r in rows.values():
        assert gcd(*(a for _, a in r)) == 1
    for i, r in rows.items():
        assert len(dict(r)) == len(r) and all(0 <= j <= 67 and c != 0 for j, c in r)
        assert f"def a{i} (x : Point) : Prop := x.test r{i}\n" in at
    ids = {nonnegative(Expr(dict(r))): i for i, r in rows.items()}
    assert len(ids) == len(rows)
    for t, i in list(ids.items()):
        ids[negate(t)] = -i

    pattern = r"^def a(\d+) \(x : Point\) : Prop := (?!x\.test)(.*)$"
    dmap = {int(i): clause(v) for i, v in re.findall(pattern, at, re.M)}
    assert set(dmap).isdisjoint(rows) and set(dmap) | set(rows) == set(range(2, 500))
    assert dmap == {i: tuple(disjuncts(v, env, {}, ids)) for i, v in defs.items()}
    clauses = theorem_clauses(cl)
    assert set(clauses) == set(range(1, 361))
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
    assert set(coeffs) == set(range(361, 1519)) and set(steps) == set(range(1519, 1988))
    assert len(proofs) == len(coeffs) + len(steps)
    strict_zero = slack = 0
    for i, block in enumerate(arth.split("\ntheorem c")[1:], 361):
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
        assert proofs[i-361].split() == ["F", *map(str, vals)], i
        clauses[i] = tuple(literals)
    print(f"Replayed {len(coeffs)} combinations, {slack} with slack "
          f"and {strict_zero} with zero sum and a strict term.")

    hints_count = 0
    for i, block in enumerate(prop.split("\ntheorem c")[1:], 1519):
        assert i == int(block.split(" ")[0])
        block = block.split("\ntheorem impossible")[0]
        hints = list(map(int, re.findall(r"\bc(\d+) x\b", block)))
        conclusion = steps[i]
        assert proofs[i-361].split() == ["R", *map(str, conclusion), "0", *map(str, hints)], i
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
    assert len(clauses) == 1987 and clauses[1987] == ()
    print(f"Replayed {len(steps)} propagations with {hints_count} hints through empty c1987.")


def check_python(root, mapping, rows, dmap, clauses):
    # Import the original system only after the independent replay.
    sys.path.insert(0, str(root))
    import conditions

    orig = conditions.conditions()
    assert len(orig.variables) == 67
    for i, name in enumerate(orig.variables, 1):
        assert mapping[i] == (f"m{i} p" if name.startswith("_") else "p." + name)
    assert orig.rows == rows and {v: k for k, v in orig.definitions.items()} == dmap
    assert orig.clauses == [clauses[i] for i in range(1, 361)]
    print("Matched conditions.py on 67 coordinates, 480 arithmetic rows, "
          "18 definitions and 360 clauses.")


def locations(parser):
    parser.add_argument("--seven", type=Path, default=Path(__file__).resolve().parent,
                        help="directory with lean_check.py and Statement.lean")
    parser.add_argument("--library", type=Path,
                        help="shared Lean implementation (default: ../lean beside seven)")
    parser.add_argument("--exported", type=Path,
                        help="already exported source directory; omit for a fresh export")


@contextmanager
def source_dir(root, library, exported=None):
    if exported:
        yield exported.resolve()
        return
    with TemporaryDirectory(prefix="seven-source-audit-") as tmp:
        target = Path(tmp) / "sources"
        subprocess.run(
            [sys.executable, "-IB", "-X", "utf8", str(root / "lean_check.py"),
             "--library", str(library), "--check-source", "--export", str(target)],
            check=True,
        )
        yield target


def check_links(texts, requirements):
    """Check statement shape and connections. Lean checks the proofs themselves."""
    tr, pr, final = (texts[name] for name in ("Transfer", "Propagation", "Infeasible"))
    refs = list(map(int, re.findall(r"\bh\.req(\d+)\b", tr)))
    assert sorted(requirements) == sorted(refs) and len(requirements) == 155
    parts = {int(i) for i in re.findall(r"^  h(\d+) :", texts["Clauses"], re.M)}
    assigned = {int(i) for i in re.findall(r"^  h(\d+) := Iff\.mpr ", tr, re.M)}
    assert parts == assigned and set(requirements) < parts and len(parts) == 257
    assert ("theorem impossible (x : Point) (h : Constraints x) : False :=\n"
            "  c1987 x h\n") in pr
    assert ("theorem noRealSolution (x : Vars) : ¬ Constraints (realPoint x) :=\n"
            "  impossible (realPoint x)\n") in final
    assert ("theorem noCounterprofile (p : Profile) : ¬ Requirements p :=\n"
            "  fun h => impossible (pt p) (transfer p h)\n") in final
    for name in ("noRealSolution", "noCounterprofile"):
        assert final.count("#print axioms " + name + "\n") == 1
    print("Matched all 155 requirement references and both final theorem texts.")


def check_export(root, library, directory):
    texts = {f.stem: f.read_text(encoding="utf-8") for f in directory.glob("*.lean")}
    expected = {"AffineCore","Atoms","Clauses","Arithmetic","Propagation",
                "RealBridge","Statement","Transfer","Infeasible"}
    assert set(texts) == expected, set(texts) ^ expected
    for name in ("AffineCore", "RealBridge", "Infeasible"):
        assert texts[name] == (library / (name + ".lean")).read_text(encoding="utf-8")
    assert texts["Statement"] == (root / "Statement.lean").read_text(encoding="utf-8")
    tr = texts["Transfer"]
    mapping, env, trees, defs, req = read_statement(texts["Statement"], tr)
    check_links(texts, req)
    rows, dmap, clauses = check_clauses(texts["Atoms"], texts["Clauses"], tr,
                                       env, trees, defs, req)
    proofs = (root / "certificate.txt").read_text(encoding="ascii").splitlines()
    replay(texts["Arithmetic"], texts["Propagation"], proofs, rows, clauses)
    check_python(root, mapping, rows, dmap, clauses)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    locations(parser)
    args = parser.parse_args()
    root = args.seven.resolve()
    library = (args.library or root.parent / "lean").resolve()
    with source_dir(root, library, args.exported) as directory:
        check_export(root, library, directory)
    print("Source audit complete. No Lean compilation requested.")


if __name__ == "__main__":
    main()
