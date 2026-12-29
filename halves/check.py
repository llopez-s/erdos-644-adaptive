"""Exact local checks for assignments and inequalities in paper.tex.

No dependencies.  Run with python -IB -S check.py.
This checks pair coverage and strict price inequalities from the stated
hypotheses. It does not formalize the construction of the limiting edges.
"""
from math import gcd
import re
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_rows():
    lines = Path(__file__).with_name("paper.tex").read_text(encoding="utf-8-sig")
    section = lines.split(r"\section{A lower bound on the contact", 1)[1]
    rows = []
    for line in section.splitlines():
        if line.startswith(" &BGH&"):
            labels = line.strip().rstrip("\\").split("&")[1:]
        if line.startswith(r" \mathrm{"):
            tokens = line.strip().rstrip("\\").split("&")[1:]
            rows.append([[frozenset(mask) for mask in cell.split("/")]
                         for cell in tokens])
    require(labels == "BGH CGH BC GH BG CH BH CG B C".split(), "label order")
    require(len(rows) == 3 and all(len(row) == len(labels) for row in rows),
            "assignment table")
    return labels, rows


def pair_check(labels, choices):
    count = 0
    for i, j in combinations_with_replacement(range(len(labels)), 2):
        if set(labels[i] + labels[j]) != set("BCGH"):
            continue
        for first, second in product(choices[i], choices[j]):
            require(first & second, (labels[i], labels[j], first, second))
            count += 1
    return count


def price_costs(choices, price):
    return [min(sum(price[int(bit)-1] for bit in mask) for mask in cell)
            for cell in choices]


# Expressions are homogeneous tuples except for the last, constant coordinate.
# A stored row denotes sum(row_i * variable_i) >= 0 or > 0.
VARS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
N = len(VARS) + 1


def expr(s):
    out = [0]*N
    tokens = re.findall(r"[+-]?(?:\d+[A-Za-z]?|[A-Za-z])", s)
    require("".join(tokens) == s, ("bad expression", s))
    for raw in tokens:
        sign = -1 if raw.startswith("-") else 1
        val = raw.lstrip("+-")
        if val[-1].isalpha():
            out[VARS.index(val[-1])] += sign * int(val[:-1] or "1")
        else:
            out[-1] += sign * int(val)
    return tuple(out)


def combine(x, a, y, b):
    return tuple(a*i+b*j for i, j in zip(x, y))


def constraint(s):
    l, rel, r = re.split(r"(<=|>=|>|<)", s)
    sign = 1 if rel.startswith(">") else -1
    return combine(expr(l), sign, expr(r), -sign), len(rel) == 1


def feasible(rows):
    # Fourier-Motzkin elimination, retaining open endpoints.
    while True:
        system = {}
        for v, strict in rows:
            d = gcd(*v)
            if not any(v[:-1]):
                if v[-1] < 0 or (v[-1] == 0 and strict):
                    return False
                continue
            key = tuple(x//d for x in v)
            system[key] = system.get(key, False) or strict
        if not system:
            return True

        def score(j):
            left = sum(v[j] > 0 for v in system)
            right = sum(v[j] < 0 for v in system)
            return left*right-left-right, j

        i = min(score(j) for j in range(N-1) if any(v[j] for v in system))[1]
        rows = [(v, t) for v, t in system.items() if not v[i]]
        lower = [(v, t) for v, t in system.items() if v[i] > 0]
        upper = [(v, t) for v, t in system.items() if v[i] < 0]
        for x, tx in lower:
            for y, ty in upper:
                rows.append((combine(x, -y[i], y, x[i]), tx or ty))


def hypotheses(s):
    rows = [constraint(line) for line in s.split()]
    require(feasible(rows), ("unexpected empty case", s))
    return rows


def prove(s, claims):
    rows = hypotheses(s)
    for statement in claims.split():
        v, strict = constraint(statement)
        require(not feasible(rows+[(tuple(-a for a in v), not strict)]),
                ("implication", s, statement))
    return len(claims.split())


def fano():
    lines = [set(line) for line in "ABC C12 C34 A13 A24 B14 B23".split()]
    count = 0
    for bits in product([0, 1], repeat=7):
        group = {c for c, bit in zip("ABC1234", bits) if bit}
        require(any(line <= group or not line & group for line in lines), group)
        count += 1
    options = {"AB": ["12", "34"], "AE": ["14", "23"], "A": ["14", "23"],
               "BE": ["13", "24"], "B": ["13", "24"],
               "E": ["13", "24", "1234"]}
    cases = 0
    for cell, opts in options.items():
        for opt in opts:
            for bits in product([0, 1], repeat=len(opt)):
                hits = {i for i, bit in zip(opt, bits) if bit}
                core = set(cell) | hits
                require(not any(line <= core for line in lines), core)
                if set("12") <= hits or set("34") <= hits:
                    require(cell == "AB" or opt == "1234", core)
                cases += 1
    return count, cases


def prices():
    labels, new = read_rows()
    # Row IV from Moving the intersection, in the same column order.
    iv = [[frozenset(mask) for mask in cell.split("/")] for cell in
          "123 12 1 1 23 2/3 2/13 12/23 1/2 1/2/3".split()]
    pairs = [pair_check(labels, choices) for choices in new+[iv]]
    sizes = list(map(expr, ["a", "b", "2+q", "f", "2+r-a", "c",
                            "t", "1+v-b", "2-r-q-t", "3-q-v-c"]))
    common = ("q>=0 r>=q 20r<7 v>=-1 v<=r+q a>=0 a<=2+r b>=0 "
              "b<=1+v f>=0 t>=0 t<=2-r-q c>=0 c<=3-q-v ")
    # Here r=L in the small-q cases, R=rho and alpha=v+R.
    local = common+("3r>=1 q<=3r-1 v>=-q v<=r-q R>=0 5R<=1 "
                    "2v+R>2q f<=R a<=2+q-v-R a+f+b+c<=4+2r-v "
                    "b+c<3-v-f ")
    # In test B, r may be smaller than L. In C we have r=L.
    b = common+("40q<7 v>=q v>=r-q R>=0 R<1 v+R>q f<=R "
                "a<=2+q-v-R b+c<3-v-R ")
    cases = [
        (local+"a+f+b>=3-q", new[0]),
        (local+"a+f+b<3-q 2c<4+2q-2v-f", new[1]),
        (local+"a+f+b<3-r+q", new[2]),
        (b+"c<2+q-v-R", new[0]),
        (b+"c>=2+q-v-R", new[2]),
        (common+"2q<=r v<q b+c<3-r+q-v a+f<2-r+q-v", iv),
    ]
    rays = sorted({q for pat in [(0, 0, 1), (0, 1, 1), (1, 1, 1), (1, 1, 2)]
                   for q in permutations(pat)})
    count = 0
    for i, (domain, choices) in enumerate(cases):
        rows = hypotheses(domain)
        for price in rays:
            charge = expr(str(-5*sum(price)))
            for v, cost in zip(sizes, price_costs(choices, price), strict=True):
                charge = combine(charge, 1, v, cost)
            require(not feasible(rows+[(charge, False)]), ("price", i, price))
            count += 1
    # In the last use of V, only 111 and 112 can prevent a fit.
    rows = hypotheses(local+"q<=0 a+f+b<3-q")
    for price in rays:
        if price in ((1, 1, 1), (1, 1, 2)):
            continue
        charge = expr(str(-5*sum(price)))
        for v, cost in zip(sizes, price_costs(new[1], price), strict=True):
            charge = combine(charge, 1, v, cost)
        require(not feasible(rows+[(charge, False)]), ("remaining", price))
        count += 1
    return pairs, count


def applications():
    # m, x, y are double sizes. a,b,c are private sizes.
    n = 0
    fano_base = "d>=0 m>2 m+3d<3 x>=2 x+4d<4 y+3d<4 "
    n += prove(fano_base+"y+4d>=4", "d>0 y>d x-2+d>=d y+4d-4<d")
    n += prove(fano_base+"2B<=d B>=0 2B>y+4d-4",
               "3d<1 m+5d+2B<4 m+d-2B<4 x+2d<4 y+2d+2B<4")
    n += prove("m+x+y+d>=8 m+x+y+d<=8 a>=m-2+d a<=m-2+d "
               "b>=x-2+d b<=x-2+d c>=y-2+d c<=y-2+d",
               "2m+b+c>=4+m+d 2m+b+c<=4+m+d 2x+a+c+d>=4+x+2d "
               "2x+a+c+d<=4+x+2d m+x+y+a+b+c+d>=10+2d m+x+y+a+b+c+d<=10+2d")
    # l=L, g=3L-1, h denotes the overlap in Section 4.
    base = "q>=0 p>=q l>=p+q l<=p+q 20l<7 g>=3l-1 g<=3l-1 g>=0 "
    n += prove(base, "20g<1 40q<7 5l+q<2 6q<2 3q<1 30q<7")
    n += prove(base+"r>=p r<=l D>0 5l+D<2", "3+q+2l+D<5-2r-q")
    n += prove(base+"r>=p r<=l u>=p u<=l v<=r+q v>=p h>=l+r h<=l+u",
               "r+v-q<=h h+q-p-u<=2q r-q<=v v<1 u+2q<1 2p<2")
    n += prove(base+"h<=2l w>=3-v 6>=7-l-h+w-3+v s+2q>=7-l-h-3+v "
               "d>=6-q-s-w d<=6-q-s-w v>=p v<=l+q",
               "w<=3-v+g d<=g+q 2+q+3d<3 s+3d<4 w+4d<4 w>2")
    n += prove(base+"q>g", "2l+p<1 1+2l<2-p")
    n += prove(base+"q>g s>=2-p 2f<=3+2l-s", "f<1 2l-2q+f<2")
    n += prove(base+"s+w>=7-4l-q", "s+w>5+l")
    # Small q. R=rho, E=ell, F=f', A=alpha, T=theta.
    low = base+"q<=g v>=-q v<=p T>g 20T<1 R>=0 A>=v+R A<=v+R "
    n += prove(low+"v<0", "p-v>2T-2v")
    for extra in ("v>=0 R>=2T R<=2T", "v<0 R>=2T-2v R<=2T-2v",
                  "R>=p-v R<=p-v v>=0 R<=2T",
                  "q<=0 v<=g R>=T R<=T","q<=0 v>g R<=0"):
        n += prove(low+extra, "2v+R>2q 5R<1")
    n += prove(low+"A<=p 5R<=1",
               "l>2q l<2p p+A<=2l 2p+R<2 p<1 p+A>=0 2l+2q+R<1")
    count = (low+"A<=p 5R<1 2v+R>2q f<=R E<=R M>=2-l "
             "s+f+F>=M+2-2l+A d<=6-q-s-w M+w<=4+2l-A+E ")
    n += prove(count, "w<=3+g-A+E d<=4+2l-A-q-M-w+f+F")
    n += prove(count+"w>=3-v-f", "w>=3-A d<=g-q+R+F")
    n += prove(count+"2M+2w>=10+2q-2v-2p-f M<=2+q-v",
               "R<=2g-4q+2E 2w>=6-2p-R 2d<=2g-6q+R+2F")
    # Invoke Lemma 2 in the positive-q branch.
    pos = low+"A<=p 5R<1 2v+R>2q d>=6-q-s-w d<=6-q-s-w w<=3+g-A q>0 "
    for case in ("v>=0 R<=2T w>=3-A d<=g+q+R", "v<0 R<=2T-2v w>=3-A d<=g+q+R",
                 "R<=2g 2w>=6-2p-R d<=2g"):
        n += prove(pos+case, "10d<3 2+q+3d<3 s+4d<4 w+3d<4 s>2")
    zero = low+"q<=0 R<=T A<=p w<=2+2p "
    n += prove(zero, "2p+R<2 2p+2R<1 3p+2R<2")
    n += prove(zero+"w>=3-A", "p-v<=g+R v>g")
    n += prove(zero+"M<=2-v 1+v+M+c-2>=3 M+w>=3-p+c M+w<=4+2l-A+E E<=R",
               "c>=2 M+w>=5-p v+R<=g+E v<=g")
    n += prove(zero+"M+w>=5-p d<=4+2l-A-M-w+f+F f<=R F<=R", "d<=g-v+F d<2T")
    n += prove(zero+"p+2+2v+f+t+2c>=8 t<=6-d-w-a c<=w+a+f-3+p a<=2-v-R f<=R",
               "d<=3p+2v+3f+w+a-6 d<=2g-p+v+2R")
    n += prove(zero+"v<=g", "2g-p+v+2R<0")
    n += prove(zero+"d<2T 2w>=6-2p-R s+w<=6",
               "w>2 w+3d<3 2+4d<4 s+3d<4")
    return n


if __name__ == "__main__":
    print("Fano colorings and contacts", *fano())
    pairs, costs = prices()
    print("Pair cases", *pairs)
    print("Strict prices", costs)
    print("Linear implications", applications())
