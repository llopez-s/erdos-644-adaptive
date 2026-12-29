"""Exact local checks for the three assignments used for (B) and (C) in paper.tex.

Uses ../weighted/paper.tex and the standard library. Run with python -IB -S check.py.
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
    base = Path(__file__).resolve().parent
    weighted = (base.parent / "weighted" / "paper.tex").read_text(encoding="utf-8-sig")
    section = weighted.split(r"\section{Four assignments}", 1)[1]
    here = (base / "paper.tex").read_text(encoding="utf-8-sig").replace("BGH&CGH&BC&GH&BG&CH&BH&CG", "BEH&CEH&BC&EH&BE&CH&BH&CE")
    section += "\n" + here.split("further row,", 1)[1]
    rows = []
    for line in section.splitlines():
        if line.startswith(" &BEH&"):
            labels = line.strip().rstrip("\\").split("&")[1:]
        if line.startswith((r" \mathrm{II}", r" \mathrm{III}", r" \mathrm{IV}")):
            tokens = line.strip().rstrip("\\").split("&")[1:]
            rows.append([[frozenset(mask) for mask in cell.split("/")]
                         for cell in tokens])
    require(labels == "BEH CEH BC EH BE CH BH CE B C".split(), "label order")
    require(len(rows) == 3 and all(len(row) == len(labels) for row in rows),
            "assignment table")
    return labels, rows


def pair_check(labels, choices):
    count = 0
    for i, j in combinations_with_replacement(range(len(labels)), 2):
        if set(labels[i] + labels[j]) != set("BCEH"):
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
VARS = "pquabftcrvghAJFRELDswxGy"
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


BASE = "q>0 p>=q L>=p+q L<=p+q 3L<1 "
REF = BASE + "p<=r r<=L v>=-1 v<=r+q "


def prices(assignments):
    sizes = list(map(expr, ["a", "b", "2+q", "f", "2+r-a", "c",
                            "t", "1+v-b", "2-r-q-t", "3-q-v-c"]))
    common = REF + ("a>=0 a<=2+r b>=0 b<=1+v f>=0 t>=0 "
                    "t<=2-r-q c>=0 c<=3-q-v ")
    second = common + ("v>=q v>=r-q R>=0 R<1 v+R>q f<=R "
                       "a<=2+q-v-R b+c<3-v-R ")
    third = common + "r>=L v<q b+c<3-L+q-v a+f<2-L+q-v "
    cases = [second+"c<2+q-v-R", second+"c>=2+q-v-R", third]
    rays = sorted({q for pat in [(0, 0, 1), (0, 1, 1), (1, 1, 1), (1, 1, 2)]
                   for q in permutations(pat)})
    count = 0
    for i, (domain, choices) in enumerate(zip(cases, assignments, strict=True)):
        rows = hypotheses(domain)
        for price in rays:
            charge = expr(str(-5*sum(price)))
            for v, cost in zip(sizes, price_costs(choices, price), strict=True):
                charge = combine(charge, 1, v, cost)
            require(not feasible(rows+[(charge, False)]), ("price", i, price))
            count += 1
    return count


def bounds():
    n = prove(BASE, "p>0 p<L 2q<=L 5L+q<2 2L+p<1")
    reply = REF + ("D>0 5L+D<2 A>=0 A<=2+L J>=0 J<3-r "
                   "h>=0 h<=2L+D F>=0 F<=3-r-v A+J+F<=6 ")
    n += prove(reply+"h+F<3-q", "1+v+A<5 2+r+A+h+F<9")
    n += prove(reply+"h+F>=3-q", "A+J<5-2r-q A+J<5-q")
    small = reply+"A+J<5-2r-q J>=2 A<=J+q-1 "
    n += prove(small, "A<2-r A+F<=4 1+v+A<5")
    n += prove(small+"v>q-r", "2+q+F<5")
    n += prove(small+"v<=q-r", "3+q+v+A<5 5+2q+v+A+F<10 4+r+q+A+F<9")
    n += prove(REF+"x>0 x<p-v x<L-r",
               "L+r-x>0 L+r-x<2+r 3-L+x<3-r 3-L+x<3-q-v")
    n += prove(BASE+"u>=p u<=L",
               "L+u<2+p 3-q-u<3-p 2+q+1+u<5 L+u<=2L")
    change = REF+"p<=u u<=L r<=u h>=L+r h<=L+u "
    high = change+"v>=p R>=0 R<q 3L+R<1 "
    n += prove(high+"v>q R<=0", "r+v-q+R<=h")
    n += prove(high+"v<=q R>0", "r+v-q+R<=h")
    n += prove(high, "v>=q v>=r-q r+v-q+R>0 3-r-v>R "
               "2+r-r-v+q-R<=2+q-v-R v+R<1 2r-2q+R<2 "
               "R+h+q-p-u<=R+2q u+R+2q<1 2p-2q+R+2q<2 "
               "3-v-R+2-p+2-r-h+r+v-q+R-R>6")
    n += prove(REF+"r>=L v<p D>0 x>0 x<q x<D",
               "2+p-2+L+q<=2L 2+p+x<2+L 2L+x<2L+D "
               "3-L-x<3-r 3-L-x<3-q-v 2+q+1+v<5")
    n += prove(BASE, "2p<2L 2+q+3-p-L+2p<=5 L>q L>=p-q "
               "2+q-L<=2-p 2-p>=2-L")
    end = REF+"r>=L v<p s>=2-p w>=3-L f>=0 f<=6-s-w f<=L+q-v "
    n += prove(end+"w<3-L+q-v", "v<q")
    n += prove(end+"w<3-L+q-v s>=2-L-q+2-L+q-v-f", "s+w>5+L")
    n += prove(end+"w>=3-L+q-v", "f<1 v+f<1 2L-2q+f<2")
    n += prove(end+"w>=3-L+q-v s>=2-L-q+2-L-f", "s+w>5+L")
    n += prove(BASE+"s>=2-p w>=3-L s+w>5+L f>=0 f<=6-s-w",
               "s>=2-L f+L<1 f+2p-2q<2 s-2+L+f<2-p")
    return n


def main():
    labels, rows = read_rows()
    print("Pair choices", [pair_check(labels, choices) for choices in rows])
    print("Strict prices", prices(rows))
    print("Auxiliary linear implications", bounds())


if __name__ == "__main__":
    main()
