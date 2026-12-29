"""Exact local checks for the four assignments in paper.tex.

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
    section = lines.split(r"\section{Four assignments}", 1)[1]
    rows = []
    for line in section.splitlines():
        if line.startswith(" &BEH&"):
            labels = line.strip().rstrip("\\").split("&")[1:]
        if line.startswith(r" \mathrm{"):
            tokens = line.strip().rstrip("\\").split("&")[1:]
            rows.append([[frozenset(mask) for mask in cell.split("/")]
                         for cell in tokens])
    require(labels == "BEH CEH BC EH BE CH BH CE B C".split(), "label order")
    require(len(rows) == 4 and all(len(row) == len(labels) for row in rows),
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
VARS = "pquabftcrvghAJFRE"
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


def prices(assignments):
    sizes = list(map(expr, ["a", "b", "2+q", "f", "2+p-a", "c",
                            "t", "1+u-b", "2-p-q-t", "3-q-u-c"]))
    common = ("q>=0 p>=q p<1 u>=-1 u<1 a>=0 a<=2+p b>=0 b<=1+u "
              "f>=0 t>=0 t<=2-p-q c>=0 c<=3-q-u ")
    first = common+"u+f<1 2p-2q+f<2 a+f<2-p "
    second = common+("p<=u R>0 R<1 f<=R a<=2+q-u-R b+c<3-u-R ")
    cases = [first+"p-q+f>=1", first+"p-q+f<1",
             second+"c<2+q-u-R", second+"c>=2+q-u-R"]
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
    base = "q>0 p>=q 3p+4q<1 u>=-1 u<=p+q "
    n = prove(base, "p<1 3p<1 2p+2q<1 3u+q<1")
    reply = (base+"A>=0 A<=2+p+q J>=0 J<3-p h>=0 h<=2p+2q F>=0 "
                  "F<=3-p-u A+J+F<=6 ")
    n += prove(reply+"h+F<3-q", "1+u+A<5 2+p+A+h+F<9")
    n += prove(reply+"h+F>=3-q", "A+J<4-p")
    small = reply+"A+J<4-p J>=2 "
    n += prove(small, "A<2-p 1+u+A<5")
    n += prove(small+"u>q-p", "2+q+F<5")
    n += prove(small+"u<=q-p", "3+q+u+A<5 5+2q+u+A+F<10 4+p+q+A+F<9")
    n += prove(base+"R>0 R<p-u R<q",
               "2p+q-R>0 2p+q-R<=2+p 3-p-q+R<3-p 3-p-q+R<=3-q-u")
    domain = base+"u>=p R>0 R<q 3u+q+2R<1 "
    n += prove(domain, "u+R<1 2p-2q+R<2 R<3-p-u p+u-q+R>0 "
               "p+u-q+R<2+p 2-p-R>2-q-u 2-q-u>0 3-q-u<3-p p+q+u<=2p+2q")
    # r, v parametrize the new x and z. E is |V intersect E'|.
    change = (domain+"p<=r r<=u v>=-1 v<=r+q h>=0 h<=p+q+u "
              "E>=3-q-h E>=0 g>=0 g<=R+3-r-v-E g<=6-2+q+u-3+u+R ")
    n += prove(change, "v+g<1 3r<2 r+q<1")
    for conditions in ("r<=2q", "r>2q v>=-q"):
        n += prove(change+conditions, "2r-2q+g<2")
    n += prove(domain+"p<=r r<=u", "3-u-R>2+u+q+r")
    return n


def main():
    labels, rows = read_rows()
    print("Pair choices", [pair_check(labels, choices) for choices in rows])
    print("Strict prices", prices(rows))
    print("Auxiliary linear implications", bounds())


if __name__ == "__main__":
    main()
