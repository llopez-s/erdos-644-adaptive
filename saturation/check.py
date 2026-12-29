"""Local checks for A strict bound on the union of three edges.

Uses only the Python standard library. The document gives the proofs
of the limiting arguments, the flow step and the cited inputs.
"""

from itertools import combinations, combinations_with_replacement, product
from math import gcd
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pair_check(choices, edges):
    count = 0
    for (first, s), (second, t) in combinations_with_replacement(choices, 2):
        if first | second == edges:
            require(s & t, (first, s, second, t))
            count += 1
    return count


def cover_tests():
    base, four, last = [], [], []
    labels = frozenset("ABE")
    masks = [["12", "34"], ["13", "24"], ["14", "23"]]
    blocks = frozenset("123")
    for i, b in enumerate("EBA"):
        q = frozenset(b)
        p = labels - q
        for opt in masks[i]:
            base.append((p, set(opt)))
        for opt in masks[(i+1) % 3]:
            base.append((q, set(opt)))
        special = str(i+1)
        for hit in [False, True]:
            edge = frozenset("R" if hit else "")
            four.append((p | edge, blocks - {special} if hit else {special}))
            for j in blocks - {special}:
                four.append((q | edge, {j, special} if hit else {j}))
    # R alone cannot complete any of the other points to four labels.
    four.append((frozenset("R"), set()))
    for r in range(1, 5):
        for v in combinations("AERH", r):
            point = frozenset(v)
            if set("AE") <= point and len(point) > 2:
                continue
            if len(point) == 1 and point <= set("AE"):
                last.extend((point, {i}) for i in "123")
            else:
                opts = {str(i) for i, pairs in enumerate(
                        [("AE", "RH"), ("AR", "EH"), ("ER", "AH")], 1)
                        if any(set(z) <= point for z in pairs)}
                last.append((point, opts))
    return (pair_check(base, labels), pair_check(four, labels | {"R"}),
            pair_check(last, frozenset("AERH")))


def fano():
    lines = [set(line) for line in "ABC C12 C34 A13 A24 B14 B23".split()]
    count = 0
    for bits in product([0, 1], repeat=7):
        group = {c for c, bit in zip("ABC1234", bits) if bit}
        require(any(line <= group or not line & group for line in lines), group)
        count += 1
    options = {"AB": ["12", "34"], "AE": ["14", "23"], "A": ["14", "23"],
               "BE": ["13", "24"], "B": ["13", "24"],
               "E": ["13", "14", "23", "24", "134", "234"]}
    cases = 0
    for cell, opts in options.items():
        for opt in opts:
            for bits in product([0, 1], repeat=len(opt)):
                hits = {i for i, bit in zip(opt, bits) if bit}
                core = set(cell) | hits
                require(not any(line <= core for line in lines), core)
                require(not set("E12") <= core, core)
                if set("12") <= hits:
                    require(cell == "AB", core)
                if set("34") <= hits:
                    require(cell == "AB" or len(opt) == 3, core)
                cases += 1
    return count, cases


# Expressions are homogeneous tuples except for the last, constant coordinate.
# A stored row denotes sum(row_i * variable_i) >= 0 or > 0.
VARS = "abcdefghijklmnopqrstuvwxyzABCEFGHJKMPRSTXYZ"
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


def identities():
    # Clear denominators before comparing coefficients.
    count = 0

    def equal(left, right):
        nonlocal count
        require(expr(left) == expr(right), (left, right))
        count += 1

    # p_1 = p, p_2 = x, p_3 = 8 - d - p - x. Private parts are
    # q_1 = p-2+d, q_2 = x-2+d, q_3 = 6-p-x.
    equal("p-2+d+x-2+d+6-p-x", "2+2d")
    # a,b,c for double contacts and e,f,g for private contacts.
    equal("5-p-a-b-c+2a-e", "5-p-a-b-c-e-f-g+2a+f+g")
    equal("5-x-a-b-c+2b-f+5-8+d+p+x-a-b-c+2c-g-p+2-d",
          "4-2a-f-g")
    equal("15-8+d-3a-3b-3c+2a+2b+2c-e-f-g-2-2d", "5-d-a-b-c-e-f-g")
    # Twice the outside target, total target and contact weights.
    equal("p+d+x-2+d+6-p-x", "4+2d")
    equal("p+d+x+8-d-p-x+p-2+d+x-2+d+6-p-x", "10+2d")
    equal("p-d+x+8-d-p-x+p-2+d+2d+x-2+d+6-p-x", "10+2d")
    equal("2p+2d+x-2+d+6-p-x", "4+p+3d")
    equal("2p-2d+x-2+d+6-p-x", "4+p-d")
    equal("2x+p-2+d+6-p-x", "4+x+d")
    equal("2x+p-2+d+2d+6-p-x", "4+x+3d")
    equal("5-p-2d-1-d", "4-p-3d")
    equal("12+p+d-8d+8-2p-6d", "20-p-13d")
    # First and second prescriptions in Section 4 with t = theta.
    equal("2+d+5t+1+u+v-5t+2-u-v", "5+d")
    equal("2+d+8t+2+v+1-v-8t", "5+d")
    equal("2-m+1+u+v-5t+2-u-v", "5-5t-m")
    equal("2+2u+2v-10t+2-u-v", "4+u+v-10t")
    equal("4-2m-4+c+5t+m", "c+5t-m")
    equal("2-u-v-2-u+5t+m", "5t+m-2u-v")
    equal("4+u+v-10t-2-v+5t+m", "2+u-5t+m")
    equal("1+u+v-5t+1-v-8t", "2+u-13t")
    # A and E singleton regions, plus three initial block sizes.
    equal("6-x-w-h+a+6-x-j-s+b+x+a+b+f+w+s+j+h", "12-x+2a+2b+f")
    equal("1-v-8t+1-u-8t", "2-u-v-16t")
    return count


def implications():
    common = "d>=0 11d<1 p<4-3d 3p>=8-d x<=3"
    count = prove(common, "p>2+d p>d 4+p+3d<8 4+p+3d>2p+6d "
                          "4+x+d<8 4+x+d>2x+6d 2+4d<3")
    count += prove(common+" p<=3", "4+p-d<8 4+p-d>2p+6d "
                                     "4+x+3d<8 4+x+3d>2x+6d")
    count += prove(common+" p<=3 2h<=13d+p-4", "2-22h>=13-143d")
    count += prove("33d<1 h<=3d", "11h<1")
    count += prove("d>=0 z>p+3d k>0 k<z-p-3d "
                   "Z>=z-4d-2k", "Z>p-d-k")
    # c=d+u+v, t=theta. m is a small positive mu.
    base = "d>=0 d<t 143t<1 u+v<=2d u>=-d v>=-d c>=d+u+v c<=d+u+v"
    count += prove(base, "c>=-d c<=3d u<=c v<=c 2u+v<=5d "
                         "2+d+8t<4-c 1+u+v-5t>0 1+u+v-5t<2+v "
                         "1-v-8t>0 1-v-8t<2-u-v 2-u-v-16t>0 "
                         "36t<1 24t<1")
    count += prove(base+" m>0 m<t", "5-5t-m<5-d 4-2m<4 2-u-v<4 "
                   "4+u+v-10t<4 c+5t-m>0 5t+m-2u-v>0 2+u-5t+m>0")
    count += prove("t>0 143t<1 h<=2+9t s<2 x<=2+3t",
                   "3x<8 3h<8 3s<8 3x+3h<13 3x+3s<13 3h+3s<13")
    for test, val, pos in [("u>=0", "u", "2u"), ("u<=0", "-u", "0")]:
        ab = " "+test+" j>="+val+" j<="+val
        case = base + ab
        lhs = "2+u+h+s-5<="+pos
        count += prove(case+" h>=2 "+lhs+"+2h-4+2s-4", "h+s>=5-j")
        count += prove(case+" h<2 "+lhs+"+2s-4", "h<=s-1+j")
        count += prove(case+" s<=3-8t h<=s-1+j", "h+2+d+5t-4+c<=4t")
        count += prove(case+" a<=4t b<=2+u-13t f<=1+j",
                       "2+u+a+b+f<5 12-2-u+2a+2b+f<15")
        count += prove(case+" h+s>=5-j h<=2+d+8t", "s>3-12t")
        for bound in ["v", "-v"]:
            count += prove(case+" k<="+bound, "j+k<=4d j+k+d+8t<13t")
    count += prove("t>0 d<t h<2 s<=3-8t w<=2+d+5t j<=3-5t", "w+s<5 j+h<5")
    return count


if __name__ == "__main__":
    print("Pair cases", *cover_tests())
    print("Fano colorings and allowed contacts", *fano())
    print("Linear identities", identities())
    print("Linear implications", implications())
