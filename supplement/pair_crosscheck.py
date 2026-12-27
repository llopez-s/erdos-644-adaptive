"""Independent unordered incidence and price checks for the second paper.

A subset of the edge names specifies a point. Each mask is a bit set of
query blocks. Every pair meeting the input edges must receive intersecting
masks, for every allowed combination of choices.
"""

from itertools import product, combinations
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O so that all checks are active")
num_cases = 0
count = Counter()


def check(name, edges, valid, assignment):
    global num_cases
    num_cases += 1
    allpts = set(edges)
    part = [set(f) for n in range(len(edges) + 1) for f in combinations(edges, n) if valid(set(f))]
    assert allpts not in part
    seen = 0
    for p, q in combinations(part, 2):
        if p | q != allpts:
            continue
        masks = assignment(p)
        masks2 = assignment(q)
        assert masks and masks2, (name, p, q, masks, masks2)
        for a, b in product(masks, masks2):
            assert a & b, (name, p, q, masks, masks2, a, b)
            seen += 1
    assert seen
    count[name] += seen


def restrict(*invalid):
    return lambda p: not any(set(v) <= p for v in invalid)


def tri(p, mode):
    a = p & set("ABC")
    if not a:
        return [0]
    single = len(a) == 1
    index = "ABC".index(next(iter(a if single else set("ABC") - a)))
    if mode == "balanced":
        i = (index + int(single)) % 3
        return [[3, 12], [5, 10], [9, 6]][i]
    if mode == "sum":
        return [1 << index] if single else [8 + (1 << index), 7]
    colors = [1 << index] if not single else [1 << i for i in range(3) if i != index]
    return [7 - c for c in colors] + ([] if "H" in p else colors)


for mode in ("balanced", "sum", "colour"):
    check(mode, "ABC" + ("H" if mode == "colour" else ""), restrict("ABC"), lambda p: tri(p, mode))


# Split a large product as in (D)
def split(p):
    if set("BC") <= p:
        return [3, 5]
    if p & set("ABC") == {"A"}:
        return [1, 6]
    if set("AC") <= p or "B" in p and not p & set("AC"):
        return [2]
    return [4]


check("D", "ABCW", restrict("ABC", "ABW", "ACW", "BCW"), split)
# Generic incidence map for F. Base 1,2,4 are the three queries.
for name, plan in {
    "I": [[7], [1], [2], [4], [1, 2, 4], [1], [2], [4]],
    "II": [[3], [5], [1], [2], [1, 2], [1, 4], [1], [2]],
    "III": [[3], [5, 6], [1], [2], [1, 2], [4], [1], [2]],
    "IV": [[7], [2, 4], [2], [1], [1, 2, 4], [6], [2], [1]],
    "augmented": [[7], [1], [2], [3, 4], [1, 2, 4], [1], [2], [5, 6]],
    "overflow": [[7], [1], [2], [2, 4], [1, 2, 4], [1], [2], [6]],
    "lexmin": [[7], [1], [1, 2, 4], [2, 4], [1, 2, 4], [1], [0], [6]],
}.items():
    loc = ["BCW", "AC", "AB", "AW", "A", "BW", "CW", "BC"]
    rules = {frozenset(k): s for k, s in zip(loc, plan)}
    check(
        name,
        "ABCW",
        restrict("ABC", "ACW", "ABW", *(["CW"] if name == "lexmin" else [])),
        lambda p: rules.get(frozenset(p), [0]),
    )


def band(p):
    if set("BE") <= p:
        return [1]
    if set("RW") <= p:
        return [7 if p & set("BE") else 1]
    if p & set("BE"):
        if not p & set("RW"):
            return [1, 2, 4]
        return [2 if set("BR") <= p or set("EW") <= p else 4]
    return [0]


check("band", "BERW", restrict("BER", "BEW"), band)


def fixed(p):
    b, e, a, w = ("B" in p, "E" in p, "A" in p, "W" in p)
    if b and e:
        return [1, 6]
    if b:
        return [3] if a else [3, 4]
    if e and a:
        return [5] if w else [5, 6]
    if e:
        return [1, 2]
    return [3, 5] if a and w else [0]


check("static", "BEAW", restrict("BEA", "BEW"), fixed)


def adaptive(p):
    c1 = set("BH") <= p or set("EA") <= p
    c2 = set("BA") <= p or set("EH") <= p or (set("AW") <= p and not p & set("BE"))
    if "B" in p and not p & set("EAH"):
        return [1, 2]
    return [int(c1) + 2 * int(c2)]


check("adaptive", "BEAWH", restrict("BEA", "BEW", "BAH", "AWH"), adaptive)


def order(p):
    b = p & set("BCE")
    return ["X", "Y", "Z", "D", "U", "V", "?"][
        ["BE", "BC", "CE", "B", "C", "E", ""].index("".join(i for i in "BCE" if i in b))
    ]


# R1, R2 use the fact that B meets G only on X and that G/F traces on B and Z are disjoint.
def reg(p):
    q = order(p)
    g = "G" in p
    f = "F" in p
    if mode in [1, 2]:
        if q == "D" and f:
            return [1, 2] if mode == 1 else [2]
        c1 = q in "XU" or q == "Z" and (f or g and mode == 1)
        c2 = q == "Y" or q == "V" and f and g or q == "Z" and g or mode == 2 and f and "B" in p
        return [int(c1) + 2 * int(c2)]
    if mode == 3:
        c1 = q == "Y" or q in "XZV" and f
        c2 = q in "ZD" or q == "X" and f
        c3 = q in "XU" or q == "Z" and f
        return [int(c1) + 2 * int(c2) + 4 * int(c3)]
    if q == "Y":
        return [3, 5]
    if q == "D" and not f:
        return [1, 2, 4]
    c1 = q in "VZ" and f
    c2 = q == "Z" or q in "DX" and f
    c3 = q in "XU" or q == "Z" and f
    return [int(c1) + 2 * int(c2) + 4 * int(c3)]


for mode in [1, 2]:
    check(
        "R" + str(mode),
        "BCEGF",
        lambda p: (
            restrict("BCE", "BCF", "CEGF", "BGF")(p) and not ("G" in p and order(p) in ("D", "Y"))
        ),
        reg,
    )
for mode in [3, 4]:
    check("R" + str(mode), "BCEF", restrict("BCE", "BCF"), reg)


def comp(p):
    q = order(p)
    r = "R" in p
    w = "W" in p
    if mode == 1 and q == "D" and w:
        return [1, 2]
    if mode == 2 and q == "V" and r and not w:
        return [1, 2]
    c1 = q == "Y" or q in "VZ" and r or q == "D" and w
    c2 = q in "YZ" and w or q == "X" and r or mode == 1 and q == "Z" and r
    return [int(c1) + 2 * int(c2)]


for mode in [0, 1, 2]:
    check(
        ["C1 first fit", "C1 duplicate", "C2"][mode],
        "BCERW",
        lambda p: (
            restrict("BCE", "BEW", "CERW")(p)
            and not ("R" in p and order(p) in ("D", "Y") or "W" in p and order(p) == "U")
        ),
        comp,
    )
print("Independent unordered pair checks", num_cases, sum(count.values()), dict(count))
# Verify all ten dual coefficients by evaluating the six basis vectors for (constant,p,m,n,nu,delta).
for t in range(6):
    p, m, n, v, d = [int(i == t) for i in range(1, 6)]
    K = 413 * int(t == 0)
    Q = 279 * int(t == 0)
    T = 346 * int(t == 0)
    P = 212 * int(t == 0)
    expected = {
        "001": n - T,
        "010": m - T,
        "100": m + v + d - T,
        "011": n - p + d - Q,
        "101": n + v + d - Q,
        "110": 2 * m + d - Q,
        "111": m + n + 2 * d - p - P,
        "112": 2 * n + 2 * d - 2 * p - 145 * int(t == 0),
        "121": 2 * m + n + 2 * d - p - 2 * Q,
        "211": 2 * m + n + v + 3 * d - 2 * Q,
    }
    types = {"BE": p, "BA": m, "EAW": v, "EA": n - v, "B": K - p - m, "E": K - p - n, "AW": d}
    for ray, val in expected.items():
        w = list(map(int, ray))
        load = -T * sum(w)
        for anchor, size in types.items():
            load += size * min(
                sum(w[i] for i in range(3) if mask & (1 << i)) for mask in fixed(set(anchor))
            )
        assert load == val, (ray, t, val, load)
print("All 10 price vectors agree coefficient by coefficient.")
