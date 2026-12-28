"""Exhaustive incidence checks. The paper supplies the capacity arguments."""

from itertools import product


def check(name, alphabet, forbidden, masks, allowed=lambda p: True):
    """Letters in a type record exactly which anchors contain a point."""
    types = {}
    for bits in product((False, True), repeat=len(alphabet)):
        p = frozenset(a for a, yes in zip(alphabet, bits) if yes)
        if not allowed(p) or any(set(f) <= p for f in forbidden):
            continue
        if p == set(alphabet):
            raise ValueError(f"{name} permits a single transversal")
        choices = masks(p)
        if isinstance(choices, str):
            choices = choices.split('/')
        types[p] = [set(c) for c in choices]
        if not types[p]:
            raise ValueError(f"{name} has no mask for {p}")
    count = 0
    for p, q in product(types, repeat=2):
        if p | q != set(alphabet):
            continue
        for a, b in product(types[p], types[q]):
            count += 1
            if not (a & b):
                raise ValueError(f"{name} misses {p}, {q} for masks {a}, {b}")
    if not count:
        raise ValueError(f"{name} has no tests")
    return count


def triple(p, balanced):
    edges = "ABC"
    if not p:
        return ""
    if len(p) == 1:
        i = edges.index(next(iter(p)))
        return ("13/24", "14/23", "12/34")[i] if balanced else str(i+1)
    i = edges.index(next(iter(set(edges)-p)))
    return ("12/34", "13/24", "14/23")[i] if balanced else f"{i+1}4/123"


def fourth(p, row):
    # W misses the doubles AC and AB. The double BC is opposite A.
    key = ''.join(c for c in "ABC" if c in p)
    classified = {
        ("BC", True): 0, ("AC", False): 1, ("AB", False): 2,
        ("A", True): 3, ("A", False): 4, ("B", True): 5,
        ("C", True): 6, ("BC", False): 7
    }
    i = classified.get((key, "W" in p))
    return "" if i is None else row.split()[i]


def pivot(p):
    if 'B' in p and 'E' in p:
        return "1/23"
    if 'B' in p:
        return "12" if 'A' in p else "12/3"
    if 'E' in p:
        if 'A' in p:
            return "13" if 'W' in p else "13/23"
        return "1/2"
    return "12/13" if {'A', 'W'} <= p else ""


def adaptive(p):
    b, e, a, h = (c in p for c in "BEAH")
    if b and not a and not e and not h:
        return "1/2"
    first = (b and h) or (e and a)
    second = (b and a) or (e and h) or (a and "W" in p and not b and not e)
    return ("1" if first else "") + ("2" if second else "")


def replies(p, kind):
    b, c, e, f = (a in p for a in "BCEF")
    X, Y, Z = b and e, b and c, c and e
    D, U, V = b and not (c or e), c and not (b or e), e and not (b or c)
    if kind in (1, 2):
        g = "G" in p
        if D and f:
            return "1/2" if kind == 1 else "2"
        one = X or U or (Z and (f or (g and kind == 1)))
        two = Y or (V and g and f) or (Z and g) or (kind == 2 and b and f)
        return ("1" if one else "") + ("2" if two else "")
    if kind == 3:
        if Y or (V and f):
            return "1"
        if X:
            return "123" if f else "3"
        if Z:
            return "123" if f else "2"
        return "2" if D else "3" if U else ""
    if Y:
        return "12/13"
    if X:
        return "23" if f else "3"
    if Z:
        return "123" if f else "2"
    if V and f:
        return "1"
    if D:
        return "2" if f else "1/2/3"
    return "3" if U else ""


def comparison(p, variant):
    b, c, e, g, w = (a in p for a in "BCEGW")
    X, Y, Z = b and e, b and c, c and e
    D, V = b and not (c or e), e and not (b or c)
    if D and w:
        return "1/2" if variant == 1 else "1"
    if V and g:
        return "1/2" if variant == 2 and not w else "1"
    if Y:
        return "12" if w else "1"
    if Z and g:
        return "12" if variant == 1 else "1"
    return "2" if (X and g) or (Z and w) else ""


def fifth_reply(p):
    # Section 6, (C4). In particular H can intersect B and E simultaneously.
    b, c, e, w, h = (a in p for a in "BCEWH")
    if b and c and not w and not h:
        return "1/2"
    if b and not c and not e and w and not h:
        return "1/2"
    first = (b and c and w) or (e and h)
    second = (c and e) or (e and not b and not c and w) or (b and h)
    return ("1" if first else "") + ("2" if second else "")


def cost_table():
    # Weight rays for the static pivot. Return the coefficients of class masses.
    regions = "1/23 12 13 13/23 12/3 1/2 12/13".split()
    weights = [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1), (0,1,1),
               (1,1,1), (2,1,1), (1,2,1), (1,1,2)]
    for w in weights:
        yield w, tuple(min(sum(w[int(i)-1] for i in mask) for mask in reg.split('/'))
                       for reg in regions)


def bands(p):
    # Three blocks for the repeated query at BE.
    b, e, r, w = (j in p for j in "BERW")
    if (b or e) and not (b and e) and not (r or w):
        return "1/2/3"
    return (("1" if (b and e) or (r and w) else "") +
            ("2" if (b and r) or (e and w) else "") +
            ("3" if (e and r) or (b and w) else ""))



def fourth_trace(p):
    # Alphabet order B, E, W. A mark records membership in R.
    key = ''.join(c for c in "BEW" if c in p)
    if "R" in p:
        return {"BE": "123", "EW": "123", "W": "1", "E": "23"}.get(key, "")
    return {"BE": "1", "BW": "2/3", "EW": "1/23",
            "W": "1/2/3", "B": "1/2/3"}.get(key, "")


def verify_trace_prices():
    # The claimed expressions are linear, so test all eight basis vectors.
    count = 0
    for i in range(8):
        K, l, b, d, h, s, J, L = [int(j == i) for j in range(8)]
        masses = {
            "BER": h, "BE": l - h, "BW": b, "EWR": J, "EW": d - J,
            "WR": L, "W": K - b - d - L,
            "ER": s - h - J, "E": K - l - d - s + h + J, "B": K - l - b
        }
        costs = {
            "001": s, "010": s, "100": l + J + L,
            "110": l + d + s + L, "101": l + d + s + L,
            "011": 2*s + b, "111": 2*K - b + 2*s,
            "112": 2*K - b + 3*s, "121": 2*K - b + 3*s,
            "211": 2*K + l + d - b + 2*s + L,
        }
        for ray, target in costs.items():
            total = 0
            for key, mass in masses.items():
                price = min(sum(int(ray[int(t)-1]) for t in m)
                            for m in fourth_trace(set(key)).split('/'))
                total += mass * price
            if total != target:
                raise ValueError(f"Trace assignment, ray {ray}, basis {i}: {total} != {target}")
            count += 1
    print(f"PASS. {count} trace price coefficients.")


def run():
    counts = []
    def test(*args):
        counts.append(check(*args))
    for mode in (True, False):
        test("triple", "ABC", ["ABC"], lambda p: triple(p, mode))
    test("band", "BERW", ["BER", "BEW"], bands)
    for row in [
        "123 1 2 3 1/2/3 1 2 3",
        "12 13 1 2 1/2 1/3 1 2",
        "12 13/23 1 2 1/2 3 1 2",
        "123 2/3 2 1 1/2/3 23 2 1",
        "123 1 2 12/3 1/2/3 1 2 13/23",
        "123 1 2 2/3 1/2/3 1 2 23",
        "123 1 1/2/3 2/3 1/2/3 1 - 23"
    ]:
        forbidden = ["ABC", "ACW", "ABW"]
        if "-" in row:
            forbidden.append("CW")
        test(row, "ABCW", forbidden, lambda p: fourth(p, row))
    test("trace", "BEWR", ["BEW", "BRW"], fourth_trace,
         lambda p: not {"B", "R"} <= p or "E" in p)
    verify_trace_prices()
    test("fifth reply", "BCEWH", ["BCE", "BEW", "CWH"], fifth_reply,
         lambda p: not {"C", "W"} <= p or bool({"B", "E"} & p))
    test("pivot", "BEAW", ["BEA", "BEW"], pivot)
    test("adaptive", "BEAWH", ["BEA", "BEW", "BAH", "AWH"], adaptive)
    for k in (1, 2):
        test("five anchors", "BCEGF", ["BCE", "BCG", "BCF", "BGF", "CEGF"],
             lambda p: replies(p, k), lambda p: not {'B','G'} <= p or 'E' in p)
        # G misses BC and B-private, equivalently G meets B only in BE.
        # W misses BE, C-private and CEG.
        def allowed(p):
            if {"B", "G"} <= p and "E" not in p:
                return False
            if {"C", "W"} <= p and not ({"B", "E"} & p):
                return False
            return True
        test("comparison", "BCEGW", ["BCE", "BCG", "BEW", "CEGW"],
             lambda p: comparison(p, k), allowed)
    for k in (3, 4):
        test("four anchors", "BCEF", ["BCE", "BCF"], lambda p: replies(p, k))
    print(f"PASS. {len(counts)} assignments, {sum(counts)} ordered pair/mask checks.")


if __name__ == "__main__":
    run()
    for weights, costs in cost_table():
        print(weights, costs)
