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
    # Section 5, (C4). In particular H can intersect B and E simultaneously.
    b, c, e, w, h = (a in p for a in "BCEWH")
    if b and c and not w and not h:
        return "1/2"
    if b and not c and not e and w and not h:
        return "1/2"
    first = (b and c and w) or (e and h)
    second = (c and e) or (e and not b and not c and w) or (b and h)
    return ("1" if first else "") + ("2" if second else "")


def bands(p):
    # Three blocks for the repeated query at BE.
    b, e, r, w = (j in p for j in "BERW")
    if (b or e) and not (b and e) and not (r or w):
        return "1/2/3"
    return (("1" if (b and e) or (r and w) else "") +
            ("2" if (b and r) or (e and w) else "") +
            ("3" if (e and r) or (b and w) else ""))


def cew(p, row):
    # Alphabet BCEW. W avoids BE and the private part of C.
    key = ''.join(c for c in "BCE" if c in p)
    w = "W" in p
    if row == 3:
        return {"BE": "1/23", "CE": "12", "BC": "13" if w else "13/23",
                "E": "12/3", "B": "1/2"}.get(key, "")
    if row == 5:
        return {"BE": "1", "CE": "12" if w else "2", "BC": "123" if w else "13/23",
                "B": "2", "E": "3"}.get(key, "")
    if row == 6:
        return {"BE": "1/2/3", "CE": "123" if w else "2", "BC": "123" if w else "3",
                "B": "2" if w else "1/2/3", "E": "3" if w else "1/2/3"}.get(key, "")
    raise ValueError(row)


def products(p, split):
    key = ''.join(c for c in "BCRW" if c in p)
    if split:
        return {"BCW": "123", "CR": "1/3", "BW": "13", "BR": "2", "CW": "2",
                "RW": "1", "BC": "1", "R": "1/2/3"}.get(key, "")
    return {"BCW": "123", "CR": "1", "BW": "1", "BR": "2", "CW": "2",
            "RW": "3", "BC": "3", "R": "1/2/3"}.get(key, "")


def first_contact(p):
    # A member of two of B,C,E goes to its double's block.
    # H marks a point, in which case every marked double point gets all blocks.
    t = set("BCE") & p
    if not t:
        return ""
    if len(t) == 1 and "H" not in p:
        return "1/2/3"
    if len(t) == 2:
        if "H" in p:
            return "123"
        t = set("BCE") - t
    return {"B": "1", "C": "2", "E": "3"}[next(iter(t))]


def second_contact(p):
    # CE and BH in block 1. BC and EH in block 2. Split the remaining E.
    first = {"C", "E"} <= p or {"B", "H"} <= p
    second = {"B", "C"} <= p or {"E", "H"} <= p
    if "E" in p and not (first or second):
        return "1/2"
    return ("1" if first else "") + ("2" if second else "")


def colour(p):
    # H marks a point. Only points outside H can also be left unmarked.
    abc = "ABC"
    anchor = set(abc) & p
    if not anchor:
        return ""
    options = []
    for i, a in enumerate(abc, 1):
        if a in anchor:
            continue
        if "H" not in p:
            options.append(str(i))
        options.append("123".replace(str(i), ""))
    return options


def check_prices():
    # Cost minus capacity in C3 is a linear form in these six quantities.
    from itertools import permutations
    count = 0
    for i in range(6):
        K, f, l, r, z, Y = [int(i == t) for t in range(6)]
        T, Q, P, L = (K-j*f for j in range(1, 5))
        masses = {"BE": l, "CE": z, "BCW": Y, "BC": r-Y, "E": K-l-z, "B": K-l-r}
        excess = {
            "001": r-T, "010": z-T, "100": z+Y-T, "011": r-l-Q,
            "101": r+Y-Q, "110": 2*z-Q, "111": z+r-l-P,
            "112": 2*r-2*l-L, "121": 2*z+r-l-2*Q, "211": 2*z+r+Y-2*Q,
        }
        rays = {"".join(perm) for ray in ("001", "011", "111", "112")
                for perm in permutations(ray)}
        if rays != set(excess):
            raise ValueError("incomplete ray list")
        for ray, target in excess.items():
            total = -T * sum(map(int, ray))
            for key, mass in masses.items():
                price = min(sum(int(ray[int(t)-1]) for t in m)
                            for m in cew(set(key), 3).split('/'))
                total += mass * price
            if total != target:
                raise ValueError(f"C3, ray {ray}, basis {i}: {total} != {target}")
            count += 1
    print(f"PASS. {count} price coefficients.")


def run():
    counts = []

    def test(*args):
        counts.append(check(*args))

    for mode in (True, False):
        test("triple", "ABC", ["ABC"], lambda p: triple(p, mode))
    test("band", "BERW", ["BER", "BEW"], bands)
    for name, row, extra in [
        ("I", "123 1 2 3 1/2/3 1 2 3", []),
        ("II", "12 13 1 2 1/2 1/3 1 2", []),
        ("III", "12 13/23 1 2 1/2 3 1 2", []),
        ("D", "- 2 3 1/23 - 2 3 12/13", ["BCW"]),
        ("middle", "123 1 2 12/3 1/2/3 1 2 13/23", []),
        ("overflow", "123 1 2 2/3 1/2/3 1 2 23", []),
        ("lexicographic", "123 1 1/2/3 2/3 1/2/3 1 - 23", ["CW"]),
    ]:
        test(name, "ABCW", ["ABC", "ACW", "ABW"] + extra,
             lambda p: fourth(p, row).replace("-", ""))

    def misses_private_c(p):
        return not {"C", "W"} <= p or bool({"B", "E"} & p)

    def comparison_allowed(p):
        return misses_private_c(p) and (not {"B", "G"} <= p or "E" in p)

    # Case zero of C1 keeps all of the B-private W trace in block 1.
    for k in (0, 1, 2):
        test(('C1 unsplit', 'C1 split', 'C2')[k], "BCEGW", ["BCE", "BCG", "BEW", "CEGW"],
             lambda p: comparison(p, k), comparison_allowed)
    for k in (3, 5, 6):
        test(f"C{k}", "BCEW", ["BCE", "BEW"], lambda p: cew(p, k), misses_private_c)
    test("C4", "BCEWH", ["BCE", "BEW", "CWH"], fifth_reply, misses_private_c)
    for k in (7, 8):
        test(f"C{k}", "BCRW", ["BCR", "BRW", "CRW"], lambda p: products(p, k == 8))
    test("C9, first contact", "BCEH", ["BCE", "CEH"], first_contact)
    test("C9, second contact", "BCEWH", ["BCE", "BEW", "CEH"],
         second_contact, misses_private_c)
    test("colour", "ABCH", ["ABC"], colour)
    print(f"PASS. {len(counts)} assignments, {sum(counts)} ordered pair/mask checks.")
    check_prices()


if __name__ == "__main__":
    run()
