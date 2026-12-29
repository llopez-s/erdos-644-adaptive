"""Enumerate row incidences and choices of exterior points for the allocation rule."""
from itertools import product


def require(test, *why):
    if not test:
        raise ArithmeticError(why)


def masks():
    # A bit is present if a point is in the corresponding member.
    rows = ("01", "02", "13", "03", "12", "23")
    full = (1 << len(rows))-1
    stars = [sum(1 << i for i, row in enumerate(rows) if str(a) in row)
             for a in range(4)]
    pairs = [("01", "23"), ("02", "13"), ("03", "12"), ("01", "23")]
    match = [sum(1 << rows.index(e) for e in pair) for pair in pairs]
    anchor = [(a, x) for a, star in enumerate(stars) for x in range(full+1) if not x & star]
    core = [x for omit in match for x in range(full+1) if not x & omit]
    # The four tests in the proof ban one all-present triple per star.
    exterior = []
    for x in range(full+1):
        p, q, s, u, w, v = (bool(x & (1 << i)) for i in range(6))
        if (p and q and u) or (p and s and w) or (q and w and v) or (s and u and v):
            continue
        exterior.append(x)
    others = [x for _, x in anchor]+core+exterior
    for (a, x), z in product(anchor, others):
        require((x | z) != full, a, x, z)
    print("A, T (including E), R masks:", len(anchor), len(core), len(exterior))
    print("Typed pairs:", len(anchor)*len(others))
    # Negative control. If E is allowed in row 01 then a point missing
    # only 23 combines with a point of A0 to cover all seven members.
    wrong = full ^ (1 << rows.index("23"))
    require(any((x | wrong) == full for a, x in anchor if a == 0), "negative control")


def choices():
    # A finite universe of six exterior points. Try all maximal
    # responses on S and Q permitted by each possible tie breaking.
    ground = range(64)
    sub = [[y for y in ground if not y & ~x] for x in ground]
    size = int.bit_count

    def residual(mandatory, side, budget):
        free = side & ~mandatory
        need = max(0, size(free) - (budget - size(mandatory)))
        return [r for r in sub[free] if size(r) == need]

    count = triples = 0
    for b in range(7):
        d, q0 = divmod(b, 3)
        allowed = [x for x in ground if size(x) <= b]
        for p, q, s in product(allowed, repeat=3):
            j = size(p & q)
            for r in range(4):
                n = int(r == 3)
                sigma = (9*r+8*q0+3)//12+1
                c = min(d+n, j//2)
                v = 2*c+2*sigma-r-q0-2*n
                w = 2*d-2*c+2*sigma-2*r-q0+2*n
                a = residual(p & q, s, b+v)
                z = residual(p & s, q, b+w)
                require(a and z, p, q, s)
                for x, y in product(a, z):
                    require(size(x | y) <= d, p, q, s, x, y)
                    count += 1
            triples += 1
    print("Exterior triples:", triples, "maximal leftover pairs:", count)


if __name__ == "__main__":
    masks()
    choices()
