"""Exact local checks for the three assignments in paper.tex.

No dependencies.  Run with python -IB -S check.py.
This checks pair coverage and strict price inequalities from the stated
hypotheses. It does not formalize the construction of the limiting edges.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_rows():
    lines = Path(__file__).with_name("paper.tex").read_text(encoding="utf-8-sig")
    section = lines.split(r"\section{Three assignments}", 1)[1]
    rows = []
    for line in section.splitlines():
        if line.startswith(" &BEH&"):
            labels = line.strip().rstrip("\\").split("&")[1:]
        if line.startswith(r" \mathrm{"):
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


def load(costs, price, point):
    p, u, a, b, f, t, c = point
    x, z = 2+p, 1+u
    sizes = [a, b, 2, f, x-a, c, t, z-b, 2-p-t, 3-u-c]
    return sum(i*j for i, j in zip(costs, sizes)) - 5*sum(price)


def upper_points(row, p, rho, u):
    """Two endpoint values, the second parameter endpoint is open for I, II.

    Maximize in a, t and, in II and III, f.  In I also maximize b and c.
    In II and III use b+c<=2+2p, discarding other b bounds.
    All relevant coefficients before these substitutions are nonnegative.
    """
    t = 2-p
    if row == 0:
        return [(p, u, t-f, 1+u, f, t, 3-u) for f in (0, 2-2*p)]
    a, f = 2-u-rho, rho
    split = 2-u-rho
    cap = 2+2*p
    ends = (0, split) if row == 1 else (split, cap)
    return [(p, u, a, cap-c, f, t, c) for c in ends]


def check_price(row, choices, price):
    costs = price_costs(choices, price)
    A, B, _, F, X, C, T, Z, D, W = costs
    coeffs = [A-X, B-Z, F, T-D, C-W]
    require(min(coeffs) >= 0, (row, price, coeffs))
    # p, rho, (1/3-p-rho) are positive. Split also at u=0 and u=p.
    third = Fraction(1, 3)
    simplex = [(0, 0), (third, 0), (0, third)]
    for which in (0, 1):
        for endpoint in (0, 1):
            values = []
            for p, rho in simplex:
                v = upper_points(row, p, rho, which*p)[endpoint]
                values.append(load(costs, price, v))
            require(max(values) <= 0, (row, price, which, endpoint, values))
            # The first endpoint of each interval has positive weight.
            # In the third assignment either endpoint alone is possible.
            # In I, a < t-f gives strict slack when its coefficient is positive.
            if endpoint == 0 or row == 2:
                require(min(values) < 0 or (row == 0 and A-X > 0),
                        ("strictness", row, price, which, endpoint, values))
    return 12


def main():
    labels, rows = read_rows()
    rays = sorted({q for pat in [(0, 0, 1), (0, 1, 1), (1, 1, 1), (1, 1, 2)]
                   for q in permutations(pat)})
    pairs = [pair_check(labels, row) for row in rows]
    checks = sum(check_price(i, row, r)
                 for i, row in enumerate(rows) for r in rays)
    print("Pair choices", pairs)
    print("Price rays", len(rays), "assignments", len(rows),
          "vertex evaluations", checks)


if __name__ == "__main__":
    main()
