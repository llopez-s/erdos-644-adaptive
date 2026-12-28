"""Verify the finite arithmetic contradiction using only the Python standard library."""

import sys
from pathlib import Path
from conditions import conditions


def require(test, message):
    if not test:
        raise ValueError(message)


def arithmetic(rows, data):
    """F l_1 w_1 ... l_r w_r. Refute simultaneous truth of l_1,...,l_r."""
    require(len(data) >= 2 and len(data) % 2 == 0, "expected literal/weight pairs")
    total = {}
    strict = False
    for literal, weight in zip(data[::2], data[1::2]):
        require(abs(literal) in rows, "not an arithmetic atom")
        require(weight > 0, "nonpositive weight")
        # A positive literal says row >= 0. A negative one says -row > 0.
        if literal < 0:
            strict = True
            weight = -weight
        for column, coefficient in rows[abs(literal)]:
            total[column] = total.get(column, 0) + weight*coefficient
    constant = total.pop(0, 0)
    require(not any(total.values()), "linear combination is not constant")
    require(constant < 0 or (strict and constant == 0), "no contradiction")
    return tuple(-l for l in data[::2])


def propagation(clauses, count, data):
    """R l_1 ... l_r 0 j_1 ... j_s. Negate the clause, then replay unit steps."""
    zero = data.index(0)
    clause = tuple(data[:zero])
    hints = data[zero+1:]
    require(all(1 <= abs(l) <= count for l in clause), "unknown literal")
    require(hints, "missing contradiction")
    true = {-l for l in clause}
    for step, j in enumerate(hints):
        require(1 <= j < len(clauses), "missing or forward reference")
        left = [l for l in clauses[j] if -l not in true]
        if step + 1 == len(hints):
            require(not left, "last hint does not give a contradiction")
        else:
            require(len(left) == 1, "expected a unit clause")
            true.add(left[0])
    return clause


def verify(lines):
    S = conditions()
    clauses = [None] + S.clauses
    nf = nr = 0
    for i, line in enumerate(lines, start=1):
        try:
            require(clauses[-1] != (), "extra steps after the empty clause")
            kind, *parts = line.split()
            data = list(map(int, parts))
            if kind == 'F':
                clause = arithmetic(S.rows, data)
                nf += 1
            elif kind == 'R':
                clause = propagation(clauses, S.count, data)
                nr += 1
            else:
                raise ValueError("unknown step")
            clauses.append(clause)
        except ValueError as exc:
            raise ValueError(f"line {i}: {exc}") from exc
    require(clauses[-1] == (), "no empty clause")
    return len(S.variables), len(S.rows), len(S.clauses), nf, nr


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.txt")
    with path.open(encoding="ascii") as lines:
        n, a, c, nf, nr = verify(lines)
    print(f"PASS. {n} real variables, {a} arithmetic atoms, {c} initial clauses.")
    print(f"{nf} integer combinations and {nr} propagation steps prove inconsistency.")
