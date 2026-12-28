"""Evaluate the cut choices directly on exact scalar samples.

The sample points need not satisfy *all* the initial clauses (the certificate
rules this out). This test isolates each candidate cut, compares truth values
against the reconstructed rows, then checks every successful cut against the
original hypotheses of the trace lemma. It is not a proof over all reals.
"""

from fractions import Fraction as F
import random
import unittest

from independent_check import reconstruct


def samples():
    # Deliberate hits at the load and interval boundaries, then seeded samples.
    for inputs in (
        (280, 260, 160, 150, 320, 5, 130, 350, 220, 250, 130, 110, 0),
        (290, 290, 180, 160, 300, 6, 125, 350, 222, 250, 128, 100, 8),
        (297, 297, 211, 170, 297, 41, 150, 340, 256, 255, 125, 100, 0),
        (256, 256, 129, 129, 256, 0, 0, 255, 0, 255, 0, 0, 0),
    ):
        yield tuple(map(F, inputs))

    rng = random.Random(764)

    def between(left, right):
        return F(rng.randint(int(2*left), int(2*right)), 2)

    for _ in range(160):
        y = between(257, 297)
        x = between(y, (891-y)/2)
        z = between(x-127, x+y-383)
        g0 = between(max(0, x+y+z-764), z+127-x)
        c = between(x, 764-y-z+g0)
        h = between(0, y+c-383)
        a = between(0, min(764-x-z, 764-h-c))
        Y, Z = between(215, 255), between(80, x-128)
        b = between(Y, Y+764-x-y)
        V = between(120, min(764-x-z, 764-b-Z))
        J = between(max(0, V+a-(764-x-z)), min(V, a))
        L = between(0, min(764-h-c-a, 764-b-V-Z))
        yield x, y, z, h, c, g0, a, b, V, Y, Z, J, L


def initial(point):
    """Truth of clauses 1 to 56 from the manuscript, in certificate order."""
    x, y, z, h, c, g0, a, b, V, Y, Z, J, L = point
    d, D, u, v, e = V+Z, 764-x-y, 764-y-z, 764-x-z, 764-h-c-a
    M = 891-2*y
    S0 = 254-max(0, 340-M)

    def spectrum(q):
        return [q >= 0, q <= S0 or q >= y, q <= M or q > 340]

    # The three clauses defining the positive part are true at its value.
    result = [
        True, x >= y, y > 256, 2*x+y <= 891, x-127 < z, z < x+y-383,
        True, True, True,
        h >= 0, c >= x, h < y+c-383, g0 >= 0, g0 <= z+127-x, c <= u+g0,
        a >= 0, a <= v, e >= 0, y+z+h > 637 or c+y+z-256 > 510,
        b >= Y, b <= Y+D, Y >= 0, Y <= 255, V >= 0, V <= v, Z >= 0,
        Z <= x-128, Y+Z <= x+127, x+b+d < 1018,
    ]
    for q in (b, d, Y+Z):
        result.extend(spectrum(q))
    result.extend([
        z+Y+Z > 510,
        x+Y+Z > 637 or y+d > 637 or z+b > 637 or 2*(Y+Z) > x+383,
        y+a+g0 > 637 or y+a+2*g0+h+b+Z > 1274,
        J >= 0, J >= V+a-v, J <= a, J <= V, L >= 0, L <= e, L <= 764-b-d,
        y+g0+b-Y+J > 637 or Y+h+Z > 637 or y+g0+b+h+Z+a > 1274,
        y+Y > 510,
        d+z > 510 or z+V+Y > x+383 or 2*(z+V) > 2*x+256+D-b+Y,
    ])
    products = [(c, b-Y), (h, Z), (J+L, y-Y)]
    c7 = (all(Y+left+right <= 637 for left, right in products)
          and 3*Y+764+sum(right for _, right in products) <= 1911)
    c8 = (Y+(b-Y)+sum(products[2]) <= 637 and Y+sum(products[1]) <= 637
          and 2*Y+2*(b-Y)+sum(products[2])+c <= 1274
          and 3*Y+764+2*(b-Y)+(y-Y)+Z <= 1911)
    result.extend([not c8, not c7])
    result.extend(spectrum(J+L))
    return result


def direct(case, p, i, j, y, eps):
    """Use one-based indices in the mathematical description, tuples in Python."""
    p1, p2, p3 = p
    i1, i2, i3 = i
    j1, j2, j3 = j
    M = 891-2*y
    theta = max(y, 383+i2+i3+j1-y)
    gamma = i1+j2+j3+eps-y+127
    eta = max(0, gamma-i1)
    c3 = min(eta, j3)
    c2 = eta-c3
    c1 = j1

    def bounds(c2, c3):
        v0 = max(i2, (p2+eps-c1-c3)/2)
        w0 = max(i3, (p3+eps-c1-c2)/2)
        return v0, w0

    def interval(t, c2, c3):
        v0, w0 = bounds(c2, c3)
        delta = y-127-eps-j2-j3+c2+c3+min(0, t-i1)
        amount = 637-c1-c2-c3-t
        v1 = min(p2, 510-p2-c1-c3+340-y+delta, (amount+theta-254-c3+delta)/2)
        w1 = min(p3, 510-p3-c1-c2+340-y+delta, (amount+theta-254-c2+delta)/2)
        ok = delta >= 0 and v0 <= v1 and w0 <= w1 and v0+w0 <= amount <= v1+w1
        v = max(v0, amount-w1)
        return ok, (t, v, amount-v), (c1, c2, c3)

    a = max(gamma-eta, (p1+eps-eta)/2)
    b, c = bounds(c2, c3)
    D1 = max(255-eps-eta/F(2), 510-p1-eta)
    D2 = max(255-eps-(c1+c3)/F(2), 510-p2-c1-c3)
    upper = min(p1, 213-eta, D1)
    budget = 637-c1-c2-c3
    v = min(p2, D2, budget-a-c)
    w = max(c, budget-upper-v)
    t = budget-v-w
    err = w+c1+c2+p3-510
    prefix = c2 <= j2 and v >= b and upper >= a and w <= p3
    ends = (2*w+c1+c2 <= 510-2*eps, err <= 0,
            err <= 340-y and err+764-p3-v-c1 <= theta)
    start = 92 if case == "R" else 148
    for offset, finish in enumerate(ends):
        yield start+offset, prefix and finish, (t, v, w), (c1, c2, c3)

    rho = y-127-eps-j2-j3+eta
    t = min(upper, budget-b-c, budget+theta-254-c3+rho-2*b,
            budget+theta-254-c2+rho-2*c)
    ok, cuts, private = interval(t, c2, c3)
    yield start+23, c2 <= j2 and t >= a and ok, cuts, private

    if case == "C":
        c2 = max(eta, 2*M-764+2*eps, 213-p1)
        ok, cuts, private = interval(213-c2, c2, 0)
        prefix = (0 <= c2 <= min(j2, 213) and 213 <= p1+c2
                  and 2*M <= 764-2*eps+c2 and c2+p1+eps <= 426)
        yield 192, prefix and ok, cuts, private


def legal(p, i, j, y, eps, cuts, private):
    """Trace lemma hypotheses, without using the choice-specific endpoints."""
    delta = [sum(private)-u for u in private]
    M = 891-2*y
    theta = max(y, 383+i[1]+i[2]+j[0]-y)
    gain = y-127-eps-j[1]-j[2]+delta[0]+min(0, cuts[0]-i[0])
    if not (sum(private)+sum(cuts) == 637 and private[0] == j[0]
            and cuts[1] >= i[1] and cuts[2] >= i[2]
            and cuts[0]+delta[0] <= 213 and gain >= 0):
        return False
    for q in range(3):
        if not (0 <= cuts[q] <= p[q] and 0 <= private[q] <= j[q]
                and 2*cuts[q]+delta[q] >= p[q]+eps):
            return False
        if 2*cuts[q]+delta[q] <= 510-2*eps or cuts[q]+delta[q]+p[q] <= 510:
            continue
        if q == 0:
            if 2*M > 764-2*eps+delta[0]:
                return False
        else:
            other = 3-q
            if (cuts[q]+delta[q]+p[q]-510 > 340-y+gain
                    or cuts[q]-cuts[other] > theta-254-private[other]+gain):
                return False
    return True


def sparse(row):
    return [(n, a) for n, a in enumerate(row) if a]


class CutCases(unittest.TestCase):
    def test_numeric_truth_and_legal_witnesses(self):
        formula = reconstruct()
        rows = {r: sparse(row) for r, row in formula.rows.items()}
        minima = [(out.index(1), [sparse(expr) for expr in args])
                  for args, out in formula._minima.items()]
        phases = {number: set() for number in (92, 93, 94, 115, 148, 149, 150, 171, 192)}
        for point in samples():
            x, y, z, h, c, g0, a, b, V, Y, Z, J, L = point
            d = V+Z
            eps = 1018-x-b-d
            values = [1]+list(point[:3])+[None]+list(point[3:])+[None]*37

            def dot(coefficients):
                return sum(values[n]*a for n, a in coefficients)

            for idx, args in minima:
                values[idx] = min(dot(expr) for expr in args)

            atoms = {n: dot(row) >= 0 for n, row in rows.items()}
            atoms[1] = True
            results = [any(atoms[abs(q)] == (q > 0) for q in clause)
                       for clause in formula.clauses]
            self.assertEqual(results[:56], initial(point), point)
            for n in range(57, 193):
                if n not in phases:
                    self.assertTrue(results[n-1], (n, point))

            for name, p, i, j in (
                ("R", (d,b,x), (J,0,h), (0,a+g0-J,L)),
                ("C", (b,d,x), (Y,Z,0), (z-Z,y-Y,0)),
            ):
                for n, fit, cuts, private in direct(name, p, i, j, y, eps):
                    self.assertEqual(results[n-1], not fit, (n, point))
                    if eps > 0:
                        phases[n].add(fit)
                        if fit:
                            self.assertTrue(legal(p, i, j, y, eps, cuts, private), (n, point))
        for n, statuses in phases.items():
            self.assertEqual(statuses, {False, True}, n)


if __name__ == "__main__":
    unittest.main()
