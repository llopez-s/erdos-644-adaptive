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


U, C = F(8, 3), F(5, 3)


def samples():
    # Deliberate hits at the load and interval boundaries, then seeded samples.
    for inputs in (
        (210, 210, 115, 150, 260, 5, 130, 235, 150, 200, 95, 110, 0),
        (220, 220, 135, 160, 230, 6, 125, 250, 222, 200, 120, 100, 8),
        (230, 230, 155, 170, 230, 25, 150, 270, 200, 200, 100, 140, 0),
        (200, 200, 100, 100, 200, 0, 0, 200, 0, 200, 0, 0, 0),
    ):
        yield tuple(F(q, 100) for q in inputs)

    for _, point in ablation_witnesses():
        yield point

    rng = random.Random(56)

    def between(left, right):
        return F(rng.randint(int(120*left), int(120*right)), 120)

    for _ in range(256):
        y = between(F(241, 120), F(7, 3))
        x = between(y, (7-y)/2)
        z = between(x-1, x+y-3)
        g0 = between(max(0, x+y+z-6), z+1-x)
        c = between(x, 6-y-z+g0)
        h = between(0, y+c-3)
        a = between(0, min(6-x-z, 6-h-c))
        Y, Z = between(F(5, 3), 2), between(F(2, 3), x-1)
        b = between(Y, Y+6-x-y)
        V = between(0, min(6-x-z, 6-b-Z))
        J = between(max(0, V+a-(6-x-z)), min(V, a))
        L = between(0, min(6-h-c-a, 6-b-V-Z))
        yield x, y, z, h, c, g0, a, b, V, Y, Z, J, L


def initial(point):
    """Truth of clauses 1 to 57 from the manuscript, in certificate order."""
    x, y, z, h, c, g0, a, b, V, Y, Z, J, L = point
    d, D, u, v, e = V+Z, 6-x-y, 6-y-z, 6-x-z, 6-h-c-a
    M = 7-2*y
    S0 = 2-max(0, U-M)

    def spectrum(q):
        return [q >= 0, q <= S0 or q >= y, q <= M or q > U]

    # The three clauses defining the positive part are true at its value.
    result = [
        True, x >= y, y > 2, 2*x+y <= 7, x-1 < z, z < x+y-3,
        True, True, True,
        h >= 0, c >= x, h < y+c-3, g0 >= 0, g0 <= z+1-x, c <= u+g0,
        a >= 0, a <= v, e >= 0, y+z+h > 5 or c+y+z-2 > 4,
        b >= Y, b <= Y+D, Y >= 0, Y <= 2, V >= 0, V <= v, Z >= 0,
        Z <= x-1, Y+Z <= x+1, x+b+d < 8,
    ]
    for q in (b, d, Y+Z):
        result.extend(spectrum(q))
    result.extend([
        z+Y+Z > 4,
        x+Y+Z > 5 or y+d > 5 or z+b > 5 or 2*(Y+Z) > x+3,
        y+a+g0 > 5 or y+a+2*g0+h+b+Z > 10,
        J >= 0, J >= V+a-v, J <= a, J <= V, L >= 0, L <= e, L <= 6-b-d,
        y+g0+b-Y+J > 5 or Y+h+Z > 5 or y+g0+b+h+Z+a > 10,
        y+Y > 4,
        d+z > 4 or z+V+Y > x+3 or 2*(z+V) > 2*x+2+D-b+Y,
    ])
    products = [(c, b-Y), (h, Z), (J+L, y-Y)]
    c7 = (all(Y+left+right <= 5 for left, right in products)
          and 3*Y+6+sum(right for _, right in products) <= 15)
    c8 = (Y+(b-Y)+sum(products[2]) <= 5 and Y+sum(products[1]) <= 5
          and 2*Y+2*(b-Y)+sum(products[2])+c <= 10
          and 3*Y+6+2*(b-Y)+(y-Y)+Z <= 15)
    result.extend([not c8, not c7])
    result.extend(spectrum(J+L))
    ty = 2*y-4
    sup = 1+x+ty
    # C9 in simplified coordinates, independently eliminating eps and D.
    result.append(not (ty <= Y and b+d >= 2*y and sup+y <= 6
                       and d >= 3*y-x-Y and b+V >= 6-3*y+z+Y
                       and b >= 2*y+z-4 and d >= y and b+d >= 2*sup-2))
    return result


def direct(case, p, i, j, y, eps):
    """Use one-based indices in the mathematical description, tuples in Python."""
    p1, p2, p3 = p
    i1, i2, i3 = i
    j1, j2, j3 = j
    M = 7-2*y
    theta = max(y, 3+i2+i3+j1-y)
    gamma = i1+j2+j3+eps-y+1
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
        delta = y-1-eps-j2-j3+c2+c3+min(0, t-i1)
        amount = 5-c1-c2-c3-t
        v1 = min(p2, 4-p2-c1-c3+U-y+delta, (amount+theta-2-c3+delta)/2)
        w1 = min(p3, 4-p3-c1-c2+U-y+delta, (amount+theta-2-c2+delta)/2)
        ok = delta >= 0 and v0 <= v1 and w0 <= w1 and v0+w0 <= amount <= v1+w1
        v = max(v0, amount-w1)
        return ok, (t, v, amount-v), (c1, c2, c3)

    a = max(gamma-eta, (p1+eps-eta)/2)
    b, c = bounds(c2, c3)
    D1 = max(2-eps-eta/F(2), 3+y-p1-eps-j2-j3)
    D2 = max(2-eps-(c1+c3)/F(2), 4-p2-c1-c3)
    upper = min(p1, C-eta, D1)
    budget = 5-c1-c2-c3
    v = min(p2, D2, budget-a-c)
    w = max(c, budget-upper-v)
    t = budget-v-w
    err = w+c1+c2+p3-4
    prefix = c2 <= j2 and v >= b and upper >= a and w <= p3
    ends = (2*w+c1+c2 <= 4-2*eps, err <= 0,
            err <= U-y and err+6-p3-v-c1 <= theta)
    start = 93 if case == "R" else 149
    for offset, finish in enumerate(ends):
        yield start+offset, prefix and finish, (t, v, w), (c1, c2, c3)

    rho = y-1-eps-j2-j3+eta
    t = min(upper, budget-b-c, budget+theta-2-c3+rho-2*b,
            budget+theta-2-c2+rho-2*c)
    ok, cuts, private = interval(t, c2, c3)
    yield start+23, c2 <= j2 and t >= a and ok, cuts, private

    if case == "C":
        c2 = min(j2, 2*C-p1-eps)
        ok, cuts, private = interval(C-c2, c2, 0)
        prefix = (0 <= c2 <= min(j2, C) and C <= p1+c2
                  and min(M, U) <= 4+y-p1-eps-j2+c2 and c2+p1+eps <= 2*C)
        yield 193, prefix and ok, cuts, private


def legal(p, i, j, y, eps, cuts, private):
    """Trace lemma hypotheses, without using the choice-specific endpoints."""
    delta = [sum(private)-u for u in private]
    M = 7-2*y
    theta = max(y, 3+i[1]+i[2]+j[0]-y)
    gain = y-1-eps-j[1]-j[2]+delta[0]+min(0, cuts[0]-i[0])
    if not (sum(private)+sum(cuts) == 5 and private[0] == j[0]
            and cuts[1] >= i[1] and cuts[2] >= i[2]
            and cuts[0]+delta[0] <= C and gain >= 0):
        return False
    for q in range(3):
        if not (0 <= cuts[q] <= p[q] and 0 <= private[q] <= j[q]
                and 2*cuts[q]+delta[q] >= p[q]+eps):
            return False
        if 2*cuts[q]+delta[q] <= 4-2*eps:
            continue
        if q == 0:
            endpoint = 4+y-p[0]-eps-j[1]-j[2]+delta[0]
            if min(1+cuts[0]+delta[0], M, U) > endpoint:
                return False
        else:
            if cuts[q]+delta[q]+p[q] <= 4:
                continue
            other = 3-q
            if (cuts[q]+delta[q]+p[q]-4 > U-y+gain
                    or cuts[q]-cuts[other] > theta-2-private[other]+gain):
                return False
    return True


def sparse(row):
    return [(n, a) for n, a in enumerate(row) if a]


def ablation_witnesses():
    """Only real-system witnesses. Their coordinates need not come from sets.

    Optional discovery used a linear solver. The checks use exact Fractions
    and need neither the solver nor its results beyond these coordinates.
    """
    for omitted, denominator, numerators in (
        (57, 143, (316, 314, 200, 202, 318, 27, 338, 436, 260, 286, 87, 260, 0)),
        (193, 25, (59, 57, 40, 35, 59, 6, 51, 68, 27, 44, 34, 27, 5)),
        (193, 130, (311, 288, 208, 208, 311, 27, 261, 351, 132, 233, 181, 132, 0)),
    ):
        yield omitted, tuple(F(q, denominator) for q in numerators)


class ScalarEvaluation:
    """Plug in the minima, then evaluate the signed primitive rows."""

    def __init__(self):
        formula = reconstruct()
        self.clauses = formula.clauses
        self.rows = {r: sparse(row) for r, row in formula.rows.items()}
        self.minima = [(out.index(1), [sparse(expr) for expr in args])
                       for args, out in formula._minima.items()]

    def __call__(self, point):
        values = [1]+list(point[:3])+[None]+list(point[3:])+[None]*37

        def dot(coefficients):
            return sum(values[n]*a for n, a in coefficients)

        for idx, args in self.minima:
            values[idx] = min(dot(expr) for expr in args)
        atoms = {n: dot(row) >= 0 for n, row in self.rows.items()}
        atoms[1] = True
        return [any(atoms[abs(q)] == (q > 0) for q in clause) for clause in self.clauses]


class CutCases(unittest.TestCase):
    def test_exact_single_clause_omissions(self):
        evaluate = ScalarEvaluation()
        for omitted, point in ablation_witnesses():
            results = evaluate(point)
            self.assertEqual([i for i, ok in enumerate(results, 1) if not ok], [omitted])
            self.assertEqual(results[:57], initial(point))
        # Last point: retaining choice 3 but substituting the older
        # 2*min(M,U) <= K-2*eps+c2 criterion would also remove the conflict.
        x, y, z, h, c, g0, a, b, V, Y, Z, J, L = point
        eps, M, j2 = 8-x-b-V-Z, 7-2*y, y-Y
        c2 = min(j2, 2*C-b-eps)
        self.assertEqual(2*min(M, U)-(6-2*eps+c2), F(1, 195))
        self.assertGreaterEqual(4+y-b-eps-j2+c2, min(M, U))
        self.assertEqual(omitted, 193)

    def test_numeric_truth_and_legal_witnesses(self):
        evaluate = ScalarEvaluation()
        phases = {number: set() for number in (93, 94, 95, 116, 149, 150, 151, 172, 193)}
        extra_query = set()
        for point in samples():
            x, y, z, h, c, g0, a, b, V, Y, Z, J, L = point
            d = V+Z
            eps = 8-x-b-d
            results = evaluate(point)
            self.assertEqual(results[:57], initial(point), point)
            extra_query.add(results[56])
            for n in range(58, 194):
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
        self.assertEqual(extra_query, {False, True})
        for n, statuses in phases.items():
            self.assertEqual(statuses, {False, True}, n)


if __name__ == "__main__":
    unittest.main()
