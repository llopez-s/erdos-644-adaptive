"""Exact load checks for 'An unavoidable triple at the five-sixths bound'.

The tests below check linear implications, including strict endpoints,
and the coverage of the products. They do not prove the limit arguments.
"""

from itertools import combinations_with_replacement
from math import gcd


NAMES = "p q r h a d f e v o".split()


class Form(tuple):
    """Integer affine form. Constant coefficient first."""

    def __add__(self, other):
        if isinstance(other, int):
            return Form([self[0]+other, *self[1:]])
        return Form(x+y for x, y in zip(self, other, strict=True))

    __radd__ = __add__

    def __mul__(self, n):
        if not isinstance(n, int):
            raise TypeError(n)
        return Form(n*x for x in self)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)


p, q, r, h, a, d, f, e, v, o = [
    Form(int(i == j) for j in range(len(NAMES)+1))
    for i in range(1, len(NAMES)+1)
]


def ge(x):
    return x, False


def gt(x):
    return x, True


def eq(x):
    return [ge(x), ge(-x)]


def feasible(rows):
    """Fourier--Motzkin elimination on rows x>=0 (or x>0 if strict)."""
    while True:
        seen = {}
        for form, strict in rows:
            if not any(form[1:]):
                if form[0] < 0 or (strict and form[0] == 0):
                    return False
                continue
            g = gcd(*form)
            reduced = Form(x//g for x in form)
            seen[reduced] = strict or seen.get(reduced, False)
        if not seen:
            return True

        def cost(i):
            return sum(x[i] > 0 for x in seen) * sum(x[i] < 0 for x in seen)

        col = min((i for i in range(1, len(NAMES)+1)
                   if any(x[i] for x in seen)), key=cost)
        positive = [(x, s) for x, s in seen.items() if x[col] > 0]
        negative = [(x, s) for x, s in seen.items() if x[col] < 0]
        rows = [(x, s) for x, s in seen.items() if not x[col]]
        rows.extend((x*(-y[col]) + y*x[col], s or t)
                    for x, s in positive for y, t in negative)


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def prove(label, conditions, conclusions):
    require(feasible(conditions), (label, "empty input"))
    for expr, strict in conclusions:
        require(not feasible(conditions+[(-expr, not strict)]), (label, expr))
    return len(conclusions)


def profiles():
    m = 7-2*p
    base = [ge(3*p-8), ge(7-2*p), ge(m-q), ge(q-r), ge(r)]
    corner = [*eq(3*p-8), *eq(3*q-5)]
    # At (8/3,5/3), r>1, take 0 < 2e < r-1.
    n = prove("opposite", base + corner + [
        gt(e), gt(r-1-2*e), ge(1+e-v), ge(6-p-r-o)
    ], [gt(5-q-v-o), gt(5-r-p-e), gt(5-p-m), gt(15-(12-q+2*v+o))])
    n += prove("cut space", base+[ge(1-r)], [gt(p-1-r)])
    n += prove("other cut space", base+[gt(3*p-8)], [gt(p-1-r)])
    n += prove("unequal pair", base+[gt(5-3*q)], [gt(p-1-r)])

    # A reply missing P2, P3, Q3, with e>0 of P1 also excluded.
    first = base + [gt(3+q-p), gt(e), gt(p-1-r-e),
                    ge(h), ge(m-h), ge(d), ge(a-p), ge(6-a-h-d)]
    loads = [gt(5-h-q-d), gt(10-2*p-a), gt(15-6-2*p-h-d)]
    ordinary = [gt(3+q-p-e), ge(7-p-q+e-a)]
    n += prove("p<3", first+ordinary+[gt(3-p), gt(5-3*q)], loads)
    n += prove("p>3", first+ordinary+[gt(p-3)], [gt(p-h-d)])
    n += prove("p>3 with gap", first+ordinary+[gt(p-3), ge(m-h-d)], loads)
    for extra in ([gt(a-p)], [*eq(a-p), ge(r-h)]):
        n += prove("p=8/3 q=5/3", first+corner+extra+[
            ge(1-r), gt(1-3*e), ge(5+3*e-3*d), ge(6-q-r-a)
        ], loads)
        n += prove("p=3", first+eq(p-3)+extra+[
            gt(q-2*e), ge(8-q+2*e-2*a), ge(6-2*r-q-2*d)
        ], loads)

    # Disjoint products. The equality case requires p=10/3, q=r=1/3.
    last = base+[ge(p-3-q)]
    n += prove("request", last, [gt(5-p-q-r), gt(1+p)])
    last += [ge(a), ge(p+1-a), ge(m-d), ge(m-f)]
    total = 2*(p+a)+q+d+r+f+p
    n += prove("products", last, [ge(2-q-d), ge(2-r-f), gt(10-p-a-q-d),
                                   gt(10-p-a-r-f), ge(20-total)])
    n += prove("equality", last+[ge(total-20)],
               [*eq(3*p-10), *eq(3*q-1), *eq(3*r-1)])
    n += prove("crossing", eq(3*p-10)+eq(3*q-1)+[ge(o), ge(6-p-q-o)],
               [gt(2*q+o-m), gt(p-2*q-o)])

    # The final profile uses q and r as its second and third entries.
    end = [ge(p-q), ge(q-r), ge(q-2), ge(7-2*p-q), ge(r)]
    n += prove("all >= 2", end+[ge(r-2), ge(p+q+r-7)],
               [*eq(3*p-7), *eq(3*q-7), *eq(3*r-7)])
    n += prove("asymmetric", end+[ge(p+q-3-r)],
               [ge(5-2*p), ge(7-3*q), ge(5-3*r), ge(19-3*(p+q+r))])
    return n


def covers(regions):
    checks = 0
    for i, j in combinations_with_replacement(regions, 2):
        if set(i+j) == set("0123"):
            for x in regions[i]:
                for y in regions[j]:
                    require(set(x) & set(y), (i, j, x, y))
                    checks += 1
    return checks


def masks():
    # Order old edges so P1=01, P2=02, P3=12. The reply is edge 3.
    free = ["1", "2", "3"]
    a = covers({"013": ["123"], "01": ["23"], "02": ["1"], "12": free,
                "23": ["2", "3"], "13": ["1"], "2": free,
                "0": [""], "1": [""], "3": [""]})
    b = covers({"01": ["12", "13"], "23": ["1", "23"], "02": ["2"],
                "13": ["2"], "12": ["3"], "03": ["3"],
                "0": [""], "1": [""], "2": [""], "3": [""]})
    # Here the order is B,E,R,S. Both replies avoid BE and their
    # traces on B are disjoint. Any leftover points of B or E are free.
    c = covers({"01": ["1"], "23": ["1"], "02": ["2"], "13": ["2"],
                "12": ["3"], "03": ["3"], "123": ["123"],
                "0": free, "1": free, "2": [""], "3": [""]})
    # Separate products, then the split used when one of d,f is 3 at p=3.
    base = {"0": [""], "1": [""], "2": [""], "3": [""]}
    d = covers({**base, "01": ["1"], "23": ["1"], "02": ["2"],
                "13": ["2"], "12": ["3"], "03": ["3"]})
    e = covers({**base, "01": ["12"], "23": ["1", "2"], "02": ["3"],
                "13": ["3"], "12": ["3"], "03": ["3"]})
    require((a, b, c, d, e) == (12, 6, 9, 3, 4), "mask coverage counts")
    return a, b, c, d, e


if __name__ == "__main__":
    print("Strict and non-strict affine implications verified:", profiles())
    print("Option pairs checked for C, split, opposite, separate and p=3:", masks())
