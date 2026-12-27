"""Exact affine arithmetic and clause construction for the verifier."""

from fractions import Fraction
from math import gcd, lcm

def primitive(terms):
    """Integer row with the same sign as the affine expression."""
    denom = lcm(*(v.denominator for v in terms.values()))
    row = sorted((k, int(v*denom)) for k, v in terms.items() if v)
    g = gcd(*(a for _, a in row))
    return tuple((k, a//g) for k, a in row)


class Affine:
    def __init__(self, system, terms):
        self.system = system
        self.terms = terms

    def __add__(self, other):
        result = self.terms.copy()
        for key, value in self.system.lin(other).terms.items():
            result[key] = result.get(key, 0) + value
        return Affine(self.system, result)

    __radd__ = __add__

    def __mul__(self, value):
        value = Fraction(value)
        return Affine(self.system, {k: v*value for k, v in self.terms.items()})

    __rmul__ = __mul__

    def __truediv__(self, value):
        return self * Fraction(1, value)

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __ge__(self, other):
        return self.system.atom(self-other)

    def __le__(self, other):
        return self.system.atom(other-self)

    def __lt__(self, other):
        return -(self >= other)

    def __gt__(self, other):
        return -(self <= other)


class System:
    """A positive arithmetic literal denotes a weak inequality. Its negation is strict."""

    def __init__(self):
        self.variables = []
        self.rows = {}    # atom number -> sparse row. Column zero is the constant.
        self.ids = {}
        self.clauses = []
        self.definitions = {}
        self.count = 1
        self.clause(1)    # literal 1 denotes true

    def lin(self, x):
        if isinstance(x, Affine):
            if x.system is not self:
                raise ValueError("unrelated symbols")
            return x
        if not isinstance(x, (int, Fraction)):
            raise TypeError("expected exact scalar")
        return Affine(self, {0: Fraction(x)})

    def variable(self, name):
        if name in self.variables:
            raise ValueError("duplicate variable " + name)
        self.variables.append(name)
        return Affine(self, {len(self.variables): Fraction(1)})

    def atom(self, x):
        row = primitive(x.terms)
        if not row or row[-1][0] == 0:
            return 1 if not row or row[-1][1] > 0 else -1
        if row not in self.ids:
            self.count += 1
            self.rows[self.count] = row
            self.ids[row] = self.count
        return self.ids[row]

    def clause(self, *literals):
        if not all(type(v) is int and 1 <= abs(v) <= self.count for v in literals):
            raise ValueError("invalid literal")
        self.clauses.append(tuple(dict.fromkeys(literals)))

    def require(self, *literals):
        for v in literals:
            self.clause(v)

    def either(self, *literals):
        """The new symbol is equivalent to the disjunction of its arguments."""
        values = tuple(dict.fromkeys(v for v in literals if v != -1))
        if not values:
            return -1
        if len(values) == 1 or 1 in values:
            return 1 if 1 in values else values[0]
        if values not in self.definitions:
            self.count += 1
            out = self.count
            self.definitions[values] = out
            self.clause(-out, *values)
            for v in values:
                self.clause(out, -v)
        return self.definitions[values]

    def both(self, *literals):
        return -self.either(*(-x for x in literals))

    def minimum(self, *args):
        z = self.variable('_' + str(len(self.variables)))
        self.require(*(z <= x for x in args))
        self.clause(*(z >= x for x in args))
        return z

    def positive(self, expr):
        return -self.minimum(0, -expr)
