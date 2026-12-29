"""Fano incidences, adaptive query costs and one rational allocation."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import lcm


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


V = frozenset(range(1, 8))
LINES = [frozenset((i, j, k)) for i, j, k in combinations(V, 3) if i ^ j ^ k == 0]
CAPS = [V-line for line in LINES]
ORDER = (4, 5, 6, 7, 1, 2, 3)


def costs(order):
    paid = {}
    for i in order:
        paid[i] = sum(1+sum(paid[j] for j in pair)
                      for line in LINES if i in line
                      for pair in [line-{i}] if pair <= paid.keys())
    return tuple(paid.values())


def incidence():
    require(len(LINES) == 7, LINES)
    require(all(sum(i in C for C in CAPS) == 4 for i in V), "degree")
    require(all(sum(set(pair) <= C for C in CAPS) == 2 for pair in combinations(V, 2)), "codegree")
    good = []
    for mask in range(128):
        support = {i for i in V if mask >> (i-1) & 1}
        free = not any(line <= support for line in LINES)
        require(free == any(support <= C for C in CAPS), support)
        if free:
            good.append(support)
    require(all(A | B != V for A in good for B in good), "pair")
    print("Line-free masks:", len(good), "ordered pairs:", len(good)**2)
    orders = Counter(costs(order) for order in permutations(V))
    require(costs(ORDER) == (0, 0, 0, 0, 2, 2, 7), ORDER)
    require(sum(orders.values()) == 5040 and min(map(sum, orders)) == 11, orders)
    for c, count in sorted(orders.items()):
        print(c, "total:", sum(c), "orders:", count)


def endpoint():
    # A test at the breakpoint of the piecewise-linear upper estimate.
    # This is an allocation of core targets, not a hypergraph with P7.
    alpha, e = Q(5, 6), Q(1, 6000)
    h, g = 16*e/25, e/100
    a, s = Q(8, 9), 15*h
    H, beta = a/2-2*h-3*s-g, 6*h+6*s+2*g
    m = a+2*h
    sizes = {C: H/2 for C in CAPS}
    lam = dict(zip(ORDER, costs(ORDER)))
    for i in V:
        sizes[frozenset({i})] = (1+lam[i])*beta
    spare = alpha+m-sum(sizes.values())
    require(spare == 63*e/200, spare)
    scale = lcm(*(x.denominator for x in [*sizes.values(), alpha, spare]))
    require(all(x*scale >= 1 for x in sizes.values()), "empty")
    for i, j in combinations(V, 2):
        require(sum(size for C, size in sizes.items() if {i, j} <= C) == H, "intersection")
        lower = H-2*(m-a+s)-(lam[i]+lam[j])*beta
        require(a/2+s-lower == (1+lam[i]+lam[j])*beta-g, "pair cost")
    for i in V:
        require(sum(size for C, size in sizes.items() if i in C) == m+lam[i]*beta, "row")
    print("Common integer scale:", scale, "unused core points:", scale*spare)


if __name__ == "__main__":
    incidence()
    endpoint()
