"""Exact checks for the path inequalities and the fractional threshold."""
from fractions import Fraction as Q
from itertools import combinations, product


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def paths():
    # Coordinates are independent point multiplicities for the seven
    # nonempty incidence types of the first three exterior traces.
    checked = 0
    for b in range(7):
        for P, Q0, S, y, z, t, common in product(range(b+1), repeat=7):
            p = P+y+z+common
            q = Q0+y+t+common
            s = S+z+t+common
            if max(p, q, s) > b:
                continue
            # 03 first blocks PQ, then remaining S. 12 first blocks PS.
            leftover_s = max(0, S+z+t-(b-y-common))
            leftover_q = max(0, Q0+y+t-(b-z-common))
            cost = leftover_s + leftover_q
            require(cost == max(0, y+s-b)+max(0, z+q-b), (p, q, s))
            require(cost <= min(p-common, s, q), (p, q, s, common))
            checked += 1
    print("Three-trace multiplicity vectors including b:", checked)


def allocation():
    # Test integer allocations including residue classes of k and r.
    checked = 0
    for k in range(200, 441):
        for B in range((3*k+3)//4, 5*k//6+1):
            for b in range((4*B-3*k)//3, (4*B-3*k)//3+4):
                r = 4*B-3*k-2*b-16
                if r <= 0:
                    continue
                require(r < k, (k, B, b))
                base = [(k+r)//4]*2 + [(k-r)//4]*2
                for extra in combinations(range(4), k-sum(base)):
                    if any((k+(r if i < 2 else -r)) % 4 == 0 for i in extra):
                        continue
                    a, c, f, g = [v+(i in extra) for i, v in enumerate(base)]
                    if a+c != (k+r)//2:
                        continue
                    capacity = [B-max(a+c, f+g+r), B-max(a+f, c+g),
                                B-max(a+g, c+f)-b]
                    require(min(capacity) >= 0 and sum(capacity) >= B, capacity)
                    require(capacity[0] == B-a-c, capacity)
                    require(2*capacity[1]+capacity[0] >= B, capacity)
                    require(0 < B-capacity[0]-capacity[1] <= capacity[2], capacity)
                    checked += 1
    print("Integral path allocations:", checked)


def solve(rows):
    a = [list(map(Q, row)) for row in rows]
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[j] = [v/a[j][j] for v in a[j]]
        for k in range(len(a)):
            if k != j:
                a[k] = [v-a[k][j]*c for v, c in zip(a[k], a[j])]
    return tuple(row[-1] for row in a)


def fractional():
    # Variables are h/e, xi/e, p/e. Last column bounds the dot product.
    rows = [(1, 0, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0),
            (-3, 0, 1, 0), (-12, 1, 1, 0), (16, 1, 0, 16)]
    vertices = set()
    for basis in combinations(rows, 3):
        v = solve(basis)
        if v and all(sum(c*x for c, x in zip(row, v)) <= row[-1] for row in rows):
            vertices.add(v)

    def cost(v):
        h, xi, p = v
        loss = xi+Q(8, 3)*p-2*h
        return 99*h+Q(195, 2)*loss

    worst = max(vertices, key=cost)
    require(cost(worst) == Q(24984, 25), worst)
    require(cost(worst)+Q(65, 200) < 1000, "room for gamma=e/100")
    print("Fractional vertices:", len(vertices), "maximum cost divided by e:", cost(worst))
    print("A maximizing vertex:", *worst)
    alpha, a, e = Q(5, 6), Q(8, 9), Q(1, 6000)
    require(alpha/(a-e) < Q(16, 17), "weight bound")
    require(a/(Q(3, 2)*a-1) == Q(8, 3), "discarded deficit")
    bound = 1+alpha/(a-e)
    require(bound == Q(30997, 15997) and bound-Q(31, 16) == Q(45, 255952), bound)
    print("At 5/6:", bound, "increase:", bound-Q(31, 16))


if __name__ == "__main__":
    paths()
    allocation()
    fractional()
