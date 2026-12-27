"""Independent exact checks for "A seven-ninths bound for eight local edges".

Run python audit.py with Python 3.9 or later, without -O. Place the script
next to tables.tex and certificate.json. Only the standard library is needed.
The program verifies finite data, membership casework and linear inequalities.
It does not formalize the full combinatorial proof.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import gcd, comb
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
BASE = HERE if (HERE / 'certificate.json').is_file() else HERE.parent / 'eight'
if not __debug__:
    raise RuntimeError('Assertions required')


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def full_rank(rows):
    # Gaussian elimination applied only to tight rows of candidate points.
    A = [list(map(F, r)) for r in rows]
    for j in range(3):
        h = next((i for i in range(j, len(A)) if A[i][j]), None)
        if h is None:
            return False
        A[j], A[h] = A[h], A[j]
        for i in range(j + 1, len(A)):
            if A[i][j]:
                q = A[i][j]/A[j][j]
                A[i] = [x - q*y for x, y in zip(A[i], A[j])]
    return True


def clip(extra):
    # Start with the ordered simplex 0 <= x <= y <= z <= 27.
    vertices = {tuple(map(F, pt)) for pt in combinations_with_replacement((0, 27), 3)}
    bounds = [(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 27)]
    for row in [(0, -1, -1, 27)] + extra:
        bounds.append(row)
        values = {v: dot(v, row) + row[-1] for v in vertices}
        candidates = {v for v in vertices if values[v] >= 0}
        # Every new vertex splits a former edge. Use all crossing segments
        # and retain only points with three independent tight inequalities.
        for u, du in values.items():
            for v, dv in values.items():
                if du > 0 > dv:
                    candidates.add(tuple((du*y - dv*x)/(du - dv) for x, y in zip(u, v)))
        vertices = {v for v in candidates if full_rank(
            [w[:3] for w in bounds if dot(v, w) + w[-1] == 0])}
    return vertices


def read_tables():
    # Parse printed TeX first, then compare the independently parsed values.
    tex = (BASE / 'tables.tex').read_text(encoding='utf-8-sig')
    records = []
    for tag, part in re.findall(r'\\begintabledata\{([IV]+)\}(.*?)\\closetabledata', tex, re.S):
        lines = [l.split('&') for l in part.splitlines() if '&' in l]

        def parse(line):
            return [list(map(int, re.findall(r'-?\d+', f))) for f in line]

        masks = parse(lines[0][1:])
        assert len(masks) == 6 and all(all(1 <= n <= 31 for n in ms) and ms for ms in masks)
        rows = []
        for line in lines[1:]:
            coords, den, *weights = parse(line)
            assert len(coords) == 3 and len(den) == 1 and den[0] > 0
            rows.append([coords, den[0], *weights])
        assert tag == ('I', 'II', 'III')[len(records)]
        records.append(dict(masks=masks, vertices=rows))
    assert len(records) == 3
    assert records == json.loads((BASE / 'certificate.json').read_text(encoding='utf-8-sig'))
    return records


def certificates():
    # Each row represents ax+by+cz+constant >= 0.
    x7 = (1, 0, 0, -7)
    z13 = (0, 0, -1, 13)
    extras = [
        [(-1, 0, 0, 7), (0, -1, -1, 24), z13],
        [x7, (0, -1, 0, 8), z13],
        [x7, (0, 1, 0, -8), (0, -1, 0, 11), z13]]
    all_edges = frozenset('xyz')
    atoms = [all_edges - {i} for i in 'xyz'] + [{i} for i in 'xyz']
    total_tests = 0
    for tag, extra, rec in zip(('I', 'II', 'III'), extras, read_tables()):
        vertices = clip(extra)
        assert len(vertices) == len(rec['vertices'])
        layouts = [[{i for i, digit in enumerate(reversed(format(n, '05b'))) if digit == '1'} for n in ms]
                 for ms in rec['masks']]
        comparisons = 0
        for i, j in combinations_with_replacement(range(len(atoms)), 2):
            if atoms[i] | atoms[j] == all_edges:
                for a, b in product(layouts[i], layouts[j]):
                    assert a & b
                    comparisons += 1
        total_tests += comparisons
        maxload = F(0)
        for coords, den, *weights in rec['vertices']:
            pt = tuple(F(n, den) for n in coords)
            vertices.remove(pt)
            columns = weights
            assert len(columns) == len(atoms)
            for w, m in zip(columns, layouts):
                assert len(w) == len(m) and min(w) >= 0
            # Reconstruct the edge sizes and all pairwise intersections directly.
            for e in 'xyz':
                assert sum(sum(c) for atom, c in zip(atoms, columns) if e in atom) == 27*den
                assert sum(sum(c) for atom, c in zip(atoms, columns) if all_edges - {e} <= atom) == coords['xyz'.index(e)]
            loads = [sum(n for w, m in zip(columns, layouts) for n, s in zip(w, m) if i in s)
                   for i in range(5)]
            assert max(loads) <= 21*den
            maxload = max(maxload, F(max(loads), den))
        assert not vertices
        print('Region', tag, len(rec['vertices']), 'vertices,', comparisons,
              'mask pairs, maximum load', maxload)
    print('Total three-edge mask pairs', total_tests)


def point_masks(key, large):
    # A,B1,B2,B3,B4 are a,1,2,3,4. The empty mask is allowed for
    # a point that cannot be an endpoint of any required pair.
    inA = 'a' in key
    inP = {'1', '2'} <= key
    inS = inP and not (key & set('34'))
    inR = inA and {'3', '4'} <= key
    inW = inA and bool(key & set('34')) and not inP
    initial = set()
    if inA:
        initial |= key & set('12')
        if key & set('34'):
            initial.add('3')
    if inP:
        insideQ = {'1'} if large else set()
        # If q<=p, only A-portions can be in Q. If q>p, all A-portions are.
        mayQ = inS and (large or inA)
        outside = not (inS and large and inA)
        adds = ([insideQ] if mayQ else []) + ([{'3'}] if outside else [])
    elif inW:
        adds = [{'1'} if large and inR else set()]
    elif key & set('123'):
        adds = [{i} for i in '12' if i not in key]
        if not large and not {'3', '4'} <= key:
            adds.append({'3'})
    else:
        adds = [set()]
    assert adds
    return {frozenset(initial | extra) for extra in adds}


def five_edges():
    all_keys = set('a1234')
    types = []
    for flags in product((False, True), repeat=5):
        e = {j for j, flag in zip('a1234', flags) if flag}
        if set('1234') <= e or set('a123') <= e:
            continue
        if 'a' in e and e & set('34') and not e & set('12'):
            continue
        types.append(e)
    print('Allowed membership types, including outside and A alone', len(types))
    for large in [False, True]:
        total = pairs = 0
        for e, f in combinations_with_replacement(types, 2):
            if e | f == all_keys:
                pairs += 1
                assert e & set('123') and f & set('123')
                for s, t in product(point_masks(e, large), point_masks(f, large)):
                    assert s & t, (large, e, f, s, t)
                    total += 1
        print('q > p' if large else 'q <= p', pairs, 'pairs of types,', total, 'mask combinations')


def subset_examples():
    # A regression for the cap n = min(n0, c). All 81-subsets of a 122-set
    # have pair minimum 40, hitting number 42, and satisfy the local test.
    assert comb(122, 2) > 8*comb(41, 2)
    assert (14*81 + 26)//27 - 1 > 13*81//27 + 1
    # Independent direct stress test for capped subset and cost.
    cases = 0
    for k in range(3, 501):
        m = 7*k//9 + 2
        c = 13*k//27 + 1
        for n0 in range(m//2, k - c + 1):
            n = min(c, n0)
            for sizeP in range(c, k - n + 1):
                assert n <= sizeP <= 2*n and 18*n >= 7*k
                assert (n0 - n)*27 < k
                assert 2*k - sizeP - 3*n < m - n0
                cases += 1
    print('Exact capped-subset tests k=3..500', cases)

# Exact Fourier-Motzkin elimination. An inequality is (row, strict),
# encoding row . (b,p,d,alpha,beta,u,v,x,y,1) >= 0 (or > 0).
class Expr(tuple):
    """Nine integer coefficients followed by the constant term."""

    def __neg__(self):
        return Expr(-x for x in self)

    def __add__(self, rhs):
        if isinstance(rhs, int):
            return Expr((*self[:-1], self[-1] + rhs))
        return Expr(x + y for x, y in zip(self, rhs))

    __radd__ = __add__

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, rhs):
        return (-self) + rhs

    def __mul__(self, rhs):
        return Expr(x*rhs for x in self)

    __rmul__ = __mul__

    def ge(self, rhs):
        return self - rhs, False

    def gt(self, rhs):
        return self - rhs, True


def feasible(rows):
    # Merge identical normalized rows. Combine each lower bound with every
    # upper bound on the same variable. Either strict bound makes the new
    # inequality strict. Choose a variable minimizing the number of new rows.
    while True:
        seen = {}
        for row, strict in rows:
            if not any(row[:-1]):
                if row[-1] < 0 or (strict and row[-1] == 0):
                    return False
                continue
            g = gcd(*row)
            key = Expr(x//g for x in row)
            seen[key] = strict or seen.get(key, False)
        if not seen:
            return True

        def size(i):
            return sum(k[i] > 0 for k in seen)*sum(k[i] < 0 for k in seen)

        j = min((i for i in range(9) if any(k[i] for k in seen)), key=size)
        rows = [(k, z) for k, z in seen.items() if not k[j]]
        for k, z in seen.items():
            if k[j] <= 0:
                continue
            for r, h in seen.items():
                if r[j] < 0:
                    rows.append((r*k[j] - k*r[j], z or h))


def final_inequalities():
    b, p, d, alpha, beta, u, v, x, y = [
        Expr(int(i == j) for j in range(10)) for i in range(9)]
    w = alpha + beta
    r = u + v
    I = d + alpha + x
    J = d + beta + y
    q = b + w - 21
    two_o = 33 - 2*b
    universal = [b.gt(13), two_o.ge(0), p.ge(0), d.ge(0),
               alpha.ge(u), beta.ge(v), u.ge(0), v.ge(0),
               x.ge(0), y.ge(0), two_o.ge(2*x), two_o.ge(2*y),
               (7 - I - p).gt(0), (7 - J - p).gt(0), (14 - w - r - d).gt(0),
               (7 + two_o).ge(w)]
    assert feasible(universal)
    # It suffices to check q=b+w-21, as the other value 0 is <=21-b.
    assert not feasible(universal + [q.gt(21 - b)])
    # Hall cuts in the small branch. The other restricted demand (no 3)
    # is contained in B3 intersection B4, hence <=27 <28.
    assert not feasible(universal + [(27 - b).ge(14)])
    twice_demand = 4*(27 - b) + two_o - 2*w
    assert not feasible(universal + [twice_demand.gt(2*(49 - b - w))])
    large = universal + [q.gt(p)]
    assert feasible(large)
    first1 = 21 - I - q - v
    second1 = 21 - J - p
    first2 = 21 - J - q - u
    second2 = 21 - I - p
    # Direct failures of the actual capacities in the two orders.
    fails1 = [(27 - b - beta).gt(first1), (27 - b - alpha).gt(second1),
            twice_demand.gt(2*(first1 + second1))]
    fails2 = [(27 - b - alpha).gt(first2), (27 - b - beta).gt(second2),
            twice_demand.gt(2*(first2 + second2))]
    for a, c in product(fails1, fails2):
        assert not feasible(large + [a, c])
    # Test the intermediate estimates in the manuscript too.
    assert not feasible(large + [(I + J + w + r).gt(28)])
    failed_second = large + [fails1[2]]
    for bad in [(4*b - 43).ge(2*v), (8 - alpha - d - v).ge(0),
                (J + beta + u).ge(15), r.ge(b - 7), (2*u).ge(29 - 2*b),
                (2*u).gt(4*b - 43)]:
        assert not feasible(failed_second + [bad])
    print("Exact elimination passed both Hall bounds, all 9 paired order "
          "failures and the intermediate inequalities.")


def four_edges():
    # Test all 16 incidence patterns, including the vertex outside the union.
    # An incidence is a subset of {X,Y,Z,G}. Each membership in a block is
    # a subset of {1,2,3,4}. All variants of a point must be compatible.
    xyz = set('XYZ')
    four = xyz | {'G'}
    atoms = [{j for j, flag in zip('XYZG', bits) if flag}
           for bits in product((False, True), repeat=4)]

    def test(assignments):
        count = maskpairs = 0
        for (u, masks), (v, others) in combinations_with_replacement(assignments, 2):
            if u | v == four:
                assert u and v
                count += 1
                for a, b in product(masks, others):
                    assert a & b, (u, v, a, b)
                    maskpairs += 1
        return count, maskpairs

    # No extra copy means the fourth block initially contains just the
    # common intersection. A duplicate covers a possible oversized group.
    for extra in (None, 'X', 'Y', 'Z'):
        copies = {j: {i} | ({4} if j == extra else set()) for i, j in enumerate('XYZ', 1)}
        assignments = []
        for z in atoms:
            common = z & xyz
            if 'G' in z and len(common) > 1:
                continue
            if common == xyz:
                options = [{1, 2, 3, 4}]
            elif len(common) == 2:
                options = [copies[next(iter(xyz - common))]]
            elif 'G' in z and common:
                options = [{i} for i in copies[next(iter(common))]]
            elif 'G' in z:
                options = [{1}, {2}, {3}, {4}]
            else:
                options = [set()]
            assignments.append((z, options))
        print('Distant triple, extra copy', extra, '(pairs, masks)', test(assignments))
    assignments = []
    for z in atoms:
        common = z & xyz
        member = 'G' in z
        if member and (set('XY') <= z or ('Z' in z and 'Y' not in z)):
            continue
        if common == xyz:
            options = [{1, 2, 3, 4}]
        elif 'X' in z:
            extra = {4} if 'Z' in z else {3} if member else set()
            options = [{1} | extra, {2} | extra]
        elif common == set('YZ'):
            options = [{1, 2}] if member else [{3}]
        elif common == {'Y'} and member:
            options = [{4}]
        elif not common and member:
            options = [{1}, {2}, {3}, {4}]
        else:
            options = [set()]
        assignments.append((z, options))
    print('Mixed triple (pairs, masks)', test(assignments))


def integer_margins():
    # All floors/ceilings in the revised argument are affine on k modulo 54.
    def margins(k):
        m = 7*k//9 + 2
        a = (14*k + 26)//27
        c = k + 1 - a
        ell = (7*k - 1)//27
        s = m - 2*a + c
        # The margins test, in order, feasibility of overlapping cuts,
        # the size of one cut, both transitivity bounds, s > 6N-1,
        # ell-s < N+1, the capacity of two blocks and the initial query
        # for three distant edges, followed by four subset-size bounds.
        # A strict positive integer numerator is checked after subtracting 1.
        return (a - c, m - a, 27*s - k, 27*(2*c - k + s) - k, 9*s - 2*k + 8,
                k + 26 - 27*(ell - s), 2*(m - ell) - k, m - 3*ell,
                m//2 - (7*k + 17)//18, c - (7*k + 17)//18,
                3*((7*k + 17)//18) - k, k - 27*(a - 1 - c) - 1)
    first = [margins(k) for k in range(3, 57)]
    delta = [tuple(y - x for x, y in zip(margins(k), margins(k + 54))) for k in range(3, 57)]
    assert len(set(delta)) == 1 and min(delta[0]) >= 0
    mins = tuple(map(min, zip(*first)))
    assert min(mins) >= 0
    print("All 54 residue classes pass with nonnegative increments.")


def gap_and_bridge():
    from itertools import permutations
    V = [Expr(int(i == j) for j in range(10)) for i in range(9)]
    p, new1, new2 = V[:3]
    # Gap propagation. Caps here are twice the normalized sizes.
    stages = [
        ([p.ge(9), (11 - p).ge(0)], 40 - 2*p, 0*p + 26, None),
        ([p.gt(11), (13 - p).ge(0)], 33 - p, 33 - p, 22),
        ([p.ge(7), (9 - p).gt(0)], 33 - p, 33 - p, 26)]
    for interval, cap1, cap2, known in stages:
        assert feasible(interval)
        assert cap1 + cap2 == 66 - 2*p
        for cap in (cap1, cap2):
            assert not feasible(interval + [(0 - cap).gt(0)])
            assert not feasible(interval + [cap.gt(54 - 2*p)])
            if known:
                assert not feasible(interval + [cap.gt(known)])
        replies = interval + [new1.ge(0), new2.ge(0), cap1.ge(2*new1), cap2.ge(2*new2)]
        if known:
            replies.extend([(9 - new1).gt(0), (9 - new2).gt(0)])
        for x, y, z in permutations((p, new1, new2)):
            ordered = replies + [y.ge(x), z.ge(y)]
            for bad in [y.gt(11), z.gt(13), (y + z).gt(24)]:
                assert not feasible(ordered + [bad])
    # Fourth-edge construction. p,v,w,T are actual intersection sizes.
    # Here r and b stand for the cardinalities r' and b'.
    N, m, a, p, v, w, T, r, b = V
    k = 27*N
    base = [k.ge(3), m.gt(21*N + 1), (21*N + 2).ge(m), a.ge(14*N), (14*N + 1).gt(a),
          (7*N).gt(p), v.gt(13*N), w.ge(v), k.ge(w), T.ge(0),
          (N + 1).gt(T), (p - T).ge(N), (k + T).ge(v + w)]
    # A and B have sizes k-p-v+T and k-p-w+T. The former forces G far from X.
    assert feasible(base)
    assert not feasible(base + [(k - p - v + T).ge(13*N)])
    assert not feasible(base + [(k + T + 14*N).ge(2*m)])
    assert not feasible(base + [(2*k + v + w + T).ge(4*m)])
    for L, choice in [(a, a.ge(k - w + T)), (k - w + T, (k - w + T).ge(a))]:
        chosen = base + [choice]
        assert feasible(chosen)
        assert not feasible(chosen + [(p + L - T).ge(21*N + 1)])
        assert not feasible(chosen + [L.ge(15*N + 1)])
        assert not feasible(chosen + [L.gt(k)])
        # If all of B is excluded, G cannot be close to Y. Otherwise b>0.
        close = chosen + [r.ge(0), (7*N).gt(r), b.ge(0), (r + b).gt(13*N)]
        assert not feasible(close + [(-b).ge(0)])
        occupied = close + [(k - w - m + L).ge(b)]
        assert feasible(occupied)
        for violation in [(w + b).ge(21*N), (v + b).gt(m), (w - r + 7*N).gt(m),
                          (k + T + 2*r).gt(2*m), (2*k + v + w + T).gt(4*m)]:
            assert not feasible(occupied + [violation])
    print('Exact gap propagation and mixed-triple capacities passed')

def transitivity_and_fifth_edge():
    N, c, s, p, t, n0, n, size, m = [
        Expr(int(i == j) for j in range(10)) for i in range(9)]
    k = 27*N
    assumptions = [k.ge(3), c.gt(13*N), s.ge(N), (2*c - k + s).ge(N),
                   s.gt(6*N - 1), (7*N).gt(p), t.ge(0)]
    # For D the portion of Z outside Y left available is <=max(0,k-c-s).
    for free, case in [(0*N, (s + c).ge(k)), (k - c - s, k.ge(s + c))]:
        branch = assumptions + [case, p.ge(c - free)]
        if free == 0*N:
            # This would give p >= c while D and Y are distant.
            assert not feasible(branch)
            continue
        assert feasible(branch)
        assert not feasible(branch + [N.gt(p)])
        # In the query for F the same point may already lie in another cut.
        # It suffices that the union excludes at least min(p,s) points.
        for avoid, order in [(p, s.ge(p)), (s, p.ge(s))]:
            cuts = branch + [order, (p - t).ge(avoid)]
            assert not feasible(cuts + [N.gt(p - t)])
            assert not feasible(cuts + [t.ge(N + 1)])
    # Here size is |P|. The lower bound on n0 uses the integer margin test.
    common = [k.ge(3), m.gt(21*N + 1), c.gt(13*N), (14*N).gt(n0),
              (2*n0).ge(21*N), size.ge(c), k.ge(size + n)]
    for cap, condition in [(n0, c.ge(n0)), (c, n0.ge(c))]:
        branch = common + [condition, n.ge(cap), cap.ge(n)]
        assert feasible(branch)
        for violation in [(n0 - n).ge(N), n.gt(size), size.gt(2*n),
                          (2*k - size - 3*n).ge(20*N - n),
                          (20*N - n).ge(21*N - n0), (21*N - n0).ge(m - n0)]:
            assert not feasible(branch + [violation])
    print("Exact transitivity and fifth-edge inequalities passed.")


if __name__ == '__main__':
    for name in ('paper.tex', 'tables.tex', 'certificate.json'):
        if (BASE / name).is_file():
            print(name, hashlib.sha256((BASE / name).read_bytes()).hexdigest())
    integer_margins()
    gap_and_bridge()
    four_edges()
    transitivity_and_fifth_edge()
    certificates()
    five_edges()
    subset_examples()
    final_inequalities()
