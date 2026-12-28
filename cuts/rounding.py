"""Verify the cut rounding rule in the trace lemma by exact affine tests.

Only fractional parts matter. Every case in which taking ceilings costs
too much lives in a simplex cut in half by x_down <= x_other. Its vertices
are given in vertices(). Testing affine inequalities there covers every
denominator, and includes either way of breaking a tie.
"""
from fractions import Fraction
from itertools import combinations, product


def vertices(support, down, other):
    """Vertices in six coordinates (three double, three private).

    For x>=0 with sum(x)<=1 and x_down<=x_other, put weights
    2*x_down on the midpoint, x_other-x_down on e_other, x_i on each
    remaining e_i, and 1-sum(x) on zero. This also proves sufficiency.
    """
    yield (0,) * 6
    for i in support:
        if i != down:
            yield tuple(int(j == i) for j in range(6))
    yield tuple(Fraction(int(j in (down, other)), 2) for j in range(6))


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    count = overflow = branches = checked = 0
    for flags in product((0, 1), repeat=6):
        # The first private cut is integral. At most one other is fractional.
        if flags[3] or flags[4] + flags[5] > 1:
            continue
        support = [i for i, flag in enumerate(flags) if flag]
        n = len(support)
        for extra in range(int(n > 0), n + 1):
            # ceil(sum(fractional parts)) = extra. For n>0 all these
            # extras occur, e.g. by taking n equal fractional parts.
            count += 1
            if n <= extra + 2:
                # Taking ceilings increases all the required expressions.
                continue
            overflow += 1
            assert n == 4 and extra == 1
            private = support[-1] - 3
            options = [i for i in range(3) if i != private]
            for down, other in (options, options[::-1]):
                branches += 1
                increments = tuple(f * int(i != down) for i, f in enumerate(flags))
                assert sum(increments) <= extra + 2
                for x in vertices(support, down, other):
                    checked += 1
                    assert sum(x) <= 1 and x[down] <= x[other]
                    # The error is actual count minus requested real count.
                    error = [a-b for a, b in zip(increments, x)]
                    d, c = error[:3], error[3:]
                    assert min(c) >= 0
                    assert all(d[i]+d[j] >= 0 for i, j in combinations(range(3), 2))
                    assert all(2*d[i]+sum(c)-c[i] >= 0 for i in range(3))
                    assert d[0]+2*d[1]+c[0]+c[2] >= 0
                    # Floor rounding still covers any integral lower bound.
                    assert all(x[i]+d[i] >= 0 for i in range(3))
    assert (count, overflow, branches, checked) == (53, 2, 4, 20)
    print("PASS.", count, "fractional patterns,", overflow, "overflows,",
          branches, "choices including ties,", checked, "vertex tests.")


if __name__ == "__main__":
    verify()
