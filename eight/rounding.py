"""Integer audit for the 7/9 bound. Use only Python's standard library."""
from fractions import Fraction
from math import ceil, floor


def costs(k):
    n = Fraction(k, 27)
    m = floor(21*n) + 2
    c = floor(13*n) + 1
    a = k + 1 - c
    s = m - (2*a - c)
    return m, c, a, s


def margins(k):
    n = Fraction(k, 27)
    m, c, a, s = costs(k)
    return {
        "first budget": s-n,
        "forced overlap": 2*c-k+s-n,
        "strict exclusion": s-6*n+1,
        "overlap feasible": a-c,
        "large class query": m//2-ceil(21*n/2),
        "two split blocks": 2*m-(42*n+1),
        "four blocks": 4*m-(83*n+2),
    }


def regression():
    # A previous draft used an additional ceil(28k/137) exclusions.
    # Four disjoint groups of k/2, in consecutive pairs, make the two
    # old cuts overlap in at most k/2. Their cost really is excessive.
    for k, expected in ((6, 7), (10, 10)):
        n = Fraction(k, 137)
        a = ceil(70*n)
        groups = [set(range(i*k//2, (i+1)*k//2)) for i in range(4)]
        x, y, z = (groups[i] | groups[i+1] for i in range(3))
        assert k//2 <= a <= k
        assert ceil(28*n) <= len(z-y) and not (z-y) & x
        old = 2*a - len(x & y) + ceil(28*n)
        assert old == expected and old > floor(107*n) + 2
        # The two *new* simultaneous cuts and the new extra cut fit.
        assert min(margins(k).values()) >= 0


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    regression()
    increments = (42, 26, 28, 12)
    sample = range(3, 57)
    for k in sample:
        # Floors/ceilings shift by integers after k increases by 54.
        assert tuple(u-v for u, v in zip(costs(k+54), costs(k))) == increments
        for name, value in margins(k).items():
            assert value >= 0 and (name != 'strict exclusion' or value > 0), (k, name, value)
            assert margins(k+54)[name] >= value, (k, name)
    print("PASS integer costs, k = 3..56 and shifts by 54. Old failures at k = 6, 10 detected.")
    print("Smallest margins", {key: str(min(margins(k)[key] for k in sample)) for key in margins(3)})


if __name__ == "__main__":
    main()
