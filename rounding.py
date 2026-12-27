"""Finite stress tests of the query sizes in the article. No solver required.

The range is an outer approximation. Tested profiles need not come from real
families. The proof for unbounded k is the rounding argument in the article.
"""

import argparse


def ensure(ok, data):
    if not ok:
        raise ValueError(f"failed size test at {data}")


def up(a, b=111):
    return -(-a // b)


def test(maximum):
    profiles = shifts = bridges = waste = 0
    for k in range(1, maximum+1):
        # Lowercase x,y,z etc. are point counts. A unit in the paper
        # equals k/37 points. Quantities with suffix 111 are 111 times
        # a point count. This clears denominators of both U and N.
        cap = up(31*k, 37)+1
        floor6 = 6*k//37
        for y in range(13*k//37+1, 43*k//111+1):
            for x in range(y, (43*k-37*y)//74+1):
                D = k-x-y
                N111 = 129*k-111*(x+y)
                M111 = 129*k-222*y
                U111 = 50*k
                if max(M111, N111) <= U111:
                    # Endpoints for s and every possible integer q_W < U-N.
                    diff = U111-N111
                    for s111 in list(range(0, diff, 111))+[diff]:
                        cut = up(s111)
                        for p, r in ((x, y), (y, x)):
                            A111 = 111*r-18*k
                            if s111 > A111:
                                continue
                            bridges += 1
                            exclusive = up(A111)-cut
                            first = k-r+1
                            e_left = k-p-exclusive
                            ensure(0 <= exclusive <= k-p and first >= p, (k,x,y,s111))
                            ensure(first+exclusive+cut == cap, (k,x,y,s111))
                            ensure(e_left <= up(U111), (k,x,y,s111))
                            ensure(min(111*e_left, M111) <= min(N111+s111, M111),
                                   (k,x,y,s111))
                            # The sum of the two trace bounds is piecewise
                            # linear in the side. Check it at all breakpoints.
                            for side111 in (0, 111*k, 111*exclusive, A111-s111):
                                new = max(0, side111-111*exclusive)-111*cut
                                old = max(0, side111-A111+s111)-s111
                                ensure(new <= old, (k,x,y,s111,side111))
                            if first+cut+up(A111-s111) > cap:
                                waste += 1
                for z in range(x-(6*k-1)//37, x+y-19*k//37):
                    profiles += 1
                    keep_g, keep_i = z+floor6-x, z+floor6-y
                    ensure(0 <= D < x and 0 <= keep_g <= keep_i <= z, (k,x,y,z))
                    ensure(y+D+z-keep_g+1 == x+D+z-keep_i+1 == cap, (k,x,y,z))
                    # Include even equality in the relaxed upper bound on ell.
                    for shift in range(y-up(13*k, 37)+1):
                        shifts += 1
                        cut_x = D+max(shift, 1)
                        cut_z = x-floor6-shift
                        if not (cut_x <= x and keep_g <= cut_z <= z
                                and y+cut_x+cut_z <= cap):
                            raise ValueError((k,x,y,z,shift))
    print(f"PASS. k=1..{maximum}, {profiles} profiles, {shifts} choices for F.")
    print(f"{bridges} bridge budgets tested, including {waste} where separate ceilings waste a point.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=740)
    limit = parser.parse_args().max_k
    if limit < 1:
        parser.error("--max-k must be positive")
    test(limit)
