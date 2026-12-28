"""Exact algebra and bounded integer regressions for the rounding argument.

Vector equalities below are polynomial identities in free real coordinates.
Exhaustive integer loops are diagnostics, not proofs beyond their ranges.
"""

from fractions import Fraction
from itertools import product
from math import ceil
import unittest

from independent_check import K, f, P, Q, T, U, Lambda, H, H2, C, Numerics


def symbols(names):
    algebra = Numerics()
    return tuple(map(algebra.fresh, names.split()))


class ArithmeticIdentities(unittest.TestCase):
    def test_constants_and_small_cases(self):
        c = Fraction(T, K)
        self.assertEqual(c, Fraction(5, 6))
        self.assertEqual(Fraction(637, 764) - c, Fraction(1, 2292))
        self.assertEqual(Fraction(61, 73) - c, Fraction(1, 438))
        self.assertEqual([ceil(438*r)+1 for r in (c, Fraction(637, 764), Fraction(61, 73))],
                         [366, 367, 367])
        self.assertEqual((K-6*f, 3*Q-T, K-3*f, 3*K-2*T), (0, 7, P, H2))
        self.assertEqual((2*f, H, 3*T, 4*T), (2, 7, 15, 20))
        for k in range(1, 7):
            self.assertEqual(k//3, (7*k)//18)
        self.assertGreaterEqual(7*(K-T), K)  # ceil(Tk/K)+1 <= k from here on
        self.assertLess(Fraction(4, 27), 1)

    def test_dual_prices_c3(self):
        x, y, z, Y = symbols("x y z Y")
        sizes = (x, z, Y, y-Y, K-x-z, K-x-y)
        masks = ("1/23", "12", "13", "13/23", "12/3", "1/2")
        table = {
            "001": y-T, "010": z-T, "100": z+Y-T,
            "011": y-x-Q, "101": y+Y-Q, "110": 2*z-Q,
            "111": z+y-x-P, "112": 2*y-2*x-Lambda,
            "121": 2*z+y-x-2*Q, "211": 2*z+y+Y-2*Q,
        }
        for ray, target in table.items():
            prices = list(map(int, ray))
            cost = -T*sum(prices)
            for size, choices in zip(sizes, masks):
                price = min(sum(prices[int(j)-1] for j in choice)
                            for choice in choices.split("/"))
                cost += price*size
            self.assertEqual(cost, target, ray)

    def test_second_query_and_c4(self):
        x, y, z, Y, Z, V, b = symbols("x y z Y Z V b")
        D, d = K-x-y, V+Z
        mu, kappa = y-Q//2, z+f-x
        self.assertEqual(x+(K-y-z)+mu+kappa, x-x+T)
        self.assertEqual(z-kappa, x+f-Q//2)
        # In the first branch insert d' <= f+Y, i' <= x+Y+Z-T.
        self.assertEqual(y+z+V+(f+Y)+(x+Y+Z-T)+D, 2*f+z+d+2*Y)
        # Second branch, when the residual cut exceeds the private supply.
        cut = f+z+V-x-Y
        self.assertEqual((T-x-Y-Z)-cut, Q-z-d)
        self.assertEqual(Q-2*Y-cut, x+P-z-V-Y)
        self.assertEqual(x+P-(z+V+Y+cut-(D-b+Y)),
                         2*x+Lambda+D-b+Y-2*(z+V))

    def test_extra_query(self):
        x, y, z, Y, Z, V, b = symbols("x y z Y Z V b")
        d = V+Z
        eps, D = H2-x-b-d, K-x-y
        tx, ty = x-y+z-f, 2*y-Q
        sup = f+x+ty
        sigma = x+y+z
        self.assertEqual(sigma-tx-ty, x-x+T)
        self.assertEqual(D+tx+ty, z+f)
        self.assertEqual(K-x-z+tx, T-y)
        self.assertEqual(3*K-sigma+2*(tx+ty), 3*T+sigma-H)
        self.assertEqual(K-(T-x)+ty, sup)
        # Compare each capacity to the independently simplified C9 residuals.
        self.assertEqual(T-sup-eps, b+d-2*y)
        self.assertEqual(Q-2*(sup-Q+y), 2*(6-sup-y))
        second = 2*(ty+b-Y)+(D-b+Y)+(K-b-d)
        third = 2*tx+(D-b+Y)+(K-x-z-V)
        self.assertEqual(Q-second, d-3*y+x+Y)
        self.assertEqual(Q-third, b+V-6+3*y-z-Y)
        self.assertEqual(2*Q-(sup+f+z+K-x-b), b-2*y-z+4)
        self.assertEqual(2*Q-(sup+T-y+K-x-d), d-y)
        self.assertEqual(2*Q-(2*sup+K-b-d), b+d-2*sup+2)

    def test_colour_demands(self):
        # Use a common vector space with distinct column indices.
        data = symbols("p1 p2 p3 h1 h2 h3 a1 a2 a3 xi extra")
        p, h, a, xi, extra = data[:3], data[3:6], data[6:9], data[9], data[10]
        eps = H2-sum(p)
        union, m = 3*K-sum(p), T+xi+extra
        zeta = union-2*m
        q = [K-sum(p)+pi for pi in p]
        s = sum(h)+sum(a)
        beta = [p[i]-2*h[i]-sum(a)+a[i] for i in range(3)]
        self.assertEqual(union, 2*T+eps)
        self.assertEqual(sum(q), Lambda+2*eps)
        self.assertEqual(sum(q)+sum(beta)-3*zeta, 2*(T-eps+xi-s)+4*xi+6*extra)
        for i, j, k in ((0,1,2), (1,2,0), (2,0,1)):
            wi = a[i]+h[j]+h[k]
            self.assertEqual(q[i], p[i]-2*f+eps)
            self.assertEqual(q[j]+q[k], Q+eps-p[i])
            self.assertEqual(p[i]+zeta, 2*(K-m)+q[i])
            self.assertEqual(q[j]+q[k]+beta[i]-zeta,
                             Q+2*xi-(2*h[i]+a[j]+a[k])+2*extra)
            self.assertEqual(sum(q)+beta[j]+beta[k]-2*zeta,
                             2*Q+4*xi-(s+wi-h[i]+q[i])+4*extra)
            self.assertEqual(s+wi-h[i]+q[i], 2*wi+a[j]+a[k]+q[i])

    def test_rounded_caps_and_weighted_losses(self):
        (v, w, c1, c2, c3, A, B, ell, up, lam2, lam3, xi, p, eps,
         i1, j2, j3, min_t_i1, y) = symbols(
             "v w c1 c2 c3 A B ell up lam2 lam3 xi p eps i1 j2 j3 min_t_i1 y")
        # Here A, B, ell, up, lam2 and lam3 are in the same units as xi.
        # up is the nonnegative part of the change to v, ell its negative part.
        private = (c1, c2, c3)
        cuts = (T-sum(private)-v-w, v, w)
        diff = (A, up-ell, B)
        loss = (A-A, lam2, lam3)
        db = [a+d for a, d in zip(cuts, diff)]
        cb = [a-d for a, d in zip(private, loss)]
        # Each expression is nonnegative by ell <= B, ell+lam <= xi.
        residual = (B-ell+up, A+B+xi-lam2, A+up+xi-ell-lam3)
        for i, j, k in ((0,1,2), (1,2,0), (2,0,1)):
            delta = private[j]+private[k]
            cap = f+cuts[i]+delta+(0 if i == 0 else xi)
            self.assertEqual(cap-(K-db[j]-db[k]-cb[i]), residual[i])
            rounded_single = 2*(p-db[i])+Q+eps-p-cb[j]-cb[k]
            self.assertEqual(Q+2*xi-rounded_single,
                             2*cuts[i]+delta-p-eps+2*xi+2*diff[i]-loss[j]-loss[k])
        for i, j in ((1,2), (2,1)):
            pair = 2*K-p-db[0]-2*db[j]-cb[0]-cb[i]
            upper = 2*K-p-cuts[0]-2*cuts[j]-c1-private[i]+2*xi
            self.assertEqual(upper-pair, 2*xi+A+2*diff[j]-loss[i])
        gain = y-f-eps-j2-j3+c2+c3+min_t_i1-i1
        available = i1+j2+j3-cb[1]-cb[2]-min_t_i1
        self.assertEqual(y-f-eps-gain+xi-available, xi-lam2-lam3)

    def test_all_pair_tests(self):
        (alpha, other, c1, ci, cj, p, eps, y, u, gain, hi, xi, M, w1) = symbols(
            "alpha other c1 ci cj p eps y u gain hi xi M w1")
        delta = c1+cj
        qi = p-2*f+eps
        wi = f+alpha+delta+xi
        t = T-alpha-other-c1-ci-cj
        target = 2*Q+4*xi
        priv = Lambda+2*eps-delta+xi
        # The three direct tests leave at least xi, 2 xi, 3 xi respectively.
        self.assertEqual(target-(2*wi+priv), Q-2*eps-2*alpha-delta+xi)
        self.assertEqual(target-(T-eps+xi+wi-hi+qi), Q-p-alpha-delta+hi+2*xi)
        # For the first colour use the marked-double cancellation, retaining
        # the two private traces from the earlier edge and charging their cuts.
        j2, j3, delta1 = ci, cj, c1
        cap1 = Q+y-p-eps-j2-j3+delta1
        trace_without_h1 = K-u+j2+j3-delta1+xi
        self.assertEqual(target-(trace_without_h1+w1+qi), cap1-w1+u-y+3*xi)
        self.assertEqual(cap1-(f+alpha+delta1), P+y-p-eps-j2-j3-alpha)
        self.assertEqual(target-(trace_without_h1+M+qi), cap1-M+u-y+3*xi)
        # If cb fails, these two upper bounds for its excess must be positive.
        trace = T-eps+y-u-gain+xi
        ei = alpha+delta+p-Q
        self.assertEqual(trace+wi-hi+qi-target, y+ei-gain-u-hi-2*xi)
        joint = 2*K-p-(t+2*other+c1+ci)+2*xi
        self.assertEqual(trace+joint+qi-target-w1,
                         y-gain+alpha-other+2*f+cj-xi-u-w1)
        self.assertEqual(ei+K-p-other-c1, alpha-other+2*f+cj)

    def test_choice_identities(self):
        i1, j1, j2, j3, eps, y, eta, t, c2 = symbols("i1 j1 j2 j3 eps y eta t c2")
        gamma = i1+j2+j3+eps-y+f
        rho = y-f-eps-j2-j3+eta
        self.assertEqual(rho, i1-gamma+eta)
        self.assertEqual(rho+t-i1, t-gamma+eta)
        self.assertEqual(T-j1-c2-(C-c2), K-U-j1)
        self.assertEqual(2*(C-c2)+c2, 2*C-c2)


class IntegerDiagnostics(unittest.TestCase):
    def test_rounding_residues(self):
        # Adding a whole number to any input commutes with the four operations
        # below. Thus it suffices to vary residues for each tested denominator.
        def one(d, t, v, w, lam):
            ceiling = lambda x: d*((x+d-1)//d)
            cap = ceiling(t+v+w+lam)+d
            tp, wp = ceiling(t), ceiling(w)
            vp = min(ceiling(v), cap-tp-wp)
            loss = max(0, v-vp)
            self.assertGreaterEqual(vp, d*(v//d))
            self.assertGreaterEqual(vp+wp, v+w)
            self.assertLessEqual(tp+wp+vp, cap)
            self.assertLess(loss, d)
            self.assertLessEqual(loss, wp-w)
            self.assertLessEqual(loss+lam, d)
            self.assertLessEqual(2*loss+lam, 2*d)
            return int(loss != 0)

        losses = 0
        for d in range(1, 13):
            for args in product(range(d), repeat=4):
                losses += one(d, *args)
        # Every possible phase of Tk/K, with exact, near-integral, and middle
        # values of both ceiling errors and the one private fractional count.
        for k in range(1, K+1):
            for t, w, lam in product((0, 1, K//2, K-1), repeat=3):
                v = (T*k-t-w-lam) % K
                losses += one(K, t, v, w, lam)
        self.assertGreater(losses, 0)

    def test_two_colour_supply_realisation(self):
        for size in range(16):
            for marked, v in product(range(size+1), repeat=2):
                assigned_unmarked = max(0, v-marked)
                assigned_marked = max(0, marked-v)
                self.assertLessEqual(assigned_unmarked, size-marked)
                self.assertLessEqual(assigned_marked, marked)
                self.assertEqual(assigned_unmarked-assigned_marked, v-marked)
                self.assertEqual((size-marked-assigned_unmarked) -
                                 (marked-assigned_marked), size-v-marked)

    def test_integral_flow_on_small_supplies(self):
        for a, b, c in product(range(4), repeat=3):
            total = a+b+c
            supplies = [(y+z, x+c-z, a-x+b-y) for x in range(a+1)
                        for y in range(b+1) for z in range(c+1)]
            for i, j, k in product(range(total+2), repeat=3):
                feasible = any(s >= i and t >= j and u >= k for s, t, u in supplies)
                criterion = i <= b+c and j <= a+c and k <= a+b and i+j+k <= total
                self.assertEqual(criterion, feasible)

    def test_parity_loading_including_negative_thresholds(self):
        for zeta in range(-10, 11):
            for excess in product(range(10), repeat=3):
                if sum(excess) % 2:
                    continue
                balances = [zeta+d-2*(d//2) for d in excess]
                slack = sum(balances)-3*zeta
                self.assertIn(slack, (0, 2))
                # With K'=2m+zeta, marked-m=(zeta-sum(balances))/2.
                marked_minus_m = (zeta-sum(balances))//2
                self.assertLessEqual(marked_minus_m+max(balances), 0)


if __name__ == "__main__":
    unittest.main()
