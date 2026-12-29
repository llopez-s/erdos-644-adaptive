"""Integer and fractional calculations for 'Reallocating queries in a transversal bound'."""
from fractions import Fraction


def require(test, *why):
    if not test:
        raise ArithmeticError(why)


def rounding():
    for a in range(4):
        row = []
        for q in range(3):
            s = (9*a+8*q+3)//12+1
            row.append(s)
            n = int(a == 3)
            v0, w0 = 2*s-a-q-2*n, 2*s-2*a-q+2*n
            require(s >= a and 2*s >= a+(a+1)//2+1+q, a, q)
            require(v0 >= max(1, q-2*n) and w0 >= max(q, 2*n), a, q)
        print("a =", a, "minimum s:", row)


def parameters(limit):
    splits = changes = cases = 0
    for k in range(1, limit+1):
        K, a = divmod(k, 4)
        l, H, n = k//2, (k+1)//2, int(a == 3)
        for b in range(k+1):
            D, q = divmod(b, 3)
            L, M = l-D, H+D
            for B in range((9*k+8*b+3)//12+1, k+1):
                cases += 1
                s = B-3*K-2*D
                t1, t2, t3 = B-M, B-H, M+H-B
                require(min(t1, t2, t3) >= 0 and t1 <= L and t1+t2+t3 == B, k, b, B)
                e = H-L
                require(t3 >= e and B-L >= t1+e and H-(L-t1) == t1+e, k, b, B)
                # f denotes |F intersect A| under the gap hypothesis.
                for f in range(M+1):
                    a2, a3 = (f+1)//2, f//2
                    a0, a1 = H-a2, l-a3
                    require(min(a0, a1, a2, a3) >= 0, f)
                    require(max(a0+a3, a1+a2)+t3+b <= B, k, b, B, f)
                    require(B-t1-a2-a3 == k-L-f, f)
                    splits += 1
                # Check every intersection j, with the actual final capacities.
                for j in range(b+1):
                    c = min(D+n, j//2)
                    v, w = 2*c+2*s-a-q-2*n, 2*D-2*c+2*s-2*a-q+2*n
                    a3 = K+n-c
                    a2, a1 = L-a3, H-a3
                    a0 = l-a2
                    require(min(a0, a1, a2, a3, v, w, K-D) >= 0, k, b, B, j)
                    require(a0+a1+a2+a3 == k and a3 >= K-D and a1 >= L-K+D, j)
                    space = (B-a0-a3-t3+e, B-a1-a2-t3+e, B-a2-a3-t1-e)
                    require(space == (b+v, b+w, D), space)
                    require(max(0, j-v)+max(0, b-j-w) <= D, k, b, B, j)
                    changes += 1
    print("Triples (k,b,B):", cases, "gap splits:", splits, "reallocations:", changes)


def fractional(limit):
    checked = 0
    for k in range(1, limit+1):
        for B in range(1, k+1):
            for b in range(k-B+1):
                if 12*B > 9*k+8*b+3:
                    continue
                # Minimal u permitted by the exterior inequality. Clearing
                # its positive denominators tests the integer bound on tau.
                den = k-b
                require((12*B+8*den)*(B+1) <= (17*k+15)*B+8*den, k, B, b)
                checked += 1
    alpha = Fraction(5, 6)
    result = 1+8*alpha/(17-12*alpha)
    require(result == Fraction(41, 21), result)
    print("Finite fractional tests:", checked, "limiting threshold:", result)


if __name__ == "__main__":
    rounding()
    parameters(120)
    fractional(240)
