"""Reproduce the exact comparisons for 'Projected traces and prescribed intersections'."""
from math import comb, prod
from fractions import Fraction as Q


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def endpoint():
    k, r = 480, 44
    m, t, d = (3*k + 5*r)//4, 5*k//16, (k+r)//2
    M, D = m-t, d+r-t
    require((M, D, t) == (265, 156, 150), (M, D, t))

    def power(x, y):
        return Q(x**x, y**y * (x-y)**(x-y))

    ratio = power(M, D) * power(t, r) / power(M, r) / power(k+r, r)
    num, den = [prod(i**i for i in v)
                for v in [(221, 44, 480, 150), (156, 109, 524, 106)]]
    require(ratio == Q(num, den), "power identity")
    require(1030*den < 1000*num < 1031*den, "endpoint")
    require(Q(1, 8)*Q(16, 3)**6*Q(5, 16)**4*Q(1, 10)**4 < Q(1, 4)**4,
            "derivative, fourth power")
    require(4**2 > Q(3, 2)**5, "rounding margin")
    print("1.030 < exp(480 F(11/120)) < 1.031, derivative and rounding verified")


def lower(M, r):
    # Fast partial sum, using the recurrence at big endpoints.
    count = 0
    term = 1
    for j in range(r):
        count += term
        term = term*(M-j)//(j+1)
    return count


def parameters(k, n):
    bound = (n+2*k+6)//5
    require(k <= n and 96*n <= 179*k, (k, n))
    m, r = n-k, n-k-bound
    if r < 0:
        require(bound >= m+1, (k, n, "direct"))
        return 0
    t, d = 5*k//16, (k+r+1)//2
    M, D = m-t, d+r-t
    require(4*m >= 3*k+5*r+2 and 120*r <= 11*k-48, (k, n, "hypotheses"))
    require(3*r <= t <= m and r < D <= M-2*r, (k, n, "sizes"))
    require(comb(M, D)*comb(t, r) > comb(k+r, r)*lower(M, r),
            (k, n, "projected count"))
    require(k+d <= 2*bound-1 and 2*d >= k+r, (k, n, "completion"))
    return 1


def sweep(limit):
    total = applied = 0
    for k in range(1, limit+1):
        for n in range(k, 179*k//96+1):
            total += 1
            applied += parameters(k, n)
    print("All pairs through k =", limit, ":", total, "projection checks:", applied)
    for k in (960, 1920, 9600):
        n = 179*k//96
        require(parameters(k, n) == 1, (k, n))
        m = n-k
        r = m-(n+2*k+6)//5
        d = (k+r+1)//2
        require(comb(m, d) <= comb(k+r, r)*lower(m, r),
                (k, "expected failure of earlier test"))
        print("n =", n, "k =", k, "r =", r, "old sufficient test fails, new test passes")


if __name__ == "__main__":
    endpoint()
    sweep(500)
