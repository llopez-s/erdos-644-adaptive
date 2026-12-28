"""Diagnostics for the bounded-error addendum. Standard Python 3.12.

The parameter checks and integer rounding use exact arithmetic. Fourier
integrals below use floating point and are never used as proof bounds.
"""
from cmath import exp, sqrt
from fractions import Fraction as Q
from math import comb, cos, factorial, pi, sin

L = 0.54
RHO = 0.34
ALPHA = pi/L


def parameters():
    x, r = Q(27,50), Q(17,50)
    # Use pi < 22/7 and alternating Taylor bounds for sine and cosine.
    assert Q(22,42) < x
    assert Q(1,3) < r < Q(1,2)
    lo = 1-x*x/2
    hi = lo+x**4/24
    upper_sin = x-x**3/6+x**5/120
    assert upper_sin/lo < Q(2,3)
    y = r*x
    upper_exp = sum(y**i/factorial(i) for i in range(4)) + y**4/(24*(1-y))
    assert upper_exp*(r*hi+upper_sin) < Q(97,100)
    print("Exact parameter bounds passed for 2 delta = 27/50 and rho = 17/50.")


def threshold():
    # The conservative cutoff in Section 4, using rational bounds.
    assert (Q(22,7)/Q(27,50))**2 < 34
    assert (200+32*45)*Q(97,100)**2000 < Q(1,10**10)
    assert Q(97,100)**2*Q(2001,2000) < 1
    assert 100*Q(17,50)**2000 < Q(1,10**10)
    assert 80*(20*656000+200*40)*1000 < 10**13
    # For v >= 40, replace 1 by v/40 and integrate. exp(1) > 2.
    assert 80*Q(64,6*40)*Q(1,2)**75 < Q(1,10**10)
    assert Q(1,1)/(1-1/(3*Q(17,50))) == 51
    assert Q(51,500) < Q(1,2)
    print("Exact estimates at the sufficient cutoff passed.")


def rounding():
    # Test the allocation conditional on a sign error <6.
    labels = [(1,1),(-1,-1),(1,-1)]
    for h in range(4):
        rows = [(x,y,x*y) for x,y in labels[:h]]
        e = [max(sum(row[i]==sign for row in rows) for sign in (-1,1))
             for i in range(3)]
        assert e == [[0,0,0],[1,1,1],[1,1,2],[2,2,2]][h]
        for d in [*range(15,10016), *(5*10**25+i for i in range(9))]:
            for m in (4*d, 4*d+4):
                a = m+h
                r = (4*d+18)//3
                assert 2*(r+4) <= m
                B = 3*m//4+(r+sum(e)+1)//2
                rooms = [B-m//2-e[0], B-m//2-e[1], B-m//2-e[2]-r]
                assert min(rooms) >= 0 and sum(rooms) >= B
                assert 12*B <= 9*a+8*d+60
    print("Exact checks of the conditional integer allocation passed.")


def kernel(t):
    # Closed form of the autocorrelation integral in the paper.
    x = abs(t)
    return ((36-ALPHA**2)*(L-x)*cos(ALPHA*x)
            + (36+ALPHA**2)*sin(ALPHA*x)/ALPHA)/2


def g(h):
    def integral(z):
        return sin(z*L/2)/z if z else L/2
    return (36-h*h)*(integral(h+ALPHA)+integral(h-ALPHA))**2


def coefficients(n, b, levels, steps):
    """Composite Simpson rule separately on [-L,0] and [0,L]."""
    assert steps % 2 == 0
    sums = [0j]*len(levels)
    for k in range(-steps, steps+1):
        t = L*k/steps
        mult = 1 if abs(k) == steps else (4 if k % 2 else 2)
        phase = exp(-1j*b*t)
        A = phase*(cos(t)+1j*b*sin(t))
        B = phase*(b*cos(t)+1j*sin(t))
        factor = mult*kernel(t)
        for i,j in enumerate(levels):
            sums[i] += factor*A**(n-j)*B**j
    return [v*(n**0.5)*L/(3*steps) for v in sums]


def expansion():
    worst = 0.0
    for n in (1, 2, 5, 10):
        for b in (-1/3, -0.07, 0, 0.25, 1/3):
            values = coefficients(n, b, range(n+1), 1024)
            for m in range(n+1):
                # m of the signs are positive.
                def level(j):
                    return sum((-1)**i * comb(n-m,i)*comb(m,j-i)
                               for i in range(j+1))
                lhs = n**0.5*(1+b)**m*(1-b)**(n-m)*g(2*m-n-n*b)
                rhs = sum(level(j)*v for j,v in enumerate(values))
                worst = max(worst, abs(lhs-rhs))
    print("Floating point expansion, largest absolute discrepancy", format(worst, ".3g"))
    assert worst < 1e-7


def samples():
    # Spot checks at fixed levels only. No claim about a threshold.
    C = (2*pi)**0.5*kernel(0)
    for n in (64, 1024, 16384, 262144):
        levels = (0, 1, 2, 5, 12)
        errors = []
        for b in (0, 1/3, RHO*1j, RHO*exp(0.7j)):
            values = coefficients(n, b, levels, 4096)
            errors.extend(abs(v-C*b**j/sqrt(1-b*b)) for v,j in zip(values,levels))
        print("N =", n, "largest sampled absolute error", format(max(errors), ".5g"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parameters()
    threshold()
    rounding()
    expansion()
    samples()
