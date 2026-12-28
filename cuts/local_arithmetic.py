"""Selected local arithmetic implications from the proof, checked with Z3.

Each test uses the local hypotheses in the argument. In particular these
checks do not supply a proof that a configuration satisfies the hypotheses.
"""

from z3 import And, If, Implies, Not, Or, Reals, SolverFor, is_false, unsat

from z3 import RealVal, Real, sat
K, f = Real('K'), RealVal(1)
T, Q, P, L = [K-j*f for j in range(1,5)]
H = K+f
U = 2*Q/3
x, y, z, p, q, r, h, a, b, d, c, j, w, g, alpha, s = Reals("x y z p q r h a b d c j w g alpha s")


def pos(a):
    return If(a > 0, a, 0)


def mm(a, b):
    return If(a > b, a, b)


def m(a, b):
    return If(a < b, a, b)


count = 0


def verify(label, hyps, *claims):
    global count
    test = SolverFor("QF_LRA")
    test.add(K>=6*f,K<=31*f/5,*hyps)
    test.add(Not(And(*claims)))
    result = test.check()
    if result != unsat:
        print(label, result, test.model())
        for i, cl in enumerate(claims):
            if is_false(test.model().eval(cl)):
                print("failed", i, cl)
        raise AssertionError
    count += len(claims)


def row1(p, q, r, h, a, b, d, T=T):
    return And(q + h + b <= T, r + h + d <= T, p + a <= T, K + p + 2 * h + b + d <= 3 * T)


def row2(p, q, r, h, a, b, d, T=T):
    return And(
        q + r + h + d <= T,
        p + a <= T,
        q <= T,
        K + p + h + d <= 2 * T,
        2 * q + r + h + d + b <= 2 * T,
        K + p + q + h + d + b <= 3 * T,
    )


def row3(p, q, r, h, a, b, d, T=T):
    return And(r + h + d <= T, p + a <= T, q + b <= T, K + p + h + d <= 2 * T)


def row4(p, q, r, h, a, b, d, T=T):
    return And(
        p + a <= T,
        r + h + b + d <= T,
        q + r + 2 * h + 2 * b + d <= 2 * T,
        K + p + 2 * h + 2 * b + d <= 3 * T,
    )


def valid(p, q, r, h, a, b, d):
    return [
        p >= 0,
        q >= 0,
        r >= 0,
        h >= 0,
        a >= 0,
        b >= 0,
        d >= 0,
        h <= p,
        a <= K - q - r,
        b <= K - p - r,
        d <= K - p - q,
        h + a + b + d <= K,
    ]


sig = p + q + r
t = T + alpha
terms = valid(p, q, r, h, a, b, d) + [
    alpha >= 0,
    p <= U + alpha,
    p <= Q,
    p > f,
    p >= q,
    q >= r,
    2 * q <= Q,
    sig < mm(T, 2 * p + f),
    h <= pos(sig - T),
    Implies(sig <= T, b <= f + q),
]
verify("middle initial", terms, h + q + b <= T, h + r + d <= T)
verify("middle row I", terms + [h > 0, p + a <= t], row1(p, q, r, h, a, b, d, t))
ell = p + a - t
verify(
    "middle duplicated",
    terms + [ell > 0],
    ell <= a,
    sig + h + b + d + 2 * ell <= 2 * t,
    K + 2 * p + h + b + d + ell <= 3 * t,
)
for Q0, R0, B0, D0 in ((q, r, b, d), (r, q, d, b)):
    verify(
        "middle overflow",
        terms + [ell > 0, h + Q0 + B0 + ell > t],
        D0 < p + Q0 - Q - 2 * alpha,
        p + R0 + D0 <= t,
        2 * p + R0 + D0 + a <= 2 * t,
        K + 2 * p + h + B0 + D0 <= 3 * t,
    )
lo = H - 2 * p
terms = [p > U, p >= q, q >= r, r >= 0, q <= lo]
verify(
    "lexicographic large",
    terms + [p >= P + q],
    lo <= 7*f-K,
    p + 2 * lo <= T,
    2 * p + f + 2 * lo <= 2 * T,
    5 * p + 2 * f + 2 * lo + 2 * m(lo, p - P) <= 4*T,
)
verify(
    "lexicographic small",
    terms + [p < P + q, a >= p, a <= H - p - q, h + b <= K - a, Implies(p >= P, h + b <= lo)],
    K - p + r < T,
    h + q + b <= T,
    2 * p + a <= 2 * T,
    K + 2 * p + h + b <= 3 * T,
)
mini = [x >= y, 2 * y > Q, 2 * x + y <= H, z >= 0, z < x + y - P]
M = H - 2 * y
S0 = (2*f) - pos(U - M)
V = H - p - U
n = K - p
verify(
    "band",
    mini + [M < U, S0 < p, p <= (2*f), b >= y, d >= y, b <= M, d <= V],
    V > 0,
    V <= U,
    M + V <= T,
    b + U >= n,
    d + V >= n,
    p + b + d <= H,
    3 * K + p + b + d - 2 * T <= 3 * T,
)
g = z + f - x
verify(
    "G nonpositive",
    mini
    + [g <= 0, c >= x, c <= H - x - y, h >= 0, h < y + c - P, h + a <= K - x, a <= K - x - z],
    If(y + z + h <= T, row2(x, y, z, h, c, a, 0), row3(x, y, z, h, c, a, 0)),
)
rg = mini + [g > 0]
verify("range", rg, x + y < K, 2 * x < 5*f, 3*y <= H, y > L, 3*z < 11*f-K)
D = K - x - y
ell = pos(h - D)
verify("F budget", rg + [h >= 0, h < (4*f) - x], D < x, ell < y - L, 2 * g + ell < z)
verify(
    "F total",
    rg + [h >= 0, h < (4*f) - x, p >= x, p <= H - x - y + ell, q >= 0, q < x, q <= x-ell],
    p + q + y <= H, p < Q, p+y-P<2*f,
)
for l, r0 in ((x, y), (y, x)):
    inner = rg + [
        h >= 0,
        h < (4*f) - l,
        c >= l,
        c <= H - x - y,
        r0 + z + h <= T,
        c + r0 + z - L <= Q,
        a >= 0,
        b >= 0,
        a <= K - r0 - z,
        b <= z + f,
    ]
    verify(
        "J first",
        inner + [a >= y, b < r0 + a - P, 0 <= j, j <= b, w <= K - l - z],
        row3(l, r0, z, j, a, w, b - j),
    )
    verify(
        "J second",
        inner + [b >= l, a < r0 + b - P, j >= 0, j <= a, w <= K - a - b],
        If(r0 + h + a <= T, row2(c, r0, h, j, b, w, a - j), row3(c, r0, h, j, b, w, a - j)),
    )
    verify(
        "C3",
        rg + [b >= 0, r0 + b <= Q],
        z + b <= T,
        2 * z <= Q,
        z + r0 <= l + P,
        2 * r0 <= 2 * l + L,
        b + 2 * z + r0 <= 2 * Q,
    )

p = c
q = x
r = w
h0 = mm(2 * p - Q, p + q + r - T)
j0 = h0 + K - p - q
c0 = Q - p
w0 = mm(y, P - q + c0)
a0 = 2 * w0 + pos(c0 - h0)
base = rg + [
    p >= y,
    p <= H - x - y,
    q >= y,
    r >= 0,
    r < x + p - P,
    r < y,
    q <= U,
    j0 < y,
    p + q <= P + y,
    2 * q + r <= Q + y,
    r + f <= w0,
    q + r + 2 * f <= a0,
    p + 3 * f <= a0,
]
verify("small trace", base, h0 >= 0, h0 <= p, q + r + p - h0 + pos(K - q - r - (T - p)) <= T)
C = h + d
base = base + valid(p, q, r, h, a, b, d) + [h <= h0, a <= T - p, a >= y, C <= (2*f), C < q + a - P]
verify(
    "small trace II-IV",
    base,
    If(
        C <= c0,
        If(q + r + C <= T, row2(p, q, r, h, a, b, d), row3(p, q, r, h, a, b, d)),
        row4(p, q, r, h, a, b, d),
    ),
)
# Query for W and the two-block comparison with C.
g0, ext, span, Y, Z, V, ell, delta, i, vB, vE = Reals("g0 ext span Y Z V ell delta i vB vE")
for l, r0 in ((x, y), (y, x)):
    u = K-r0-z
    mu = r0-Q/2
    avail = T-l-u-mu
    lam = m(m(pos(avail-span), Q-h-l), ext)
    om = pos(span-avail)
    verify("local query", rg + [h>=0,h<4*f-l,g0>=0,g0<=z+f-l,span>=g0,ext>=0],
           0<=mu, mu<=r0, avail>=g0, avail<=z, lam>=0, lam<=ext, lam<=Q-h-l,
           avail-lam>=g0, avail-lam+om>=span)
    data = rg + [0<=Y,Y<=Q/2,Y<=b,b<=Y+D,0<=Z,Z<=z,0<=V,V<=K-l-z,d==Z+V,
                 d+z<=Q,2*(z+V)<=2*l+L]
    verify("yard: basic sizes",data,Y+Z<=T, 2*Y+f<=T, z+V+Y<=l+P)
    left = T-l-Y-Z
    price = pos(f+z+V-l-Y)
    verify("yard: full initial intersection",data+[left>=0, vB<=K-l-Y-price, vE<=f+Y+price],
           price<=left, price<=K-l-Y, left-price<=K-l-Z, Y+vE<=T, z+V+vB<=T,
           r0+z+V+vE+D<=2*T)
    verify("yard: partial initial intersection",
           data+[left<=0,i<=-left,vB<=f+Z,vE<=f+Y],
           Y+vE<=T,z+V+vB<=T,r0+z+V+vE+i+D<=2*T)

# Universal trace calculation, with independent variables for the earlier edge.
p1,p2,p3 = Reals("p1 p2 p3")
i1,i2,i3,j1,j2,j3 = Reals("i1 i2 i3 j1 j2 j3")
eps = K + 2*f - p1 - p2 - p3
q1,q2,q3 = K-p2-p3,K-p1-p3,K-p1-p2
s0=i2+i3+j1
gamma=i1+j2+j3+eps-y+f
eta=pos(gamma-i1)
c1=j1
c3=m(eta,j3)
c2=eta-c3
ds=(eta,c1+c3,c1+c2)
budget=T-eta-c1
t0=mm(gamma-eta,(p1+eps-ds[0])/2)
v0=mm(i2,(p2+eps-ds[1])/2)
w0=mm(i3,(p3+eps-ds[2])/2)
beta=Q/2-eps
theta=mm(y,P+s0-y)
common = [3*y<=H,2*y>Q,eps>0,p1>=i1,p2>=i2,p3>=i3,q1>=j1,q2>=j2,q3>=j3,
          i1>=0,i2>=0,i3>=0,j1>=0,j2>=0,j3>=0,2*s0<=Q,s0<y,c2<=j2]
a1,a2,a3,h1,h2,h3,u_star=Reals("a1 a2 a3 h1 h2 h3 u_star")
w1 = h2+h3+a1
w2 = h1+h3+a2
w3 = h1+h2+a3
total = h1+h2+h3+a1+a2+a3
def possible(label, facts):
    st=SolverFor("QF_LRA")
    st.add(K==RealVal(73)/12,*facts)
    if st.check()!=sat:
        raise ValueError(f"{label} lacks a feasible antecedent")

for mode in (0,1):
    req=common.copy()
    tmax=m(p1,U-f-eta)
    if mode==0:
        tmax=m(tmax,mm(beta-ds[0]/2,Q-p1-ds[0]))
        vmax=mm(beta-ds[1]/2,Q-p2-ds[1])
    else:
        req.extend([2*M<=K-2*eps+delta for delta in ds[:2]])
        vmax=U-f-ds[1]
    v=m(p2,m(vmax,budget-t0-w0))
    w=mm(w0,budget-tmax-v)
    t=budget-w-v
    err=w+ds[2]+p3-Q
    cap=K-p3-v-c1
    req.extend([v>=v0,t0<=tmax,w<=p3])
    possible("base",req)
    verify("trace budgets",req,
           t>=0,t<=p1,v>=i2,v<=p2,w>=i3,w<=p3,c2>=0,c3>=0,c3<=j3,
           2*t+ds[0]>=p1+eps,2*v+ds[1]>=p2+eps,2*w+ds[2]>=p3+eps,
           f+t+eta<=U,i1+j2+j3-m(t,i1)-eta<=y-f-eps)
    # The barred variables are actual, scaled integer cut sizes.
    at,av,aw,ac1,ac2,ac3=Reals("at av aw ac1 ac2 ac3")
    query=req+[at>=0,at<=p1,av>=i2,av<=p2,aw>=i3,aw<=p3,ac1==c1,
               ac2>=c2,ac2<=j2,ac3>=c3,ac3<=j3,
               at+av>=t+v,at+aw>=t+w,av+aw>=v+w,
               2*at+ac2+ac3>=2*t+ds[0],2*av+ac1+ac3>=2*v+ds[1],
               2*aw+ac1+ac2>=2*w+ds[2],at+2*av+ac1+ac3>=t+2*v+c1+c3,
               m(at,i1)>=m(t,i1),
               h1>=0,h2>=0,h3>=0,a1>=0,a2>=0,a3>=0,
               h1<=p1-at,h2<=p2-av,h3<=p3-aw,
               a1<=q1-ac1,a2<=q2-ac2,a3<=q3-ac3,
               Or(w1<=M,w1>U),Or(w2<=M,w2>U),
               u_star>=y,Or(u_star>U,And(w1>=y,w1+u_star>P+s0)),
               total<=K-u_star+i1+j2+j3-m(at,i1)-ac2-ac3]
    possible("contacts",query)
    verify("trace loads",query,
           w1<=f+t+ds[0],w2<=f+v+ds[1],w3<=f+w+ds[2],
           w3+w1-h3<=cap+f+w+ds[2],
           total<=T-eps+y-u_star,total<=T-eps,
           2*h1+a2+a3<=Q,2*h2+a1+a3<=Q,2*h3+a1+a2<=Q,
           total+w1-h1+q1<=2*Q,total+w2-h2+q2<=2*Q)
    for reason in (2*w+ds[2]<=Q-2*eps,err<=0,And(err<=U-y,err+cap<=theta)):
        possible("final tests",query+[reason])
        verify("last pair condition",query+[reason],total+w3-h3+q3<=2*Q)
print("Verified",count,"local arithmetic implications.")
