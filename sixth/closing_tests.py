"""Grouped rounding and trace checks for arbitrary scaled size and integer k.
Uses the actual trace restrictions and pairwise gap in isolation.
"""
from independent import *
from itertools import combinations
cnt=0
def test(name,domain,*goal):
    global cnt
    solver=Solver()
    solver.set(timeout=15000)
    solver.add(*domain)
    res=solver.check()
    if res!=sat:
        print("EMPTY" if res==unsat else "TIMEOUT",name,flush=True)
        raise AssertionError(name)
    solver.add(Not(And(*goal)))
    res=solver.check()
    if res!=unsat:
        print(res,name,flush=True)
        if res==sat:
            model=solver.model()
            print(model)
            for cond in goal:
                if not is_true(model.eval(cond,model_completion=True)):
                    print("failed:",cond)
        raise AssertionError(name)
    print("PASS",name,flush=True)
    cnt+=1

def sizes():
    k,t,m,I,Xc,Yc=Ints("k t m I Xc Yc")
    X,Y=Reals("amount1 amount2")
    n=ToReal(k)/6
    sn=[k>0,m>=5*n+1,m<5*n+2]
    test("k<=6 exclusion",sn+[k<=6],Or(t<=2*n,t>Q(7,3)*n))
    test("k>=7 exact spare point",sn+[k>=7],m<=k)
    test("two ceil costs + integral",sn+[X>=0,Y>=0,I>=0,I+X+Y<=5*n,
                                        Xc>=X,Xc<X+1,Yc>=Y,Yc<Y+1],I+Xc+Yc<=m)
    test("ceil cost plus one",sn+[X>=0,I>=0,I+X<=5*n,Xc>=X,Xc<X+1],I+Xc+1<=m)
    test("two-edge minimum strict query",sn+[I<5*n+2],I<=m)
    ok=[k>=7]+sn
    t,v,w,c1,c2,c3=Reals("t v w c1 c2 c3")
    j1,i2,i3,p1,p2,p3,j2,j3=Ints("j1 i2 i3 p1 p2 p3 j2 j3")
    T1,T2,T3,C1,C2,C3=Ints("tc vc wc cf1 cf2 cf3")
    ok.extend([t>=0,v>=i2,w>=i3,i2>=0,i3>=0,t<=p1,v<=p2,w<=p3,
               c1==j1,c1>=0,c2>=0,c3>=0,c2<=j2,c3<=j3,
               t+v+w+c1+c2+c3==5*n,
               Or(C2==c2,C3==c3)])
    for raw,rnd in [(t,T1),(v,T2),(w,T3)]:
        ok.extend([rnd>=raw,rnd<raw+1])
    for raw,rnd in [(c1,C1),(c2,C2),(c3,C3)]:
        ok.extend([rnd<=raw,rnd>raw-1])
    vp=lo(T2,m-T1-T3-C1-C2-C3)
    lam=c1+c2+c3-C1-C2-C3
    loss=hi(v-vp,0)
    test("grouped integer rounding for all k and integral traces",ok,
         T1+vp+T3+C1+C2+C3<=m,T1>=0,T1<=p1,vp>=i2,vp<=p2,T3>=i3,T3<=p3,
         C1==j1,C2>=0,C2<=j2,C3>=0,C3<=j3,
         vp+T3>=v+w,lam>=0,lam<1,loss<1,loss+lam<=1,
         vp-v>=lo(0,1-(T1-t)-(T3-w)+lam))

def geom():
    p=Reals("p1 p2 p3")
    e=8-sum(p)
    q=[6-sum(p)+pi for pi in p]
    h=Reals("h1 h2 h3")
    a=Reals("a1 a2 a3")
    W=[sum(h)-h[k]+a[k] for k in range(3)]
    s=sum(h+a)
    xi=Real("xi")
    domain=[xi>0,xi<=1,e>0,s<=6]
    for k in range(3):
        domain.extend([h[k]>=0,a[k]>=0,h[k]<=p[k],a[k]<=q[k]])
    return p,q,e,h,a,W,s,xi,domain

def trace():
    p,q,e,h,a,W,s,xi,domain=geom()
    i=Reals("i1 i2 i3")
    j=Reals("j1 j2 j3")
    alpha=Reals("t v w")
    c=Reals("c1 c2 c3")
    Delta=[sum(c)-ck for ck in c]
    s0=i[1]+i[2]+j[0]
    theta=hi(y,3+s0-y)
    delta=y-1-e-j[1]-j[2]+Delta[0]+lo(0,alpha[0]-i[0])
    domain.extend([y>2,y<=Q(7,3),s0<=2,c[0]==j[0],sum(alpha+c)==5,
                   alpha[1]>=i[1],alpha[2]>=i[2],alpha[0]+Delta[0]<=Q(5,3),delta>=0])
    for k in range(3):
        domain.extend([i[k]>=0,i[k]<=p[k],j[k]>=0,j[k]<=q[k],alpha[k]>=0,alpha[k]<=p[k],
                       c[k]>=0,c[k]<=j[k],2*alpha[k]+Delta[k]>=p[k]+e])
    A,B,dv,d2,d3=Reals("A B dv d2 d3")
    ar=[alpha[0]+A,alpha[1]+dv,alpha[2]+B]
    cr=[c[0],c[1]-d2,c[2]-d3]
    lam=d2+d3
    domain.extend([A>=0,A<xi,B>=0,B<xi,d2>=0,d3>=0,lam<xi,dv<xi,dv>=lo(0,xi-A-B+lam)])
    for k in range(3):
        domain.extend([ar[k]>=0,cr[k]>=0,h[k]<=p[k]-ar[k],a[k]<=q[k]-cr[k]])
    test("caps and all single-colour tests",domain,
         W[0]<=U,W[0]<=1+alpha[0]+Delta[0],
         W[1]<=1+alpha[1]+Delta[1]+xi,W[2]<=1+alpha[2]+Delta[2]+xi,
         *(2*h[k]+sum(a)-a[k]<=4+2*xi for k in range(3)))
    u=Real("u")
    # D' meets the anchors' union only in uncut trace; A_1 D' is excluded.
    domain.extend([u>=0,u<=6,u<=6-s+lo(h[0],i[0]-lo(ar[0],i[0]))+j[1]+j[2]-cr[1]-cr[2],
                   Implies(And(W[0]<=U,u<=U),
                           And(Or(W[0]>=y,s0>=y),Or(u>=y,s0>=y),
                               s0+W[0]+u-5<hi(0,2*s0-4)+hi(0,2*W[0]-4)+hi(0,2*u-4))),
                   Or(W[0]<=7-2*y,W[0]>U)])
    test("minimality, total and trace",domain,u>=y,W[0]<=7-2*y,
         s<=5-e+y-u-delta+xi,s<=5-e+xi,Implies(u<=U,u+W[0]>=y+theta))
    for k in range(3):
        lhs=s+W[k]-h[k]+q[k]
        goal=lhs<=8+4*xi
        test("pair from first direct endpoint "+str(k+1),domain+[2*alpha[k]+Delta[k]<=4-2*e],goal)
        if k>0:
            test("pair from second direct endpoint "+str(k+1),domain+[alpha[k]+Delta[k]+p[k]<=4],goal)
        if k==0:
            test("cancellation",domain,s-h[0]<=6-u+j[1]+j[2]-Delta[0]+xi)
            test("pair from improved F1",domain+[alpha[0]<=3+y-p[0]-e-j[1]-j[2]],goal)
            test("pair from upper gap",domain+[lo(M,U)<=4+y-p[0]-e-j[1]-j[2]+Delta[0]],goal)
        else:
            other=3-k
            err=alpha[k]+Delta[k]+p[k]-4
            test("pair from simultaneous interval "+str(k+1),
                 domain+[err<=U-y+delta,alpha[k]-alpha[other]<=theta-2-c[other]+delta],
                 goal,W[k]+W[0]-h[k]<=12-p[k]-alpha[0]-2*alpha[other]-c[0]-c[k]+2*xi)
    test("both simultaneous pair tests",domain+
         [alpha[k]+Delta[k]+p[k]-4<=U-y+delta for k in [1,2]]+
         [alpha[k]-alpha[3-k]<=theta-2-c[3-k]+delta for k in [1,2]],
         *(s+W[k]-h[k]+q[k]<=8+4*xi for k in [1,2]))

def colour():
    p,q,e,h,a,W,s,xi,domain=geom()
    m=Real("m")
    N=sum(p+q)
    Z=N-2*m
    domain.extend([m>=5+xi,m<=6,s<=5-e+xi])
    for k in range(3):
        domain.extend([2*h[k]+sum(a)-a[k]<=4+2*xi,s+W[k]-h[k]+q[k]<=8+4*xi])
    beta=[p[k]-2*h[k]-sum(a)+a[k] for k in range(3)]
    demands=[hi(0,Z-bk) for bk in beta]
    hall=[]
    for size in [1,2,3]:
        for S in combinations(range(3),size):
            hall.append(sum(demands[k] for k in S)<=sum(q[i] for i in range(3) if any(i!=k for k in S)))
    test("colour all seven Hall inequalities",domain,*hall,*(-pk<=Z for pk in p))
    n=Ints("n1 n2 n3")
    marked=Ints("m1 m2 m3")
    cap=Int("cap")
    z=sum(n)-2*cap
    cond=[cap>=0]
    for k in range(3):
        cond.extend([marked[k]>=0,n[k]>=marked[k],n[k]-2*marked[k]>=z,-n[k]<=z])
    extra=[(n[k]-2*marked[k]-z)/2 for k in range(3)]
    final=[extra[k]+marked[k] for k in range(3)]
    bal=[n[k]-2*final[k] for k in range(3)]
    goals=[Or(sum(bal)==3*z,sum(bal)==3*z+2)]
    for k in range(3):
        goals.extend([extra[k]>=0,final[k]<=n[k],Or(bal[k]==z,bal[k]==z+1),
                      sum(final)+bal[k]<=cap])
    test("integer parity negative zeta",cond+[z<0],*goals)
    test("integer parity nonnegative zeta",cond+[z>=0],*goals)
if __name__=="__main__":
    sizes()
    trace()
    colour()
    print(cnt,"nonvacuous closing checks.")
