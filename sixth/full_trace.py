"""Point counts for an arbitrary k and five-edge incidence model, independently of conditions.py.
The only derived relations used as input are those of minimality, (S) and (G).
The LP is relaxed to allow real incidence masses and real cut errors, unlike the grouped
integer test in closing_tests.py. This also probes all thresholds between lattice points."""
from z3 import *
from itertools import product
if not __debug__: raise RuntimeError("Run without -O so that assertions are enabled.")
def small(x,y): return If(x<=y,x,y)
def big(x,y): return If(x>=y,x,y)
def prove(title,*props,extra=()):
    sl=SolverFor("QF_LRA")
    sl.set(timeout=40000)
    sl.add(*base,*extra)
    status=sl.check()
    assert status==sat,(title,"expected a nonempty premise",status)
    sl.add(Not(And(*props)))
    res=sl.check()
    if res==sat:
        print(sl.model())
        print([p for p in props if not is_true(sl.model().eval(p,model_completion=True))])
    assert res==unsat,(title,res)
    print("PASS",title,flush=True)
def valid(A,B,C,R,H):
    return not (A and B and C or A and R and H)
nm="ABCRH"
vn=[frozenset(c for c,b in zip(nm,u) if b) for u in product([False,True],repeat=5) if any(u) and valid(*u)]
print("trace model",len(vn),"membership types")
mass={a:Real('m_'+''.join(sorted(a))) for a in vn}
def s(inc='',exc=''):
    return sum((mass[a] for a in vn if set(inc)<=a and not set(exc)&a),RealVal(0))
n,y,cap=Reals("n y cap")
K=6*n;T=5*n;U=8*n/3;Q0=4*n;P=3*n;M=7*n-2*y
base=[v>=0 for v in mass.values()]+[s(a)==K for a in nm]+[n>=Q(7,6),cap>=T+1,cap<T+2,cap<=K,y>2*n,3*y<=7*n]
R=range(3)
tag="ABC"
def regions(ch=""):
    return ([s(tag[:k]+tag[k+1:]+ch) for k in R],[s(tag[k]+ch,tag[:k]+tag[k+1:]) for k in R])
p,q=regions()
i,j=regions("R")
h,a=regions("H")
marked_p,marked_q=regions("RH")
e=8*n-sum(p)
s0=s("AR"); u=s("RH")
w=[s(A+"H") for A in tag]
st=K-s("H","ABC")
th=big(y,P+s0-y)
alpha=Reals("t v w")
cost=Reals("c1 c2 c3")
delta=[sum(cost)-ck for ck in cost]
gain=y-n-e-j[1]-j[2]+delta[0]+small(0,alpha[0]-i[0])
base.extend([s0<=2*n,e>0,cost[0]==j[0],sum(alpha+cost)==T,alpha[1]>=i[1],alpha[2]>=i[2],
             alpha[0]+delta[0]<=U-n,gain>=0])
for k in R:
    base.extend([alpha[k]>=0,alpha[k]<=p[k],cost[k]>=0,cost[k]<=j[k],2*alpha[k]+delta[k]>=p[k]+e])
# Outer approximation of all integer floor/ceil outcomes. Exact ceilings only decrease this domain.
A,B,G=Reals("At Av Aw")
c2,c3=Reals("C2 C3")
cbar=[cost[0],c2,c3]
abar=[A,small(B,cap-A-G-sum(cbar)),G]
for raw,rnd in zip(alpha,[A,B,G]): base.extend([rnd>=raw,rnd<raw+1])
for raw,rnd in zip(cost,cbar): base.extend([rnd<=raw,rnd>raw-1])
base.extend([Or(c2==cost[1],c3==cost[2])])
prove("rounding loss bound",abar[1]-alpha[1]>-1,abar[1]+G>=alpha[1]+alpha[2],
      sum(cost)-sum(cbar)+big(0,alpha[1]-abar[1])<=1,sum(abar+cbar)<=cap)
# Rounded capacities are at most the integral region sizes, by closing_tests.py.
for k in R:
    base.extend([abar[k]>=0,abar[k]<=p[k],cbar[k]>=0,cbar[k]<=j[k],
                 h[k]<=p[k]-abar[k],a[k]<=q[k]-cbar[k],
                 marked_p[k]<=big(0,i[k]-abar[k]),marked_q[k]<=j[k]-cbar[k]])
base.extend([abar[1]>=i[1],abar[2]>=i[2]])
# Only three known combinatorial implications. No C9, C1-C8, or global system.
base.extend([Implies(And(u<=U,w[0]<=U),And(Or(s0>=y,u>=y),Or(s0>=y,w[0]>=y),Or(u>=y,w[0]>=y))),
    Implies(And(u<=Q0,w[0]<=Q0),s0+u+w[0]-T<sum(big(0,2*q-Q0) for q in (s0,u,w[0]))),
    Or(w[0]<=M,w[0]>U)])
prove("excluded common trace and both caps",s("ARH")==0,w[0]<=U,w[0]<=M,u>=y,
      *(w[k]<=n+alpha[k]+delta[k]+(1 if k else 0) for k in R))
prove("total cost and cancellation",st<=T-e+y-u-gain+1,st<=T-e+1,st-h[0]<=K-u+j[1]+j[2]-delta[0]+1)
prove("all individual capacities",*(2*h[k]+sum(a)-a[k]<=Q0+2 for k in R))
for k in R:
    goal=st+w[k]-h[k]+q[k]<=2*Q0+4
    prove("first endpoint "+str(k+1),goal,extra=[2*alpha[k]+delta[k]<=Q0-2*e])
    if not k:
        prove("new F1",goal,extra=[alpha[0]<=P+y-p[0]-e-j[1]-j[2]])
        prove("new M",goal,extra=[small(M,U)<=Q0+y-p[0]-e-j[1]-j[2]+delta[0]])
        # Isolate cases where only one criterion, without the other two, applies.
        prove("F1 alone",goal,extra=[2*alpha[k]+delta[k]>Q0-2*e,alpha[0]<=P+y-p[0]-e-j[1]-j[2],
                 small(M,U)>Q0+y-p[0]-e-j[1]-j[2]+delta[0]])
        prove("new M alone",goal,extra=[2*alpha[k]+delta[k]>Q0-2*e,alpha[0]>P+y-p[0]-e-j[1]-j[2],
                 small(M,U)<=Q0+y-p[0]-e-j[1]-j[2]+delta[0]])
    else:
        o=3-k
        prove("second direct endpoint "+str(k+1),goal,extra=[alpha[k]+delta[k]<=Q0-p[k]])
        prove("coupled endpoint "+str(k+1),goal,extra=[alpha[k]+delta[k]+p[k]-Q0<=U-y+gain,
              alpha[k]-alpha[o]<=th-2*n-cost[o]+gain])
        prove("coupled endpoint alone "+str(k+1),goal,extra=[alpha[k]+delta[k]+p[k]-Q0<=U-y+gain,
              alpha[k]-alpha[o]<=th-2*n-cost[o]+gain,2*alpha[k]+delta[k]>Q0-2*e,
              alpha[k]+delta[k]>Q0-p[k]])
