"""Independent sixth-note reading, real QF_LRA. Uses Z3, no production conditions."""
from z3 import *
from dataclasses import dataclass
from functools import reduce
if not __debug__: raise RuntimeError("Run without -O so that assertions are enabled.")
K,f,T,Q0,P,U=6,1,5,4,3,Q(8,3)
x,y,z,h,c,g,a,b,V,Y,Z,J,O=Reals("x y z h c g a b V Y Z J O")
M=7-2*y
D=6-x-y
d=V+Z
eps=8-x-b-d
def lo(*args):return reduce(lambda a,b:If(a<=b,a,b),args)
def hi(*args):return reduce(lambda a,b:If(a>=b,a,b),args)
def check(label,assumptions,goal=False,also_sat=False):
    s=SolverFor("QF_LRA")
    s.set(timeout=45000)
    s.add(*assumptions)
    if also_sat: assert s.check()==sat,label+" empty"
    s.add(Not(goal))
    result=s.check()
    if result==sat: print("FAIL",label,s.model(),flush=True)
    if result==unknown: print("UNKNOWN",label,s.reason_unknown(),flush=True)
    assert result==unsat,label
    print("PASS",label,flush=True)

@dataclass
class Cut:
    name:str
    fit:object
    cut:tuple

def choices(p,i,j,e):
    p1,p2,p3=p
    i1,i2,i3=i
    j1,j2,j3=j
    gamma=i1+j2+j3+e-y+1
    eta=hi(gamma-i1,0)
    theta=hi(y,3+i2+i3+j1-y)
    C=Q(5,3)
    c3=lo(j3,eta)
    c2=eta-c3
    c1=j1
    def bounds(c2,c3):
        return hi(i2,(p2+e-c1-c3)/2),hi(i3,(p3+e-c1-c2)/2)
    def direct(p_i,Delta):
        return hi((4-2*e-Delta)/2,4-p_i-Delta)
    t0=hi(gamma-eta,(p1+e-eta)/2)
    v0,w0=bounds(c2,c3)
    budget=5-j1-eta
    tmax=lo(p1,C-eta,hi((4-2*e-eta)/2,3+y-p1-e-j2-j3))
    v=lo(p2,direct(p2,j1+c3),budget-t0-w0)
    w=hi(w0,budget-tmax-v)
    t=budget-v-w
    err=w+j1+c2+p3-4
    fit=And(c2<=j2,v>=v0,tmax>=t0,w<=p3,
            Or(w<=direct(p3,j1+c2),And(err<=U-y,w-v<=theta-2-c2)))
    yield Cut("direct",fit,(t,v,w,j1,c2,c3))
    def both(label,pre,t,c2,c3):
        A=5-j1-c2-c3-t
        delta=y-1-e-j2-j3+c2+c3+lo(0,t-i1)
        Vmax=lo(p2,4-p2-j1-c3+U-y+delta,(A+theta-2-c3+delta)/2)
        Wmax=lo(p3,4-p3-j1-c2+U-y+delta,(A+theta-2-c2+delta)/2)
        vmin,wmin=bounds(c2,c3)
        v=hi(vmin,A-Wmax)
        w=A-v
        return Cut(label,And(pre,delta>=0,vmin<=Vmax,wmin<=Wmax,vmin+wmin<=A,A<=Vmax+Wmax),
                   (t,v,w,c1,c2,c3))
    rho=y-1-e-j2-j3+eta
    t=lo(tmax,budget-v0-w0,budget+theta-2-c3+rho-2*v0,budget+theta-2-c2+rho-2*w0)
    yield both("two intervals",And(c2<=j2,t>=t0),t,c2,c3)
    if isinstance(j3,int) and j3==0:
        c2=lo(j2,2*C-p1-e)
        t=C-c2
        pre=And(c2>=0,c2<=j2,c2<=C,t<=p1,lo(M,U)<=4+y-p1-e-j2+c2,2*t+c2>=p1+e)
        yield both("private C",pre,t,c2,0)

def requirements(p,i,j,e,cut):
    t,v,w,c1,c2,c3=cut
    alpha=[t,v,w]; cost=[c1,c2,c3]
    Dlt=[sum(cost)-q for q in cost]
    delta=y-1-e-j[1]-j[2]+c2+c3+lo(0,t-i[0])
    theta=hi(y,3+i[1]+i[2]+j[0]-y)
    conditions=[sum(cut)==5,c1==j[0],v>=i[1],w>=i[2],t+Dlt[0]<=U-1,
                delta>=0,Or(c2==0,c2==j[1],c3==0,c3==j[2])]
    for k in range(3):
        u,dlt=alpha[k],Dlt[k]
        conditions.extend([u>=0,u<=p[k],cost[k]>=0,cost[k]<=j[k],2*u+dlt>=p[k]+e])
        direct=2*u+dlt<=4-2*e
        if k==0:
            alt=Or(u<=3+y-p[0]-e-j[1]-j[2],And(u+dlt<=U-1,lo(M,U)<=4+y-p[0]-e-j[1]-j[2]+dlt))
        else:
            other=3-k
            alt=Or(u+dlt<=4-p[k],And(u+dlt+p[k]-4<=U-y+delta,
                    u-alpha[other]<=theta-2-cost[other]+delta))
        conditions.append(Or(direct,alt))
    return And(*conditions)

def local_cuts():
    p=Reals("p1 p2 p3")
    i=Reals("i1 i2 i3")
    e=Real("ee")
    for title,j in (("general",Reals("j1 j2 j3")),("special",[*Reals("j1 j2"),0])):
        domain=[e>0,y>2,y<=Q(7,3)]+[v>=0 for v in p+i+list(j)]+[i[k]<=p[k] for k in range(3)]
        for trial in choices(p,i,j,e):
            check(title+" "+trial.name+" realizes trace hypotheses",domain+[trial.fit],
                  requirements(p,i,j,e,trial.cut),True)

def independent_groups():
    groups=[]
    def add(name,*args,n=None):
        groups.append((name,len(args) if n is None else n,And(*args)))
    def band(label,S):
        lower=lo(2,7-2*y-Q(2,3))
        add("spectrum "+label,S>=0,Or(S<=lower,S>=y),Or(S<=7-2*y,S>U))
    add("range",x>=y,y>2,2*x+y<=7,z>x-1,z<x+y-3)
    add("G",h>=0,h<y+c-3,c>=x,c<=6-y-z+g,g>=0,g<=z+1-x,
         a>=0,a<=6-x-z,h+c+a<=6)
    add("J",Not(And(y+z+h<=5,c+y+z<=6)))
    add("W",Y>=0,Y<=2,Z>=0,Z<=x-1,Y+Z<=x+1,
        b>=Y,b<=6-x-y+Y,V>=0,V<=6-x-z,x+b+d<8)
    band("BW",b)
    band("EW",d)
    band("CW",Y+Z)
    add("C5",z+Y+Z>4)
    add("C6",Not(And(x+Y+Z<=5,y+d<=5,z+b<=5,12-x+2*(Y+Z)<=15)))
    add("C1",Not(And(y+a+g<=5,(y+a+g)+(Y+h+Z+g)+(b-Y)<=10)))
    add("intersections",J>=0,J>=V+a-(6-x-z),J<=V,J<=a,O>=0,O<=6-h-c-a,O<=6-b-d)
    add("C2",Not(And(y+g+b-Y+J<=5,Y+h+Z<=5,(y+g+b-Y+J)+(Y+h+Z)+(a-J)<=10)))
    add("C3",y+Y>4)
    add("C4",Not(And(z+d<=4,z+V+Y<=x+3,2*(z+V)<=2*x+2+D-(b-Y))))
    s1,t1=c,b-Y
    s2,t2=h,Z
    s3,t3=J+O,y-Y
    add("C8",Not(And(Y+t1+s3+t3<=5,Y+s2+t2<=5,2*Y+2*t1+s3+t3+s1<=10,
                     3*Y+6+2*t1+t3+t2<=15)))
    add("C7",Not(And(Y+s1+t1<=5,Y+s2+t2<=5,Y+s3+t3<=5,3*Y+6+t1+t2+t3<=15)))
    band("RW",J+O)
    tx=x-y+z-1
    ty=2*y-4
    sup=6-(5-x)+ty
    add("C9",Not(And(ty<=Y,sup<=5-eps,2*(sup-(4-y))<=4,
        2*(ty+b-Y)+(D-b+Y)+(6-b-d)<=4,2*tx+(D-b+Y)+(6-x-z-V)<=4,
        sup+(1+z)+(6-x-b)<=8,sup+(5-y)+(6-x-d)<=8,sup+sup+(6-b-d)<=8)))
    for name,p,i,j in [("R",(d,b,x),(J,0,h),(0,a+g-J,O)),("C",(b,d,x),(Y,Z,0),(z-Z,y-Y,0))]:
        for trial in choices(p,i,j,eps):
            add(name+" "+trial.name,Not(trial.fit),n=3 if trial.name=="direct" else 1)
    return groups

if __name__=="__main__":
    local_cuts()
    groups=independent_groups()
    print("Independent model uses",sum(n for _,n,_ in groups),"top-level CNF clauses in",len(groups),"groups")
    check("independent numeric contradiction",[g for _,_,g in groups])
