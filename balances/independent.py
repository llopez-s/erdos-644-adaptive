"""Independent QF_LRA audit. Uses no candidate implementation or certificate. Run with z3-solver."""
from z3 import *
from dataclasses import dataclass
from functools import reduce

if not __debug__: raise RuntimeError('Run without -O so that assertions are enabled')

K,f,T,Q0,P,U=764,127,637,510,383,340
x,y,z,h,c,g,a,b,V,Y,Z,J,O=Reals("x y z h c g a b V Y Z J O")
M=891-2*y
D=K-x-y
d=V+Z
eps=1018-x-b-d

def lo(*args):return reduce(lambda a,b:If(a<=b,a,b),args)
def hi(*args):return reduce(lambda a,b:If(a>=b,a,b),args)

def check(label,assumptions,goal=False,also_sat=False):
    s=SolverFor("QF_LRA")
    s.set(timeout=45000)
    s.add(*assumptions)
    if also_sat: assert s.check()==sat,label+" empty"
    s.add(Not(goal))
    result=s.check()
    if result==sat:
        print("FAIL",label,s.model(),flush=True)
    if result==unknown:
        print("UNKNOWN",label,s.reason_unknown(),flush=True)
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
    gamma=i1+j2+j3+e-y+127
    eta=hi(gamma-i1,0)
    theta=hi(y,383+i2+i3+j1-y)
    C=213
    m3=lo(j3,eta)
    m2=eta-m3
    c1=j1
    def bounds(c2,c3):
        vmin=hi(i2,(p2+e-c1-c3)/2)
        wmin=hi(i3,(p3+e-c1-c2)/2)
        return vmin,wmin
    def direct(p_i,Delta):
        return hi((510-2*e-Delta)/2,510-p_i-Delta)
    t0=hi(gamma-eta,(p1+e-eta)/2)
    v0,w0=bounds(m2,m3)
    budget=637-j1-eta
    tmax=lo(p1,C-eta,direct(p1,eta))
    v=lo(p2,direct(p2,j1+m3),budget-t0-w0)
    w=hi(w0,budget-tmax-v)
    t=budget-v-w
    err=w+j1+m2+p3-510
    fit=And(m2<=j2,v>=v0,tmax>=t0,w<=p3,
            Or(w<=direct(p3,j1+m2),And(err<=340-y,w-v<=theta-254-m2)))
    yield Cut("direct",fit,(t,v,w,j1,m2,m3))
    def both(label,pre,t,c2,c3):
        A=637-j1-c2-c3-t
        delta=y-127-e-j2-j3+c2+c3+lo(0,t-i1)
        Vmax=lo(p2,510-p2-j1-c3+340-y+delta,(A+theta-254-c3+delta)/2)
        Wmax=lo(p3,510-p3-j1-c2+340-y+delta,(A+theta-254-c2+delta)/2)
        vmin,wmin=bounds(c2,c3)
        v=hi(vmin,A-Wmax)
        w=A-v
        return Cut(label,And(pre,delta>=0,vmin<=Vmax,wmin<=Wmax,vmin+wmin<=A,A<=Vmax+Wmax),
                   (t,v,w,c1,c2,c3))
    rho=y-127-e-j2-j3+eta
    t=lo(tmax,budget-v0-w0,budget+theta-254-m3+rho-2*v0,budget+theta-254-m2+rho-2*w0)
    yield both("two intervals",And(m2<=j2,t>=t0),t,m2,m3)
    if isinstance(j3,int) and j3==0:
        c2=hi(eta,2*M-K+2*e,C-p1)
        t=C-c2
        pre=And(c2>=0,c2<=j2,c2<=C,t<=p1,2*M<=K-2*e+c2,2*t+c2>=p1+e)
        yield both("private C",pre,t,c2,0)

def requirements(p,i,j,e,cut):
    t,v,w,c1,c2,c3=cut
    alpha=[t,v,w]; cost=[c1,c2,c3]
    Dlt=[sum(cost)-q for q in cost]
    delta=y-f-e-j[1]-j[2]+c2+c3+lo(0,t-i[0])
    theta=hi(y,P+i[1]+i[2]+j[0]-y)
    conditions=[sum(cut)==T,c1==j[0],v>=i[1],w>=i[2],t+Dlt[0]<=U-f,
                delta>=0,Or(c2==0,c2==j[1],c3==0,c3==j[2])]
    for k in range(3):
        u,dlt=alpha[k],Dlt[k]
        conditions.extend([u>=0,u<=p[k],cost[k]>=0,cost[k]<=j[k],2*u+dlt>=p[k]+e])
        direct=Or(2*u+dlt<=Q0-2*e,u+dlt<=Q0-p[k])
        if k==0: alt=And(u+dlt<=U-f,2*M<=K-2*e+dlt)
        else:
            other=3-k
            alt=And(u+dlt+p[k]-Q0<=U-y+delta,
                    u-alpha[other]<=theta-2*f-cost[other]+delta)
        conditions.append(Or(direct,alt))
    return And(*conditions)

def local_cuts():
    p=Reals("p1 p2 p3")
    i=Reals("i1 i2 i3")
    e=Real("ee")
    for title,j in (("general",Reals("j1 j2 j3")),("special",[*Reals("j1 j2"),0])):
        domain=[e>0,y>256,y<=297]+[v>=0 for v in p+i+list(j)]+[i[k]<=p[k] for k in range(3)]
        for trial in choices(p,i,j,e):
            check(title+" "+trial.name+" realizes trace hypotheses",domain+[trial.fit],
                  requirements(p,i,j,e,trial.cut),True)

def independent_groups():
    groups=[]
    def add(name,*args,n=None):
        groups.append((name,len(args) if n is None else n,And(*args)))
    def band(label,S):
        lower=lo(254,891-2*y-86)
        add("spectrum "+label,S>=0,Or(S<=lower,S>=y),Or(S<=891-2*y,S>340))
    add("range",x>=y,y>256,2*x+y<=891,z>x-127,z<x+y-383)
    add("G",h>=0,h<y+c-383,c>=x,c<=764-y-z+g,g>=0,g<=z+127-x,
         a>=0,a<=764-x-z,h+c+a<=764)
    add("J",Not(And(y+z+h<=637,c+y+z<=766)))
    add("W",Y>=0,Y<=255,Z>=0,Z<=x-128,Y+Z<=x+127,
        b>=Y,b<=764-x-y+Y,V>=0,V<=764-x-z,x+b+d<1018)
    band("BW",b)
    band("EW",d)
    band("CW",Y+Z)
    add("C5",z+Y+Z>510)
    add("C6",Not(And(x+Y+Z<=637,y+d<=637,z+b<=637,2*764-x+2*(Y+Z)<=3*637)))
    add("C1",Not(And(y+a+g<=637,(y+a+g)+(Y+h+Z+g)+(b-Y)<=2*637)))
    add("intersections",J>=0,J>=V+a-(764-x-z),J<=V,J<=a,
        O>=0,O<=764-h-c-a,O<=764-b-d)
    add("C2",Not(And(y+g+b-Y+J<=637,Y+h+Z<=637,(y+g+b-Y+J)+(Y+h+Z)+(a-J)<=1274)))
    add("C3",y+Y>510)
    add("C4",Not(And(z+d<=510,z+V+Y<=x+383,2*(z+V)<=2*x+256+D-(b-Y))))
    s1,t1=c,b-Y
    s2,t2=h,Z
    s3,t3=J+O,y-Y
    add("C8",Not(And(Y+t1+s3+t3<=637,Y+s2+t2<=637,2*Y+2*t1+s3+t3+s1<=1274,
                     3*Y+764+2*t1+t3+t2<=1911)))
    add("C7",Not(And(Y+s1+t1<=637,Y+s2+t2<=637,Y+s3+t3<=637,3*Y+764+t1+t2+t3<=1911)))
    band("RW",J+O)
    for name,p,i,j in [("R",(d,b,x),(J,0,h),(0,a+g-J,O)),("C",(b,d,x),(Y,Z,0),(z-Z,y-Y,0))]:
        for trial in choices(p,i,j,eps):
            add(name+" "+trial.name,Not(trial.fit),n=3 if trial.name=="direct" else 1)
    return groups

if __name__=="__main__":
    local_cuts()
    groups=independent_groups()
    print("Independent model uses",sum(n for _,n,_ in groups),"top-level CNF clauses in",len(groups),"groups")
    check("independent numeric contradiction",[g for _,_,g in groups])
