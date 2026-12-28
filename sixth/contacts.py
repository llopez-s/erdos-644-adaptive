"""Independent five-edge incidence LP plus integer ceilings. No manuscript helper imports."""
from itertools import product
from z3 import *
if not __debug__: raise RuntimeError("Run without -O so that assertions are enabled.")
def valid(B,C,E,W,H):
    if B and C and E: return False
    if W and B and E: return False
    if W and C and not (B or E): return False
    if H and C and E: return False
    if H and B and C and not W: return False
    return True
names='BCEWH'
atoms=[frozenset(c for c,b in zip(names,u) if b) for u in product([False,True],repeat=5) if any(u) and valid(*u)]
mass={a:Real('m_'+''.join(sorted(a))) for a in atoms}
def subset(incl="",excl=""):
    return {a for a in atoms if set(incl)<=a and not set(excl)&a}
def size(S): return sum((mass[a] for a in S),RealVal(0))
def s(incl="",excl=""): return size(subset(incl,excl))
def test(label,pre,*cons,unreachable=False):
    sol=Solver()
    sol.set(timeout=20000)
    sol.add(*pre)
    res=sol.check()
    if unreachable:
        assert res==unsat,(label,"expected unattainable equality",res)
        print("PASS",label,"is excluded by the remaining bounds.")
        return
    assert res==sat,(label,"expected a nonempty premise",res)
    sol.add(Not(And(*cons)))
    res=sol.check()
    if res==sat:
        m=sol.model()
        print(label,m)
        print([c for c in cons if not is_true(m.eval(c,model_completion=True))])
    assert res==unsat,label
    print("PASS",label)
def cover(edges,blocks,freely):
    cnt=0
    for p,q in product(atoms,repeat=2):
        if not set(edges)<=p|q: continue
        masks=lambda point:[{i} for i in range(len(blocks))] if point in freely else [{i for i,S in enumerate(blocks) if point in S}]
        for i,j in product(masks(p),masks(q)):
            assert i&j,(edges,p,q,i,j)
            cnt+=1
    print("PASS",edges,cnt,"ordered incidence assignments")
x,y,z=s('BE'),s('BC'),s('CE')
Y,Z,b,d,V=s('BCW'),s('CEW'),s('BW'),s('EW'),s('EW','BC')
Xpart,Ypart,Zpart=subset('BE'),subset('BC'),subset('CE')
D=6-x-y
tx,ty=x-y+z-1,2*y-4
eps=8-x-b-d
sup=1+x+ty
bh,ch,eh,wh=[s(A+'H') for A in 'BCEW']
struct=[m>=0 for m in mass.values()]+[s(A)==6 for A in names]
ranges=[x>=y,y>2,2*x+y<=7,z>x-1,z<x+y-3]
conditions=[ty<=Y,sup+eps<=5,2*(sup-4+y)<=4,
    2*ty+12-x-y-Y-d<=4,2*tx+D-b+Y+6-x-z-V<=4,
    sup+1+z+6-x-b<=8,sup+5-y+6-x-d<=8,2*sup+6-b-d<=8]
pre=struct+ranges+[eps>0,s('BEH')<=tx,s('BCH')<=ty]+conditions
print(len(atoms),"possible membership types before nonnegativity and margins")
test("residual amounts",ranges+[ty<=Y],tx>0,tx<x,ty>0,ty<=Y,x-tx+y-ty+z==5)
test("actual reply caps",pre,bh<=z+1,eh<=5-y)
marks=subset("H")
dbls=[Xpart,Ypart,Zpart]
privates=[subset("C","BE"),subset("E","BC"),subset("B","CE")]
block=[dbls[i]|((set.union(*dbls)|privates[i])&marks) for i in range(3)]
free=set.union(*privates)-marks
cover("BCEH",block,free)
test("first contact from actual pre-split blocks",pre+[ch<=5-x],
    *[size(k)<=5 for k in block],sum(map(size,block))+size(free)<=15,
    *[size(B)==v for B,v in zip(block,[x+ch,y+eh,z+bh])])
block=[Zpart|subset('BH'),Ypart|subset('EH')]
free=subset('E')-(Zpart|subset('EH'))
cover("BCEWH",block,free)
test("second contact from actual pre-split blocks",pre+[bh<=4-y],
    *[size(k)<=5 for k in block],sum(map(size,block))+size(free)<=10,
    sum(map(size,block))+size(free)==6+y+bh)
post=pre+[ch>5-x,bh>4-y]
anchors='BEW'
trace=subset('H')&set.union(*(subset(s) for s in anchors))
st=size(trace)
hi=[];ai=[];wi=[];qi=[]
for i in range(3):
    ai_range=subset(anchors[i],anchors[:i]+anchors[i+1:])
    hi_range=subset(anchors[:i]+anchors[i+1:])
    hi.append(size(hi_range&marks)); ai.append(size(ai_range&marks)); qi.append(size(ai_range));wi.append(s(anchors[i]+'H'))
test("total trace against BEW",post, st<=6-ch+ty,st<sup,st<5-eps)
test("all capacities from actual BEW atoms",post,
     *[2*hi[i]+sum(ai)-ai[i]<=4 for i in range(3)],
     *[st+wi[i]-hi[i]+qi[i]<=8 for i in range(3)])
test("all intermediate inequalities",post,
    2*hi[0]+ai[1]+ai[2]<=2*(st-bh),2*(st-bh)<2*(sup-4+y),
    2*hi[1]+ai[0]+ai[2]<=2*(ty+b-Y)+(D-b+Y)+(6-b-d),
    2*hi[2]+ai[0]+ai[1]<=2*tx+(D-b+Y)+(6-x-z-V),
    ai[0]<=D-b+Y,ai[1]<=6-x-z-V,hi[1]<=ty+b-Y,wh<=st)
for k,row in enumerate(conditions):
    # Three equality faces are already excluded by the local bounds and the two
    # strict contacts. Check this explicitly, and test the other five on nonempty domains.
    test("weak equality at C9."+str(k+1),post+[row.arg(0)==row.arg(1)],
        st<=5-eps,*[2*hi[i]+sum(ai)-ai[i]<=4 for i in range(3)],
        *[st+wi[i]-hi[i]+qi[i]<=8 for i in range(3)],unreachable=(k+1 in (1,2,5)))
for name,extra in [("contact1 equality",ch==5-x),("contact2 equality",bh==4-y)]:
    sol=Solver();sol.add(*pre,extra)
    assert sol.check()==sat,name
    print("PASS",name,"is attained before applying the contact argument.")
# Arbitrary positive integer k, no bounded enumeration.
k,X,Yc,Zc,Yw,xc,yc,cap=Ints('k X Yc Zc Yw xc yc cap')
n=ToReal(k)/6
txc=X-Yc+Zc-n
tyc=2*Yc-4*n
base=[k>=1,cap>=5*n+1,cap<5*n+2,X>=Yc,Yc>2*n,2*X+Yc<=7*n,Zc>X-n,Zc<X+Yc-3*n,
      Yw>=tyc,Yw<=Yc,xc>=X-txc,xc<X-txc+1,yc>=Yc-tyc,yc<Yc-tyc+1]
test("C9 floor residuals for all k",base,xc>=0,xc<=X,yc>=0,yc<=Yc,xc+yc+Zc<=cap,
     X-xc<=txc,Yc-yc<=tyc,Yc-yc<=Yw)
