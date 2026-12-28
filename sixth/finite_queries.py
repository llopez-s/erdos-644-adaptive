"""Independent finite query audit in unnormalized counts; all k (mixed integer linear arithmetic)."""
from z3 import *
from itertools import product, permutations, combinations
from functools import reduce
from math import gcd
if not __debug__: raise RuntimeError("Run without -O so that assertions are enabled.")
def lo(*z): return reduce(lambda a,b:If(a<b,a,b),z)
def hi(*z): return reduce(lambda a,b:If(a>b,a,b),z)
def prove(label,dom,*goals):
    sl=Solver()
    sl.set(timeout=30000)
    sl.add(*base,*dom)
    res=sl.check()
    assert res==sat,(label,"expected a nonempty premise",res)
    sl.add(Not(And(*goals)))
    res=sl.check()
    if res==sat:
        print(sl.model())
        print([g for g in goals if not is_true(sl.model().eval(g,model_completion=True))])
    assert res==unsat,(label,res)
    print("PASS",label,flush=True)
def ceil(x): return -ToInt(-x)
k,m=Ints("k m")
n=ToReal(k)/6
T,Q0,P,U=5*n,4*n,3*n,8*n/3
base=[k>=2,m>=T,m<T+1]
prove("starting two queries",[],m<=k,k-m<=n,k-m<=m+1)
p,q,r=Ints("p q r")
sides=[p>=q,q>=r,r>=0,p+q<=k]
sg=p+q+r
s=Int('s')
prove("all doubles when p small",sides+[p<=n],sg<=m)
sz1,sz2,sz3=k-q-r,k-p-r,k-p-q
part1=lo(p,m-q-r)
pt2=m-q-r-part1
prove("middle continuation",sides+[p>n,p<=U,q<=2*n],
      part1>=0,part1<=p,pt2>=0,pt2<=sz2,
      p-part1<=hi(0,sg-T),p-part1+q+sz2-pt2<=T,p-part1+r+sz3<=T)
j=k-p+1
prove("minimum profile",sides+[2*p+q>7*n],q<=j,j<=k,2*j-q<=m+1,k-j<p)
prove("all pairs strict descent",[0<=s,s<p,2*p<=7*n,2*p+s>7*n,s<=j],
      j>=s,j<=k,2*j-s<=m+1,k-j<p)
prove("query just the intersection",[0<=s,s<p,2*p<=7*n,2*p+s>7*n,s>j],s<=m+1,k-s<p)
primary=sides+[p>U,2*p+q<=7*n]
prove("minimum larger branch",primary+[p>=P+q],sg<=m,m-sg<=sz1,sz1-(m-sg)<=p+n)
sizei=q+r+sz3
prove("minimum smaller branch",primary+[p<P+q],sizei<=m,m-sizei<=sz1,sz1-(m-sizei)<=7*n-p-q,p>=1)
piece=ceil((T-s)/2)
prove("lower and upper gaps",[s>=0,s<=U],piece>=0,piece<=k-s,s+2*piece<=m+1,k-s-piece<=(7*n-s)/2)
x,y,z=Ints("x y z")
M=7*n-2*y
V=7*n-p-U
low=2*n-hi(0,U-M)
cb,ce=ceil(k-p-U),ceil(k-p-V)
band=[y>2*n,3*y<=7*n,M<U,p>low,p<=2*n]
prove("lower band two asymmetric cuts",band,cb>=0,cb<=k-p,ce>=0,ce<=k-p,p+cb+ce<=m+1,k-p-cb<=U,k-p-ce<=V)
b,d=Ints("b d")
prove("lower band priority overlaps",band+[b>=y,b<=M,d>=y,d<=V],
      hi(0,b-cb)<=b+U-(k-p),hi(0,d-ce)<=d+V-(k-p),hi(0,b-cb)+hi(0,d-ce)<=b+d+p-T)
pre=[y>2*n,x>=y,z>=0,z<=y,2*x+y<=7*n,z<x+y-P]
g=z+n-x
D=k-x-y
qu=ceil(hi(0,-g))
qz=z-ToInt(hi(0,g))
prove("first reply with g<=0",pre+[g<=0],x>=1,qz==z,qu>=0,qu<=k-y-z,y+D+qz+qu+1<=m+1,k-y-z-qu<=7*n-x-y)
prove("first reply with g>0",pre+[g>0],x>=1,qz>=0,qz<=z,qu==0,y+D+qz+qu+1<=m+1,k-y-z+z-qz<=7*n-x-y)
post=pre+[g>0]
h=Int("h")
prove("J fill inside B",post+[h>=0,h<x,y+z+h<=T],m-y-z-h>=0,m-y-z-h<=k-y-h,k-y-h-(m-y-z-h)<=z+n)
mu=ceil(y-2*n);kap=ceil(z+n-x)
g0=Int("g0")
prove("W integer traces",post+[g0>=0,g0<=g],mu>=0,mu<=y,kap>=g0,kap<=z,x+k-y-z+mu+kap<=m+1,
      y-mu<=2*n,z-kap<=x-n,y-mu+z-kap<=x+n)
Y,Z,Vv=Ints("Y Z V")
dw=Z+Vv
c4=post+[Y>=0,Y<=2*n,Z>=0,Z<=x-n,Vv>=0,Vv<=k-x-z,b>=Y,b<=D+Y,
    z+dw<=Q0,z+Vv+Y<=x+P,2*(z+Vv)<=2*x+2*n+D-b+Y]
xi=hi(0,n+z+Vv-x-Y)
cut1,cut2=ceil(xi),ceil(T-x-Y-Z-xi)
prove("C4 large k exact fill",c4+[x+Y+Z>=T],m-Y-Z>=0,m-Y-Z<=x,k-Y-(m-Y-Z)<=n+Z,k-Z-(m-Y-Z)<=n+Y,x-(m-Y-Z)<=x+Y+Z-T)
prove("C4 two rounded cuts",c4+[x+Y+Z<T],cut1>=0,cut1<=k-x-Y,cut2>=0,cut2<=k-x-Z,x+Y+Z+cut1+cut2<=m+1,
      k-x-Y-cut1<=k-x-Y-xi,k-x-Z-cut2<=n+Y+xi,lo(cut1,D-b+Y)>=lo(xi,D-b+Y))
# Compute the complete cone arrangement, independently of manuscript's list.
normals=list(set(tuple(u-v for u,v in zip(a,b)) for a,b in combinations(product([0,1],repeat=3),2)))
rays=set()
for a,b in combinations(normals,2):
    vec=tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
    if min(vec)<0 and max(vec)>0 or not any(vec): continue
    div=gcd(*vec)
    rays.add(tuple(abs(u)//div for u in vec))
assert rays==set(r for a in ((0,0,1),(0,1,1),(1,1,1),(1,1,2)) for r in permutations(a))
print("PASS C3",len(rays),"distinct nonnegative rays",sorted(rays))
