"""Independent arithmetic checks of each local branch in the manuscript.
No global inconsistency is assumed. Require a witness to every branch domain.
"""
from independent import *
from itertools import combinations

seen=[]
def branch(label,A,*props):
    s=SolverFor("QF_LRA")
    s.add(*A)
    status=s.check()
    assert status==sat,(label,"expected a nonempty branch",status)
    s.add(Not(And(*props)))
    result=s.check()
    if result!=unsat:
        print("FAIL",label,result,s.model())
        print("failed:",[p for p in props if not is_true(s.model().eval(p,model_completion=True))])
        raise AssertionError(label)
    print("PASS",label)
    seen.append(label)
def star(u,v,w):
    return u+v+w-T < sum(hi(0,2*t-Q0) for t in (u,v,w))
def mid(u,v,w):
    return u+v+w-lo(u,v,w)-hi(u,v,w)
def disj(p,a,L1,L2):
    return And(p<T,L1<=T,L2<=T,p+a+hi(L1,L2)<=2*T,2*(p+a)+L1+L2+p<=4*T)
def row1(p,q,r,h,a,b,d):
    return And(q+h+b<=T,r+h+d<=T,p+a<=T,K+p+2*h+b+d<=3*T)
def row2(p,q,r,h,a,b,d):
    return And(q+r+h+d<=T,p+a<=T,q<=T,K+p+h+d<=2*T,
                2*q+r+h+d+b<=2*T,K+p+q+h+d+b<=3*T)
def row3(p,q,r,h,a,b,d):
    return And(r+h+d<=T,p+a<=T,q+b<=T,K+p+h+d<=2*T)
def room(loads,parts):
    return And(*(sum(loads[i-1] for i in S)+sum(t for t,L in parts if set(L)<=set(S))<=T*len(S)
                 for k in range(1,len(loads)+1) for S in combinations(range(1,len(loads)+1),k)))
p,q,r,H,A,B,F=Reals("p q r H A B F")
sigma=p+q+r
sides=[p>=0,q>=0,r>=0,p+q<=K,p+r<=K,q+r<=K]
traces=[H>=0,H<=p,A>=0,A<=K-q-r,B>=0,B<=K-p-r,F>=0,F<=K-p-q,H+A+B+F<=K]
sorted_p=[p>=q,q>=r]
bounds=sides+traces
left=K-q-r-A
for name,fit,loads,parts in [
        ("F I",row1,[q+H+B,r+H+F,p+A],[(left,[1,2,3])]),
        ("F II",row2,[q+r+H+F,p+A,q],[(left,[1,2]),(B,[1,3])]),
        ("F III",row3,[r+H+F,p+A,q+B],[(left+q,[1,2])])]:
    branch(name+" -> fractional Hall",bounds+[fit(p,q,r,H,A,B,F)],room(loads,parts))
branch("D -> fractional Hall",bounds+[H==0,p+A>T,disj(p,A,q+B,r+F)],
       room([q+B+p+A-T,r+F+p+A-T],[(p,[1,2])]))
S=sides+sorted_p+[p<=4,star(p,q,r)]
branch("S three large",S+[r>2],sigma>7)
branch("S two large",S+[r<=2,q>2],r<p+q-P)
branch("S zero or one large",S+[q<=2],sigma<hi(T,2*p+f))
small=bounds+[p<=1,q<=1,r<=1,H==0,p+A>T]
branch("middle p<=f",small,disj(p,A,q+B,r+F))
big=bounds+[p>f,p<=U,q<=2,r<=2,p>=q,p>=r,sigma<hi(T,2*p+f),H<=hi(0,sigma-T)]
ordered=big+[q>=r,Implies(sigma<T,B<=f+q)]
branch("middle continuation",ordered,q+r<=T,sigma+K-p-r>=T,H+q+B<=T,H+r+F<=T)
branch("middle row I",ordered+[H>0,p+A<=T],row1(p,q,r,H,A,B,F))
ell=p+A-T
over=big+[H+q+B<=T,H+r+F<=T,ell>0]
branch("middle overload combined",over,sigma+H+B+F+2*ell<=2*T,K+2*p+H+B+F+ell<=3*T)
branch("middle overload first",over+[H+q+B+ell<=T,H+r+F+ell<=T],
       room([H+q+B+ell,H+r+F+ell,p+A-ell],[(p-H,[1,2]),(left,[1,2,3])]))
branch("middle overload relabel",over+[H+q+B+ell>T],F<p+q-Q0,
       room([H+q+B,p+r+F,p],[(A,[2,3]),(left,[1,2,3])]))
m=7-2*p
pivot=bounds+sorted_p+[2*p+q<=7,p>U]
branch("minimization preliminary",pivot,2*p<=7,p-q>1,q<=m,r<=m)
other=pivot+[p>=P+q]
branch("large min query",other,m<=1,sigma<=5,sigma+K-q-r>=T,Implies(p>3,And(B<p,F<p)),Implies(p==3,And(q==0,r==0)))
branch("large min endpoint p=3",other+[p==3,H==0,A<=p+f,p+A>T],disj(p,A,0,0))
other+=[p>3]
other+=[H==0,A<=p+f,B<=m,F<=m]
branch("large min small products",other,q+B<=T,r+F<=T)
branch("large min overflow",other+[p+A>T],disj(p,A,q+B,r+F),2*(p+A)+q+B+r+F+p<=20)
other=pivot+[p<P+q]
branch("other min query",other,K-p+r<T,2*K-p-q>=K)
other+=[F==0,H<p,A>=p,A<=7-p-q,Implies(H+B<p,H+B<=m)]
branch("other min fit",other,H+q+B<=T,2*p+A<=2*T,
       room([H+q+B,p,p],[(A,[2,3]),(left+r,[1,2,3])]))
s,u,w=Reals("s u w")
gaps=[s>2,s<=y,y>2,y<=U,u>=0,w>=0,u<=(7-s)/2,w<=(7-s)/2,
      star(s,u,w),mid(s,u,w)>2,mid(s,u,w)>=y]
branch("lower gap",gaps,u<U,w<U,mid(s,u,w)<=s,s==y)
branch("minimum at lower gap",gaps+[x>=y,x<=hi(s,u,w)],2*x+y<=7)
branch("upper gap",[s>M,s<=U,y>2,y<=Q(7,3),u<=(7-s)/2,w<=(7-s)/2],
       u<y,w<y)
S0=2-hi(0,U-M)
Vcap=7-p-U
band=[y>2,y<=Q(7,3),M<U,p>S0,p<=2]
n=K-p
branch("band cuts",band,Vcap>0,Vcap<=U,M+Vcap<=T,n>=U,n>=Vcap,
       p+(n-U)+(n-Vcap)==T)
R1,R2,o=Reals("R1 R2 o")
band+=[R1>=y,R1<=M,R2>=y,R2<=Vcap,o>=0,o<=K-R1-R2,
       u<=hi(0,R1+U-n),w<=hi(0,R2+Vcap-n),u>=0,w>=0]
branch("band cover",band,u<=R1+U-n,w<=R2+Vcap-n,u+w<=R1+R2+p-T,
       p+u+w+o<=T,2*K-p+2*u+2*w+o<=3*T)
pre=[y>2,x>=y,z>=0,z<=y,2*x+y<=7,z<x+y-P]
gcost=z+f-x
branch("G first query",pre,gcost<z,-gcost<=K-y-z,y+D+z==T+gcost)
GG=pre+[h>=0,h<x,c>=0,c<=7-x-y]
branch("G prelim",GG,c<=4,y+h+c<=7)
branch("G large intersection",GG+[star(y,h,c),Implies(c<x,And(mid(y,h,c)>=y,hi(y,h,c)>=x))],
       c>=x,h<y+c-P,h<4-x)
GG+=[c>=x,h<y+c-P,a>=0,a<=K-x-z,h+c+a<=K]
branch("G g<=0 row II",GG+[gcost<=0,y+z+h<=T],row2(x,y,z,h,c,a,0))
branch("G g<=0 row III",GG+[gcost<=0,y+z+h>T],z>1+x-y,row3(x,y,z,h,c,a,0))
post=pre+[gcost>0]
branch("ranges",post,2*x<5,x>=y,y>2,y<=Q(7,3),z<Q(5,3),gcost<y-2)
GG+=[gcost>0,g>=0,g<=gcost]
Jquery=GG+[y+z+h<=T,c+y+z-2<=Q0,A>=0,A<=K-y-z,B>=0,B<=z+1]
branch("J prelim",Jquery,A<=4,B<=4,y+A+B<=7)
Jquery+=[star(y,A,B),mid(y,A,B)>=y,Implies(And(mid(y,A,B)==y,hi(y,A,B)<=U),hi(y,A,B)>=x)]
branch("J classification",Jquery,Xor(A>=y,B>=y),Implies(A>=y,B<3-z),Implies(B>=y,And(B>=x,A<y+z-2)))
branch("J A large row III",Jquery+[A>=y,F>=0,F<=K-x-z,H>=0,H<=B],
       row3(x,y,z,H,A,F,B-H))
Jquery+=[B>=y,F>=0,F<=K-A-B,H>=0,H<=A]
branch("J B large row II",Jquery+[y+h+A<=T],row2(c,y,h,H,B,F,A-H))
branch("J B large row III",Jquery+[y+h+A>T],row3(c,y,h,H,B,F,A-H))
mu=y-2
kappa=z+1-x
branch("W query",GG,mu>=0,mu<=y,kappa>=g,kappa<z,x+K-y-z+mu+kappa==T)
W=post+[Y>=0,Y<=2,Z>=0,Z<=x-1,b>=Y,b<=Y+D,V>=0,V<=K-x-z]
branch("W trace",W,Z<=z,Y+Z<=x+f,Y+Z<T)
branch("C1 step",W+GG,Y+h+Z<=T)
branch("C1 overflow",W+GG+[y+a+g<=T,y+a+2*g+h+b+Z<=2*T,y+a+g+b-Y>T],
       room([y+a+g,Y+h+Z+g],[(b-Y,[1,2])]))
branch("C2",W+GG+[y+g+b-Y+J<=T,y+g+b+h+Z+a<=2*T,J>=0,J<=a],
       room([y+g+b-Y+J,Y+h+Z],[(a-J,[1,2])]))
prices={(0,0,1):y-T,(0,1,0):z-T,(1,0,0):z+Y-T,(0,1,1):y-x-4,
        (1,0,1):y+Y-4,(1,1,0):2*z-4,(1,1,1):z+y-x-3,(1,1,2):2*y-2*x-2,
        (1,2,1):2*z+y-x-8,(2,1,1):2*z+y+Y-8}
for (aa,bb,cc),excess in prices.items():
    charge=x*min(aa,bb+cc)+z*(aa+bb)+Y*(aa+cc)+(y-Y)*(cc+min(aa,bb))+(6-x-z)*min(aa+bb,cc)+D*min(aa,bb)
    branch("C3 ray "+str((aa,bb,cc)),W+[y+Y<=4],charge-(aa+bb+cc)*5==excess,excess<=0)
C4=W+[d+z<=4,z+V+Y<=x+3,2*(z+V)<=2*x+2+D-b+Y]
branch("C4 large",C4+[x+Y+Z>=5],Y+1+Y<=5,z+V+1+Z<=5,
       y+z+V+1+Y+x+Y+Z-5+D<=10)
cut=hi(0,1+z+V-x-Y)
cut2=T-x-Y-Z-cut
branch("C4 small",C4+[x+Y+Z<T],cut<=K-x-Y,cut2>=0,cut2<=K-x-Z,
       2*Y+1+cut<=T,z+V+K-x-Y-cut<=T,
       y+z+V+1+Y+cut+D-lo(cut,D-b+Y)<=2*T)
branch("C5",W+[z+Y+Z<=4],room([x+Y+Z,z+D+Y,y+K-x-z],[(y-Y,[1,2])]))
branch("C6",W+[x+Y+Z<=T,y+d<=T,z+b<=T,2*(Y+Z)<=x+3],
       room([Y+Z,z+b,y+d],[(x+D-b+Y+K-x-z-V,[1,2,3])]))
rem=K-c-h-J-O
comp=W+GG+[J>=0,J<=V,J<=a,O>=0,O<=K-h-c-a,O<=K-b-d]
branch("C7",comp+[b+c<=T,Y+h+Z<=T,y+J+O<=T,3*Y+K+b-Y+Z+y-Y<=3*T],
       rem>=0,room([b+c,Y+h+Z,y+J+O],[(rem,[1,2,3])]))
branch("C8",comp+[b+J+O+y-Y<=T,Y+h+Z<=T,2*b+J+O+y-Y+c<=2*T,3*Y+K+2*(b-Y)+y-Y+Z<=3*T],
       rem>=0,room([b+J+O+y-Y,Y+h+Z,b],[(c,[1,3]),(rem,[1,2,3])]))
branch("simple spectral exclusion", [s>2,s<=y,y>2,y<=U,u>=0,w>=0,u<=(7-s)/2,w<=(7-s)/2,star(s,u,w)],Or(u<=s,w<=s))
branch("p=U admissible middle step",ordered+[p==U],q+r<=T,H+q+B<=T,H+r+F<=T)
branch("strict intermediate constant",pivot+[p>3,p>=3+q],5*p+2+2*m+2*lo(m,p-3)<=20)
branch("C5 intermediate assertions",W+[z+Y+Z<=4],x-z<1,z+D<3,z>y-1,x>2)
branch("J intermediate constants",Jquery+[y+h+A>T],A>z,z>y-f,A+B>y+f,h+A<x+y+z-2,x+y+z-2<Q(13,3))
print("PASS",len(seen),"nonvacuous local branches.")
