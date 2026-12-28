"""Independent transcription of the mathematical constraints as real formulas.
No manuscript software is imported. Run python -B direct_model.py from any folder.
"""
import z3 as Z
from functools import reduce
from time import perf_counter

def lo(*items):
    return reduce(lambda a,b:Z.If(a<=b,a,b),items)
def hi(*items):
    return reduce(lambda a,b:Z.If(a>=b,a,b),items)
def pos(a): return hi(a,0)
def token(prefix,names):
    return [Z.Real(prefix+s) for s in names.split()]

half=Z.RealVal("49/2")
U=Z.RealVal("98/3")
x,y,z=Z.Reals('x y z')
D=73-x-y
M=85-2*y
S=24-pos(U-M)
q=[]
add=q.extend
def avoid(*items): q.append(Z.Not(Z.And(*items)))
def gap(a):
    add([a>=0,Z.Or(a<=S,a>=y),Z.Or(a>U,a<=M)])

def reply(tag,l,r,shift):
    h,c,j,a=token(tag,'h c j a')
    outside=73-h-c-a
    add([h>=0,h<l,c>=l,h<r+c-37,j>=0,j<=z+12-l+shift,c<=73-r-z+j,
        a>=0,a<=73-l-z,outside>=0,h<=S])
    gap(c)
    return (h,c,j,a,outside)

def fits(p,m,n,nu,delta):
    static=Z.And(m+delta+nu<=61,n+delta+nu<=49,2*m+delta<=49,m+n+2*delta<=p+37,
                 2*n+2*delta<=2*p+25,nu+2*m+n+3*delta<=98)
    E=hi(73-p-(U-12),12+m)+delta
    adaptive=Z.And(m<=73-U,nu+delta<=U-12,n+M<=61,
             m+E+delta<=61,n+U+m+E+delta<=122,n+73-p+E+delta<=122)
    return Z.Or(static,adaptive)

def cuts(P,I,J,row):
    eps=97-sum(P)
    s=I[1]+I[2]+J[0]
    gamma=I[0]+J[1]+J[2]+eps-y+12
    eta=pos(gamma-I[0])
    c3=lo(eta,J[2])
    c=(J[0],eta-c3,c3)
    m=sum(c)
    delta=[m-ck for ck in c]
    denom=[hi(half-eps-di/2,49-pi-di) for di,pi in zip(delta,P)]
    bottom=[hi(base,(pi+eps-di)/2) for base,pi,di in zip([gamma-eta,I[1],I[2]],P,delta)]
    tmax=lo(P[0],U-12-eta)
    cond=[]
    if row==1:
        vmax=U-12-delta[1]
        cond=[2*M<=73-2*eps+delta[k] for k in (0,1)]
    else:
        tmax=lo(tmax,denom[0])
        vmax=denom[1]
    v=lo(P[1],vmax,61-m-bottom[0]-bottom[2])
    w=hi(bottom[2],61-m-tmax-v)
    e=w+delta[2]+P[2]-49
    a=73-P[2]-v-c[0]
    alt=Z.Or(2*w+delta[2]<=49-2*eps,e<=0,
           Z.And(e<=U-y,e+a<=hi(y,37+s-y)))
    avoid(s<y,c[1]<=J[1],v>=bottom[1],bottom[0]<=tmax,w<=P[2],alt,*cond)

def one_row(name,l,r,R,A,s):
    h,_,g,a,e=R
    m,n,_,_,eA=A
    b,V,Y,Zd,J,L=token(name,'b V Y Z J O')
    d=V+Zd
    v=73-l-z
    rho=z-l+half-12-s
    lam=lo(pos(rho),49-h-l,eA)
    add([Y>=0,Y<=half,b>=Y,b<=Y+D,V>=0,V<=v,Zd>=0,Zd<=l+12-half+lam,
         Y+Zd<=l+12+lam,J>=hi(0,V+a-v),J<=lo(a,V),L>=0,L<=lo(e,73-b-d),l+b+d<97])
    for s1 in b,d,J+L,Y+Zd: gap(s1)
    avoid(r+a+g<=61,r+a+2*g+h+b+Zd<=122)
    avoid(r+g+b-Y+J<=61,r+g+b+h+Zd+a<=122,Y+h+Zd<=61)
    avoid(fits(l,m,n,lo(n,V+pos(-rho)),eA-lam))
    add([r+Y>49])
    avoid(d+z<=49,2*(z+V)<=2*l+25)
    sR=h+a+g
    avoid(sR<=61,l+J+L<=61,l+d+sR+L<=122,2*sR+b<=122,
          2*sR<=37+b,3*sR<=98+b,2*sR+l+d+L-b<=98)
    for num in (0,1):
        cuts((d,b,l),(J,0,h),(0,a+g-J,L),num)
        cuts((b,d,l),(Y,Zd,0),(z-Zd,r-Y,0),num)
    N=85-l-r
    avoid(N<=U,fits(l,l+N-37,N,pos(lo(b,d)-r+12),73-b-d))

add([x>=y,y>25,2*x+y<=85,z>x-12,z<x+y-37])
G=reply('G',x,y,0)
F=reply('F',x,y,pos(G[0]-D))
I=reply('I',y,x,0)
p,r,t=I[1],x,I[0]
h0=hi(2*p-49,p+r+t-61)
j0=h0+73-p-r
c0=49-p
w0=hi(y,37-r+c0)
a0=2*w0+pos(c0-h0)
avoid(p>=y,r>=y,r<=U,j0<y,p+r<=37+y,2*r+t<=49+y,t+12<=w0,r+t+24<=a0,p+36<=a0)
for R,rr in ((G,y),(I,x)):
    avoid(rr+z+R[0]<=61,R[1]+rr+z-25<=49)
i=Z.Real('i')
add([i>=0,i<=F[0],F[0]-i<=D,i<=x-hi(G[0],D)])
A=x+73-y-z+G[2]+F[2]
B=y+lo(G[3],F[3])+G[2]
avoid(A<=61,B<=61,A+B+F[0]-i<=122)
avoid(A-G[2]<=61,B+F[0]<=61)
avoid(y+i+F[2]+F[3]<=61,z+i+D<=61,A-G[2]<=61)
avoid(y+F[3]+F[2]<=61,z+F[0]<=61,A-G[2]<=61,73+x+F[0]+F[2]<=122,146+i+2*F[2]+F[3]<=183)
base_len=len(q)
sGI=lo(G[2]+I[2],z+12-y)
one_row('GI',x,y,G,I,sGI)
one_row('IG',y,x,I,G,sGI)
one_row('IF',y,x,I,F,lo(I[2]+F[2],hi(z+12-y,G[2]+F[2])))
if __name__=="__main__":
    for where,count in [('before comparisons',base_len),('complete',len(q))]:
        a=Z.SolverFor('QF_LRA')
        a.set(timeout=180000)
        a.add(q[:count])
        t0=perf_counter()
        status=a.check()
        print(where,count,status,perf_counter()-t0,flush=True)
        expected = Z.unsat if where == 'complete' else Z.sat
        if status != expected:
            if status == Z.sat:
                print(a.model())
            if status == Z.unknown:
                print(a.reason_unknown())
            raise SystemExit("Expected " + str(expected) + ", got " + str(status))
