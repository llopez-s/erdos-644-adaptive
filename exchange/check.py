"""Check the assignments and strict load comparisons in paper.tex.

Python 3.10+ standard library. Run without -O so assertions are active.
This does not check the limiting or the existence arguments.
"""
from itertools import product, combinations_with_replacement
from math import gcd


def masks():
    # Order P1R, P2, P3, Q1R, Q1-R, Q2R, Q3R, P1-R.
    # First three edges have bits 1,2,4. The new one has bit 8.
    types = (14, 5, 3, 9, 1, 10, 12, 6)
    count = 0
    for name, row in {
        "I": ("123", "1", "2", "3", "1/2/3", "1", "2", "3"),
        "II": ("12", "13", "1", "2", "1/2", "1/3", "1", "2"),
        "III": ("12", "13/23", "1", "2", "1/2", "3", "1", "2"),
        "w < 2": ("12", "13", "2", "1/2", "1/2", "1/3", "2", "12"),
        "v >= 3": ("12", "13", "2", "1", "1/2", "1/3", "2", "1"),
        "unequal": ("12", "13", "1/2", "2", "1/2", "1/3", None, "2"),
    }.items():
        for i,j in combinations_with_replacement(range(len(types)),2):
            if types[i] | types[j] != 15 or row[i] is None or row[j] is None:
                continue
            for a,b in product(row[i].split("/"),row[j].split("/")):
                assert set(a) & set(b), (name,i,j,a,b)
                count += 1
    print("Mask combinations checked",count)


def five():
    # B,C,E,F,S in this order. A point common to B,C,E is forbidden.
    out = set()
    for x in product((0,1), repeat=5):
        b,c,e,f,s=x
        if b*c*e or b*(c+e)*(f+s) or f*s*(b+c*e):
            continue
        out.add(x)
    expected = {"P": (1,1,0,0,0), "X": (1,0,1,0,0),
                "DFS": (0,0,1,1,1), "WFS": (0,1,0,1,1),
                "ZF": (0,1,1,1,0), "US": (1,0,0,0,1),
                "UF": (1,0,0,1,0), "ZS": (0,1,1,0,1)}
    names = {v:k for k,v in expected.items()}
    pairs = {frozenset([names.get(x),names.get(y)])
             for x,y in combinations_with_replacement(out,2)
             if all(i or j for i,j in zip(x,y))}
    assert pairs == {frozenset(q) for q in (
        ("P","DFS"), ("X","WFS"), ("ZF","US"), ("UF","ZS"))}
    print("Admissible five-edge columns",len(out),"pair types",len(pairs))


# Each row represents c + a.x >= 0 or > 0. No floating point.
class Form(tuple):
    def __neg__(self):
        return Form(-s for s in self)

    def __add__(self,other):
        if isinstance(other,int):
            return Form([self[0]+other,*self[1:]])
        return Form(a+b for a,b in zip(self,other,strict=True))

    __radd__=__add__

    def __sub__(self,other):
        return self + (-other)

    def __rsub__(self,other):
        return -self + other

    def __mul__(self,n):
        return Form(s*n for s in self)

    __rmul__=__mul__


def variables(n):
    return [Form(int(i==j) for j in range(n+1)) for i in range(1,n+1)]


def feasible(rows):
    # Fourier-Motzkin elimination. Normalize by positive common factors.
    while True:
        work={}
        for f,strict in rows:
            if not any(f[1:]):
                if f[0]<0 or (strict and f[0]==0):
                    return False
                continue
            g=gcd(*f)
            key=Form(x//g for x in f)
            work[key]=work.get(key,False) or strict
        if not work:
            return True
        def weight(i):
            return sum(f[i]>0 for f in work)*sum(f[i]<0 for f in work)
        j=min((i for i in range(1,len(next(iter(work))))
               if any(f[i] for f in work)), key=weight)
        lo,hi,rows=[],[],[]
        for f,st in work.items():
            (lo if f[j]>0 else hi if f[j]<0 else rows).append((f,st))
        for a,u in lo:
            for b,v in hi:
                rows.append((a*(-b[j])+b*a[j],u or v))


def check(weak,strict,positive):
    system=[(f,False) for f in weak]+[(f,True) for f in strict]
    assert feasible(system)
    for f in positive:
        assert not feasible(system+[(-f,False)]), f
    return len(positive)


def loads():
    n=0
    z,u,v,w,g=variables(5)
    common=[z,1-z,u,2-u,v,4-z-v,w,4-z-w,g,z-g,6-u-v-w-g]
    c=w+g
    n+=check(common,[3-c,2-w],
             [3-z,3-z-w,4-2*z-w,6-z-v,7-2*z-w-v])
    n+=check(common+[w-2],[3-c,3-v],
             [5-z-u,3-c,3-v,4-z-c])
    n+=check(common+[w-2,v-3],[3-c],
             [3-z-u,3-c,4-z-c,6-z-u-v,7-z-c-v])
    t,a,c,h,v=variables(5)
    common=[a,c,h,v,2+t-a,3-t-c,2-t-h,a-h,2*t-a+h,6-a-c-v]
    eps=[t,1-4*t]
    n+=check(common,eps+[3-h-v],[3-c,3-h-v,4-a,7-a-h-v])
    assert not feasible([(f,False) for f in common+[a-2,c-2,a+c-5,h+v-3]]
                        +[(f,True) for f in eps])
    n+=check(common+[c-2],eps+[2-a],[3-c,2-a,5-a-v,5-a-v])
    n+=check(common+[a-2,a-1-c],eps,[h-2+3*t,1+2*t-c])
    x,y,z,t,h,a,f=variables(7)
    n+=check([x-y,y-2,z,h,a-2,f,4-y-t-h,3-x+y+t-a,6-a-h-f],
             [8-3*x,5-x-y,x-2*y+2-t,3-y-z-t,t],
             [5-x-h,5-y-a,5-x,4-y-h,10-2*x-h-f,9-x-y-h-f])
    print("Strict load or size comparisons",n,"and one infeasible case")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    masks()
    five()
    loads()
