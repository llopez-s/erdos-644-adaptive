"""Independent finite incidence audit. No imports from the candidate implementation."""
from itertools import product, combinations_with_replacement
if not __debug__: raise RuntimeError("Run without -O so that assertions are enabled")

def points(labels, allowed):
    return [frozenset(c for c,b in zip(labels,v) if b)
            for v in product((False,True),repeat=len(labels))
            if allowed(frozenset(c for c,b in zip(labels,v) if b))]

def pairs(labels, allowed):
    return [(P,Q) for P,Q in combinations_with_replacement(points(labels,allowed),2)
            if set(labels)<=P|Q]

checked=[]
def verify(name, cases, options):
    n=0
    for p,q in cases:
        for a,b in product(options(p),options(q)):
            assert set(a)&set(b), (name,p,q,a,b)
            n+=1
    assert n>0
    checked.append(name)
    print(name,len(cases),"pair types",n,"mask pairs")

def anchors(p):
    return not set("123")<=p

def region(p):
    s=set("123")&p
    if len(s)==2: return "P"+next(iter(set("123")-s))
    if len(s)==1: return "Q"+next(iter(s))
    return "-"

def table(p):
    z=region(p)
    if z=="P1" and "H" in p: return "H"
    if z[0]=="Q" and "H" in p: return z+"*"
    return z

def opt(s): return s.split("/")
triple=pairs("123",anchors)
equal=dict(P1="12/34",P2="13/24",P3="14/23",Q1="13/24",Q2="14/23",Q3="12/34")
verify("Triple equal",triple,lambda p:opt(equal[region(p)]))
verify("Triple star",triple,lambda p:opt("123/"+region(p)[1]+"4") if region(p)[0]=="P" else [region(p)[1]])
four=pairs("123H",lambda p:anchors(p) and ("H" not in p or region(p) not in ("P2","P3")))
for name, row in {
    "F I":"123 1 2 3 1/2/3 1 2 3",
    "F II":"12 13 1 2 1/2 1/3 1 2",
    "F III":"12 13/23 1 2 1/2 3 1 2",
    "Middle overloaded":"123 1 2 12/3 1/2/3 1 2 13/23",
    "Middle relabelled":"123 1 2 2/3 1/2/3 1 2 23",
    "Minimum p<P+q":"123 1 1/2/3 2/3 1/2/3 1 - 23",
}.items():
    choices=dict(zip("H P2 P3 Q1* Q1 Q2* Q3* P1".split(),row.split()))
    cases=[(p,q) for p,q in four if "-" not in (choices[table(p)],choices[table(q)])]
    verify(name,cases,lambda p:opt(choices[table(p)]))
disjoint=[(p,q) for p,q in four if table(p)!="H" and table(q)!="H"]
verify("Disjoint overload",disjoint,lambda p:opt(dict(P1="12/13",Q1="1/23",P2="2",Q2="2",P3="3",Q3="3")[region(p)]))
def colour(p):
    z=region(p)
    cs=z[1] if z[0]=="P" else set("123")-set(z[1])
    return [mask for c in cs for mask in ([set("123")-{c}] if "H" in p else [{c},set("123")-{c}])]
verify("Colour parity",pairs("123H",anchors),colour)
def masks(a,b,c,extra):
    result="".join(i for i,yes in zip("123",(a,b,c)) if yes)
    return [result] if result or not extra else ["1","2","3"]
def band(p):
    b,e,r,w=(i in p for i in "BERW")
    return masks(b and e or r and w,b and r or e and w,e and r or b and w,b or e)
verify("Band",pairs("BERW",lambda p:not(set("BE")<=p and set("RW")&p)),band)
def ok(p):
    B,C,E,R,W,H=(i in p for i in "BCERWH")
    return not (B and C and E or R and B and (C or not E)
                or W and (B and E or C and not B and not E or C and E and R)
                or H and W and C)
def tags(p):
    B,C,E,R,W,H=(i in p for i in "BCERWH")
    X,Y,Z=B and E,B and C,C and E
    D,V=B and not (C or E),E and not (B or C)
    return B,C,E,R,W,H,X,Y,Z,D,V
def comparison(n,p):
    B,C,E,R,W,H,X,Y,Z,D,V=tags(p)
    if n in ("1a","1b","2"):
        a=Y or Z and R or V and R and (n!="2" or W) or D and W and n!="1b"
        b=Y and W or X and R or Z and W or n=="1b" and Z and R
        if n=="1b" and D and W or n=="2" and V and R and not W:return ["1","2"]
        return masks(a,b,False,False)
    if n=="3":
        if X: return opt("1/23")
        if Z: return opt("12")
        if Y: return opt("13" if W else "13/23")
        if V: return opt("12/3")
        if D: return opt("1/2")
        return [""]
    if n=="4":
        if Y and not(W or H) or D and W and not H: return ["1","2"]
        return masks(Y and W or E and H,Z or V and W or B and H,False,False)
    if n=="5":
        if Y and not W:return ["13","23"]
        return masks(X or Y and W or Z and W,Z or D or Y and W,Y or V,False)
    if n=="6":
        both=(Y or Z) and W
        return masks(both,both or Z or D and W,both or Y or V and W,X or (D or V) and not W)
    if n in ("7","8"):
        if Y and W: return ["123"]
        if C and R: return ["1"] if n=="7" else ["1","3"]
        if D and W: return ["1"] if n=="7" else ["13"]
        if B and R or Z and W:return ["2"]
        if R and W or Y and not W:return ["3"] if n=="7" else ["1"]
        return ["1","2","3"] if R else [""]
for n in ("1a","1b","2","3","4","5","6","7","8"):
    if n in ("1a","1b","2"): cases=pairs("BCERW",ok)
    if n in ("3","5","6"): cases=pairs("BCEW",ok)
    if n=="4": cases=pairs("BCEWH",ok)
    if n in ("7","8"):
        # Retain E as auxiliary info, without requiring the pair to hit E.
        cases=[(p,q) for p,q in combinations_with_replacement(points("BCERW",ok),2) if set("BCRW")<=p|q]
    verify("C"+n,cases,lambda p:comparison(n,p))
def required_product(p,q):
    B,C,E,R,W,H,X,Y,Z,D,V=tags(p)
    b,c,e,r,w,h,x,y,z,d,v=tags(q)
    return (X and (y or z) and w or Y and W and z or Z and W and y
            or Y and v and w or Z and d and w or Y and W and v or Z and W and d)
for p,q in combinations_with_replacement(points("BCEW",ok),2):
    hits=set("BCEW")<=p|q
    listed=required_product(p,q) or required_product(q,p)
    assert hits==listed, (p,q,hits,listed)
print("PASS the C5/C6 product list is exact.")


def newallowed(p):
    B,C,E,R,W,H,X,Y,Z,D,V=tags(p)
    return not (B and C and E or W and (X or C and not B and not E)
                or H and (Z or Y and not W))
def first(p):
    B,C,E,R,W,H,X,Y,Z,D,V=tags(p)
    if X or Y or Z:
        return ["123" if H else "1" if X else "2" if Y else "3"]
    if B or E or C:
        return ["1" if C else "2" if E else "3"] if H else ["1","2","3"]
    return [""]
def second(p):
    B,C,E,R,W,H,X,Y,Z,D,V=tags(p)
    if E and not (Z or H): return ["1","2"]
    return masks(Z or B and H,Y or E and H,False,False)
verify("C9 contact 1",pairs("BCEH",lambda p:not set("BCE")<=p and not set("CEH")<=p),first)
verify("C9 contact 2",pairs("BCEWH",newallowed),second)
for p in points("BCERW",ok):
    B,C,E,R,W,H,X,Y,Z,D,V=tags(p)
    for (first_edge,second_edge,earlier,expected) in [
        (B,E,R,(V and R and W,False,X and R,False,(V or Z) and R and not W,R and W and not (B or C or E))),
        (E,B,C,(Y and W,Z and W,False,Z and not W,Y and not W,False))]:
        a,b,c=first_edge,second_edge,W
        calculated=tuple(earlier and case for case in (b and c,a and c,a and b,a and not (b or c),b and not (a or c),c and not (a or b)))
        assert calculated==expected,(p,calculated,expected)
print("PASS both complete trace tables.")
assert len(checked)==22
print("PASS all",len(checked),"assignments cover every required pair.")
