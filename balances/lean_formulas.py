"""Read the displayed arithmetic sublanguage of Statement.lean, without Lean or candidate Python.
This is formula equivalence for fully parenthesized real expressions, not Lean elaboration.
"""
import re,sys
from pathlib import Path
from independent import *

def find_statement():
    if len(sys.argv)>1:
        target=Path(sys.argv[1]).resolve()
        return target/"Statement.lean" if target.is_dir() else target
    here=Path(__file__).resolve().parent
    for target in (here,here.parent,here/"lean",here.parent/"lean"):
        if (target/"Statement.lean").is_file():return target/"Statement.lean"
    raise FileNotFoundError("Pass the generated Statement.lean as the first argument")

path=find_statement()
text=path.read_text(encoding="utf-8")
profile=text.split("structure Profile where")[1].split("noncomputable def")[0]
names=re.findall(r"^  (\w+) : ℝ$",profile,re.M)
assert set(names)==set("x y z h c g a b V Y Z J O".split())
env={"p."+s:Real(s) for s in names}

def parse(expr):
    tokens=re.findall(r"p\.\w+|m[0-9]+ p|min|[0-9]+|[()+*/-]",expr)
    assert "".join(tokens).replace(" ","")==expr.replace(" ",""),expr
    stream=iter(tokens)
    def one():
        tok=next(stream)
        if tok.isdigit():return RealVal(tok)
        if tok=="min":return lo(one(),one())
        if tok=="-":return -one()
        if tok=="(":
            left=one()
            op=next(stream)
            if op==")":return left
            right=one()
            assert next(stream)==")"
            if op=="+":return left+right
            if op=="-":return left-right
            if op=="*":return left*right
            if op=="/":return left/right
            raise ValueError(op)
        return env[tok]
    ans=one()
    assert next(stream,None) is None
    return ans
for name,formula in re.findall(r"^noncomputable def (m[0-9]+) \(p : Profile\) : ℝ := (.+)$",text,re.M):
    assert name+" p" not in env
    env[name+" p"]=parse(formula)
assert len(env)==51
def cmp(formula):
    l,op,r=re.split(r"\s+(≤|<)\s+",formula.strip())
    a,b=parse(l),parse(r)
    return a<=b if op=="≤" else a<b
tail=text.split("structure Requirements (p : Profile) : Prop where")[1].split("\nend ")[0].strip()
req=[]
for elem in re.split(r"(?:^|\n)\s*req[0-9]+ : ",tail):
    if elem.strip():req.append(Or(*(cmp(t) for t in elem.split("∨"))))
print("Parsed",len(names),"real coordinates,",len(env)-len(names),"definitions and",len(req),"requirements")
ptr=0
for name,n,expected in independent_groups():
    actual=And(*req[ptr:ptr+n]);ptr+=n
    check("Lean formula equivalence "+name,[],actual==expected)
assert ptr==len(req)
print("PASS displayed real formulas in",path)
print("This is not Lean typechecking.")
