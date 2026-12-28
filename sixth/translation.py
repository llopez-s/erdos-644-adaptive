"""Check independent formulas against the candidate by groups, including minimum semantics."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
from independent import *
here=Path(__file__).resolve().parent
if len(sys.argv)>1:
    source_dir=Path(sys.argv[1]).resolve()
else:
    source_dir=here if (here/"conditions.py").is_file() else here.parent
if not (source_dir/"conditions.py").is_file():
    raise FileNotFoundError("Pass the directory containing conditions.py as the first argument")
sys.path.insert(0,str(source_dir))
from conditions import conditions
from linear import System

defs={}
skip={0}
minimum=System.minimum
def capture(self,*args):
    first=len(self.clauses)
    v=minimum(self,*args)
    ix=len(self.variables)
    defs[ix]=([dict(self.lin(arg).terms) for arg in args],self.clauses[first:])
    skip.update(range(first,len(self.clauses)))
    return v
System.minimum=capture
try:
    S=conditions()
finally:
    System.minimum=minimum

def expr(terms,variables):
    return sum(RealVal(str(k))*variables[i] for i,k in terms)
def decode(clause,variables):
    def literal(k):
        a=BoolVal(True) if abs(k)==1 else expr(S.rows[abs(k)],variables)>=0
        return a if k>0 else Not(a)
    return Or(*(literal(k) for k in clause))

raw=[RealVal(1),*map(Real,S.variables)]
assert S.clauses[0]==(1,) and len(defs)==38
projected=raw.copy()
for col,(terms,clauses) in defs.items():
    expected=raw[col]==lo(*(expr(t.items(),raw) for t in terms))
    actual=And(*(decode(c,raw) for c in clauses))
    s=SolverFor("QF_LRA")
    s.add(Xor(actual,expected))
    assert s.check()==unsat,(col,s.model())
    assert all(i<col for t in terms for i in t)
    projected[col]=lo(*(expr(t.items(),projected) for t in terms))

print("PASS",len(defs),"minimum definitions, independently over raw real variables")
source=[decode(c,projected) for k,c in enumerate(S.clauses) if k not in skip]
print(len(source),"source clauses outside arithmetic definitions")
ptr=0
for name,n,expected in independent_groups():
    actual=And(*source[ptr:ptr+n])
    ptr+=n
    check("unconditional equivalence of "+name,[],actual==expected)
assert ptr==len(source)==62 and len(S.clauses)==193
print("PASS all",len(S.clauses),"clauses.")
