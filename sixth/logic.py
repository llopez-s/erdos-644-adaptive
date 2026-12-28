"""Independent semantic replay and proof dependency audit. Uses the supplied system as input."""
import sys
from pathlib import Path
from z3 import *
if not __debug__: raise RuntimeError("Run without -O so that assertions are enabled.")
from independent import independent_groups
source=Path(__file__).resolve().parent
if len(sys.argv)>1: source=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(source))
from conditions import conditions
from linear import System
minimum=System.minimum
defs={}
def capture(self,*args):
    first=len(self.clauses)+1
    v=minimum(self,*args)
    ix=len(self.variables)
    for k in range(first,len(self.clauses)+1): defs[k]=ix
    return v
System.minimum=capture
try:
    s=conditions()
finally:
    System.minimum=minimum
variables=[RealVal(1)]+[Real("x%d"%i) for i in range(len(s.variables))]
raw={1:BoolVal(True)}
symbols={n:Bool("p%d"%n) for n in range(1,s.count+1)}
for n,terms in s.rows.items():
    raw[n]=sum(variables[i]*coeff for i,coeff in terms)>=0
def clause(lits,values):
    return Or(*[values[n] if n>0 else Not(values[-n]) for n in lits])
cnf=[None]+[clause(c,symbols) for c in s.clauses]
clauses=[None]+list(s.clauses)
dependencies={}
f=r=0
for step in (source/"certificate.txt").read_text(encoding="ascii").splitlines():
    tag,*values=step.split()
    data=[int(v) for v in values]
    if tag=="F":
        f+=1
        assert data and len(data)%2==0 and min(data[1::2])>0
        conclusion=[-l for l in data[::2]]
        sl=SolverFor("QF_LRA")
        sl.add(Not(clause(conclusion,raw)))
        deps=[]
    else:
        assert tag=="R"
        r+=1
        z=data.index(0)
        conclusion=data[:z]
        deps=data[z+1:]
        assert deps and min(deps)>=1 and max(deps)<len(cnf)
        sl=Solver()
        sl.add(*[cnf[k] for k in deps],Not(clause(conclusion,symbols)))
    assert sl.check()==unsat,(f,r,tag,sl.model())
    dependencies[len(cnf)]=deps
    cnf.append(clause(conclusion,symbols))
    clauses.append(tuple(conclusion))
assert not conclusion
print(f"PASS {f} arithmetic clauses refuted without using weights and {r} Boolean implications from cited premises without using the propagation order. The empty clause follows.")
used=set()
def reach(k):
    if k in used:return
    used.add(k)
    for j in dependencies.get(k,[]): reach(j)
reach(len(cnf)-1)
roots={k for k in used if k<=len(s.clauses)}
rows={abs(n) for k in used for n in clauses[k] if abs(n)>1}
columns={c for n in rows for c,_ in s.rows[n] if c}
print("Last clause",len(cnf)-1,"used initial",len(roots),"/",len(s.clauses),"used rows",len(rows),"columns",len(columns))
print("Used derived",len(used)-len(roots))
print("Used names",[s.variables[i-1] for i in sorted(columns)])
print("Used initial",sorted(roots))
groups=independent_groups()
nondefs=[k for k in range(2,len(s.clauses)+1) if k not in defs]
i=0
for title,count,formula in groups:
    selected=roots.intersection(nondefs[i:i+count])
    print(title,count,sorted(selected))
    if title in ('J','R direct','R two intervals','C direct','C two intervals'):assert not selected
    i+=count
assert i==len(nondefs)
assert (len(cnf)-1,len(roots),len(rows),len(columns),f,r)==(341,61,105,22,103,45)
sl=SolverFor("QF_LRA")
sl.add(*[clause(clauses[k],raw) for k in roots])
assert sl.check()==unsat
print("PASS the 61 native clauses are inconsistent on their own.")
sl=SolverFor("QF_LRA")
sl.add(*[g for title,_,g in groups if title not in ('J','R direct','R two intervals','C direct','C two intervals')])
assert sl.check()==unsat
print("PASS independent model without J and with only the third cut.")
