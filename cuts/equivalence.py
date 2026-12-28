"""Compare supplied CNF to an independent transcription locally, avoiding vacuity.

Substitute the minimum and Boolean definitions into every top-level clause.
Check each small group independently (no assumption that the whole CNF holds).
"""
from direct_model import q,Z,lo
from collections import Counter
import conditions
from linear import System

if not __debug__:
    raise SystemExit("Run without -O.")

class Tracker(System):
    def __init__(self):
        self.inside=True
        self.top=[]
        self.valuations={}
        super().__init__()
        self.inside=False
    def clause(self,*lits):
        super().clause(*lits)
        if not self.inside: self.top.append(self.clauses[-1])
    def either(self,*args):
        self.inside=True
        out=super().either(*args)
        self.inside=False
        return out
    def minimum(self,*args):
        self.inside=True
        var=super().minimum(*args)
        self.inside=False
        self.valuations[len(self.variables)]=args
        return var

ref=conditions.conditions()
conditions.System=Tracker
S=conditions.conditions()
for attr in ['variables','rows','definitions','clauses','ids','count']:
    assert getattr(ref,attr)==getattr(S,attr)
values={0:1}
def affine(row):
    return sum(Z.RealVal(str(a))*values[i] for i,a in row)
for i,name in enumerate(S.variables,1):
    if i in S.valuations:
        values[i]=lo(*(affine(S.lin(a).terms.items()) for a in S.valuations[i]))
    else: values[i]=Z.Real(name)
symbols={1:Z.BoolVal(True)}
symbols.update({atom:affine(row)>=0 for atom,row in S.rows.items()})
def lit(l): return symbols[l] if l>0 else Z.Not(symbols[-l])
def clause(xs): return Z.Or(*map(lit,xs))
for disj,var in S.definitions.items():
    symbols[var]=clause(disj)
print('variables',len(S.variables),'minima',len(S.valuations),'top',len(S.top),'ref',len(q),flush=True)

# Also prove the recorded definitions satisfy each generated auxiliary clause.
auxiliary=Counter(S.clauses)-Counter(S.top)
aux=[Z.simplify(clause(row)) for row in auxiliary]
def check(test):
    a=Z.SolverFor('QF_LRA')
    a.add(test)
    a.set(timeout=30000)
    state=a.check()
    if state!=Z.unsat:
        print('COUNTEREXAMPLE',state,flush=True)
        if state==Z.sat: print(a.model(),flush=True)
        raise AssertionError
for expr in aux:
    if not Z.is_true(expr): check(Z.Not(expr))
print('auxiliary clauses pass',sum(auxiliary.values()),flush=True)
generated=list(map(clause,S.top))
offset=0
tested=0
def equiv(name,n,j,nref=None):
    global offset,tested
    if nref is None: nref=n
    target=Z.And(*q[j:j+nref])
    source=Z.And(*generated[offset:offset+n])
    try: check(Z.Xor(source,target))
    except AssertionError:
        print(name,offset,n,j,nref)
        print('source',source,'target',target)
        raise
    offset+=n
    tested+=1
equiv('range',5,0)
equiv('G',14,5)
equiv('JG',1,48)
equiv('I',14,33)
equiv('small',1,47)
equiv('JI',1,49)
equiv('F',14,19)
equiv('i',5,50,4)
for j in range(4): equiv('R'+str(j+1),1,54+j)
for name,j in zip(('GI','IG','IF'),(58,95,132)):
    # q order: 0:14 geometry, 14:26 gaps, 26 C1,27 C2,28 pivot,29 C3,
    # 30 C4,31 direct,32:36 R0 C0 R1 C1,36 bridge.
    # supplied order: 10 geometry, 9 gap, C1,7 geometry,C2,...3 gap.
    # reorder q locally so each test only sees its own formula.
    geom=q[j:j+14]
    gaps=q[j+14:j+26]
    q[j:j+26]=[geom[a] for a in (2,3,0,1,4,5,6,7,8,13)]+gaps[:6]+gaps[9:]+geom[9:13]+gaps[6:9]
    equiv(name+' geometry',10,j)
    for k in range(3): equiv(name+' gap'+str(k),3,j+10+3*k)
    equiv(name+' C1',1,j+26)
    equiv(name+' overlap',7,j+19,4)
    equiv(name+' C2',1,j+27)
    equiv(name+' pivot',1,j+28)
    equiv(name+' C3',1,j+29)
    equiv(name+' C4',1,j+30)
    equiv(name+' gapRW',3,j+23)
    equiv(name+' bridge',1,j+36)
    equiv(name+' direct',1,j+31)
    for k in (0,2,1,3): equiv(name+' cuts'+str(k),3,j+32+k,1)
assert offset==len(generated)==203 and tested==63 and len(q)==169
print('PASS',tested,'two-way formula checks',len(generated),'source clauses against',len(q),'independent assertions')
