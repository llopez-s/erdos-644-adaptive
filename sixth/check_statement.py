"""Independent check of the numerical statement for the 5/6 note.

This file reads text only. It imports no verifier, generator, or solver.
'paper' below is a human transcription of the mathematical conditions in
paper.tex, pivots.tex, responses.tex, forcing.tex and closing.tex, not a LaTeX parser.
The symbolic absolute-value normalization follows balances/check_statement.py.
The Lean parser intentionally handles just the restricted emitted grammar.
Check the Lean proofs separately with lean_check.py --mathlib ....
"""
import argparse
from collections import Counter
from fractions import Fraction as Qrat
from hashlib import sha256
from math import gcd
from pathlib import Path
import re


def require(test, reason):
    if not test:
        raise ValueError(reason)


class Expr:
    """Affine forms over rationals, coordinates and interned absolute values."""
    magnitudes = {}

    def __init__(self, value=0):
        if isinstance(value, Expr):
            self.terms = value.terms
        elif isinstance(value, dict):
            self.terms = {s: q for s, q in value.items() if q}
        elif isinstance(value, str):
            self.terms = {value: Qrat(1)}
        else:
            require(type(value) in (int, Qrat), "inexact scalar")
            self.terms = {"": Qrat(value)} if value else {}

    def key(self):
        return tuple(sorted(self.terms.items()))

    def scalar(self):
        require(self.terms.keys() <= {""}, "expected scalar")
        return self.terms.get("", Qrat())

    def __neg__(self):
        return Expr({s: -q for s, q in self.terms.items()})

    def __add__(self, other):
        d = self.terms.copy()
        for s, q in Expr(other).terms.items():
            d[s] = d.get(s, 0) + q
        return Expr(d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if self.terms.keys() <= {""} and Expr(other).terms.keys() - {""}:
            return Expr(other) * self.scalar()
        a = Expr(other).scalar()
        return Expr({s: a*q for s, q in self.terms.items()})

    __rmul__ = __mul__

    def __truediv__(self, other):
        a = Expr(other).scalar()
        require(a != 0, "zero divisor")
        return self * (1/a)

    def __abs__(self):
        # |x| = |s| |x/s|, allowing e.g. max(a,b) = -min(-a,-b)
        if self.terms.keys() <= {""}:
            return Expr(abs(self.scalar()))
        s = self.key()[0][1]
        k = (self/s).key()
        name = self.magnitudes.setdefault(k, f"@{len(self.magnitudes)}")
        return abs(s) * Expr(name)

    def literal(self, strict):
        # (strict, row) denotes row > 0 or row >= 0. Scale positively only.
        k = self.key()
        return strict, (self/abs(k[0][1])).key() if k else ()

    def __ge__(self, other):
        return (self - other).literal(False)

    def __gt__(self, other):
        return (self - other).literal(True)

    def __le__(self, other):
        return (other - self).literal(False)

    def __lt__(self, other):
        return (other - self).literal(True)


def opposite(lit):
    strict, key = lit
    return (not strict, tuple((s, -v) for s, v in key))


def low(a, b, *rest):
    if rest:
        b = low(b, *rest)
    return (Expr(a) + b - abs(Expr(a)-b))/2


def high(a, b, *rest):
    if rest:
        b = high(b, *rest)
    return (Expr(a) + b + abs(Expr(a)-b))/2


FIELDS = "x y z h c g a b V Y Z J O".split()


def paper():
    """Direct transcription, preserving equation numbers and fit negation."""
    out = {}

    def clause(num, label, *terms):
        require(num not in out and all(type(t) is tuple for t in terms),
                f"duplicate or constant-only requirement {num} {label}")
        out[num] = label, Counter(terms)

    def forbid(num, label, *fit):
        clause(num, label, *(opposite(t) for t in fit))

    def units(num, label, *items):
        for i, t in enumerate(items):
            clause(num+i, label, t)

    x,y,z,h,c,g0,a,b,V,Y,Z,J,L = map(Expr, FIELDS)
    K,f,T,Q,P,U,Lam = 6,1,5,4,3,Qrat(8,3),2
    l,r = x,y
    D,v,e = K-x-y, K-x-z, K-h-c-a
    M = 7-2*y
    S0 = 2-high(U-M,0)
    d = V+Z
    eps = 8-(l+b+d)
    units(2, "range", x>=y,y>2,2*x+y<=7,x-f<z,z<x+y-P)
    units(10, "G", 0<=h,x<=c,h<y+c-P,0<=g0,g0<=z+f-x,
          c<=K-y-z+g0,0<=a,a<=v,e>=0)
    clause(19, "J", r+z+h>T,c+r+z-2>Q)
    units(20, "W", Y<=b,b<=Y+D,0<=Y,Y<=2,0<=V,V<=v,0<=Z,
          Z<=l+f-2,Y+Z<=l+f,eps>0)
    units(42, "W overlaps", 0<=J,V+a-v<=J,J<=a,J<=V,0<=L,L<=e,L<=K-b-d)
    for n, s in ((30,b),(33,d),(36,Y+Z),(54,J+L)):
        clause(n, "intersection", s>=0)
        clause(n+1, "band", s<=S0,s>=y)
        clause(n+2, "G upper", s<=M,s>U)
    clause(41, "C1", r+a+g0>T,r+a+2*g0+h+b+Z>2*T)
    # The extra disjunct in C2 is stated in the finite-contradiction section.
    # In fact it is impossible already: T-(Y+h+Z) equals four slacks, the first strict.
    slacks = ((r+c-P)-h, (K-r-z+g0)-c, (z+f-l)-g0, (l+f)-Y-Z)
    require((T-(Y+h+Z)-sum(slacks)).key() == (), "C2 identity")
    for n, gap in zip((12,15,14,28), slacks):
        require(gap.literal(n == 12) in out[n][1], "C2 slack not imposed")
    clause(49, "C2",r+g0+b-Y+J>T,r+g0+b+h+Z+a>2*T,Y+h+Z>T)
    clause(50, "C3",r+Y>Q)
    clause(51, "C4",d+z>Q,z+V+Y>l+P,2*(z+V)>2*l+Lam+D-b+Y)
    clause(39, "C5",z+Y+Z>Q)
    clause(40, "C6",l+Y+Z>T,r+d>T,z+b>T,2*(Y+Z)>l+P)
    sides = {1:(c,b-Y), 2:(h,Z), 3:(J+L,r-Y)}
    forbid(53, "C7", *(Y+A+B<=T for A,B in sides.values()),
           3*Y+K+sum(B for A,B in sides.values())<=3*T)
    a1,b1 = sides[1]
    aa,bb = sides[3]
    ab,bc = sides[2]
    forbid(52, "C8", Y+b1+aa+bb<=T,Y+ab+bc<=T,
           2*Y+2*b1+aa+bb+a1<=2*T,3*Y+K+2*b1+bb+bc<=3*T)

    # C9 negates eight simultaneous weak inequalities, in order.
    tX,tY = l-r+z-f,2*r-Q
    S = f+l+tY
    forbid(57, "C9", tY<=Y, S+eps<=T,
           2*(S-Q+r)<=Q, 2*tY+2*K-l-r-Y-d<=Q,
           2*tX+D-b+Y+K-l-z-V<=Q, S+f+z+K-l-b<=2*Q,
           S+T-r+K-l-d<=2*Q, 2*S+K-b-d<=2*Q)
    # The seventh literal in the export reuses a signed row from the gap.
    require((d<y) in out[57][1], "C9 seventh term did not reduce to d < y")

    for target, doubles, common, private, n1, n2 in (
            ("R", (d,b,l), (J,0,h), (0,a+g0-J,L), 93,116),
            ("C", (b,d,l), (Y,Z,0), (z-Z,r-Y,0), 149,172)):
        p1,p2,p3 = doubles
        i1,i2,i3 = common
        j1,j2,j3 = private
        theta = high(y,P+(i2+i3+j1)-y)
        gamma = i1+j2+j3+eps-y+f
        eta = high(gamma-i1,0)
        cap = U-f
        c1 = j1
        # eta >= 0 by definition, hence min(eta,0) is identically 0.
        c3 = low(eta,j3) if target == "R" else 0
        c2 = eta-c3

        def cuts(c2,c3):
            m = c1+c2+c3
            D1,D2,D3 = m-c1,m-c2,m-c3
            v0 = high(i2,(p2+eps-D2)/2)
            w0 = high(i3,(p3+eps-D3)/2)
            d2,d3 = theta-2*f-c3,theta-2*f-c2
            return T-m, D1,D2,D3, v0,w0,d2,d3

        def safe(index,p,delta):
            # The first double has a different endpoint from the other two.
            F = P+y-p1-eps-j2-j3 if index==1 else Q-p-delta
            return high(Qrat(Q,2)-eps-Expr(delta)/2,F)

        def intervals(t,c2,c3):
            B,delta1,delta2,delta3,v0,w0,d2,d3 = cuts(c2,c3)
            # Direct definition in the trace lemma. This also checks the
            # two different simplified formulas for delta_* in the export.
            gain = y-f-eps-j2-j3+delta1+low(0,t-i1)
            A = B-t
            Vstar = low(p2,Q-p2-delta2+U-y+gain,(A+d2+gain)/2)
            Wstar = low(p3,Q-p3-delta3+U-y+gain,(A+d3+gain)/2)
            return gain>=0,v0<=Vstar,w0<=Wstar,v0+w0<=A,A<=Vstar+Wstar

        B,D1,D2,D3,v0,w0,d2,d3 = cuts(c2,c3)
        t0 = high(gamma-eta,(p1+eps-eta)/2)
        tmax = low(p1,cap-eta,safe(1,p1,D1))
        vcut = low(p2,safe(2,p2,D2),B-t0-w0)
        wcut = high(w0,B-tmax-vcut)
        e3 = wcut+D3+p3-Q
        first = (c2<=j2,vcut>=v0,tmax>=t0,wcut<=p3)
        forbid(n1, target+" first, weighted", *first, 2*wcut+D3<=Q-2*eps)
        forbid(n1+1, target+" first, e3", *first, e3<=0)
        forbid(n1+2, target+" first, pair", *first, e3<=U-y,e3+K-p3-vcut-c1<=theta)
        rho = y-f-eps-j2-j3+eta
        upper = low(p1,cap-eta,B-v0-w0,B+d2+rho-2*v0,B+d3+rho-2*w0)
        t = low(upper,safe(1,p1,D1))
        gain,vok,wok,_,combined = intervals(t,c2,c3)
        # v0+w0 <= B-t follows from the third argument B-v0-w0 of upper.
        forbid(n2, target+" second",c2<=j2,t>=t0,gain,vok,wok,combined)
        if target == "C":
            c2 = low(j2,2*cap-p1-eps)
            t = cap-c2
            # Recompute the trace lemma with the new cut, including delta_*.
            require((T-(j1+c2)-t-(K-U-j1)).key()==(), "third choice budget")
            forbid(193, "C third",0<=c2,c2<=j2,c2<=cap,cap<=p1+c2,
                   low(M,U)<=Q+y-p1-eps-j2+c2,c2+p1+eps<=2*cap,
                   *intervals(t,c2,0))
    return out


class Parser:
    """Numbers, coordinates, earlier minima, negation, four operations, min."""
    lex = re.compile(r"p\.[A-Za-z]+|m[0-9]+ p|min|[0-9]+|[-+*/()≤<]")

    def __init__(self, src, symbols):
        self.rest = src.strip()
        self.symbols = symbols

    def take(self):
        m = self.lex.match(self.rest)
        require(m, "bad syntax "+repr(self.rest[:70]))
        self.rest = self.rest[m.end():].lstrip()
        return m[0]

    def expr(self):
        tok = self.take()
        if tok.isdigit():
            return Expr(int(tok)), ()
        if tok in self.symbols:
            return self.symbols[tok], ()
        if tok == "-":
            e,args = self.expr()
            require(not args, "unexpected nested min")
            return -e, ()
        if tok == "min":
            a,aa = self.expr()
            b,bb = self.expr()
            require(not aa, "expected right association")
            return low(a,b), (a,) + (bb or (b,))
        require(tok == "(", "unknown term "+tok)
        left,ll = self.expr()
        op = self.take()
        if op == ")":
            return left,ll
        require(op in "+-*/", "bad op "+op)
        right,rr = self.expr()
        require(not ll and not rr and self.take() == ")", "bad expression")
        return {"+":Expr.__add__, "-":Expr.__sub__, "*":Expr.__mul__,
                "/":Expr.__truediv__}[op](left,right), ()

    def relation(self):
        a,aa = self.expr()
        rel = self.take()
        b,bb = self.expr()
        require(rel in ("≤","<") and not aa and not bb and not self.rest, "bad relation")
        return a<=b if rel == "≤" else a<b


def parse(src, raw=False):
    header = (r"import Mathlib\.Basic\.Real\.Basic\n\n-- [^\n]*\n"
              r"set_option maxHeartbeats 0\nset_option maxRecDepth 8192\nnamespace Erdos644\n\n"
              r"/-! (?:(?!-/|/-)[\s\S])*?-/\n\nstructure Profile where\n")
    m = re.match(header,src)
    require(m, "unexpected header")
    suffix = "\n\nend Erdos644\n"
    require(src.endswith(suffix), "unexpected suffix")
    fields,defs,reqs = src[m.end():-len(suffix)].split("\n\n")
    require(fields.splitlines()==[f"  {n} : ℝ" for n in FIELDS], "bad Profile")
    symbols = {"p."+n: Expr(n) for n in FIELDS}
    mins,actual = {},{}
    for line in defs.splitlines():
        m = re.fullmatch(r"noncomputable def m(\d+) \(p : Profile\) : ℝ := (.+)", line)
        require(m, "bad definition "+line[:70])
        n = int(m[1])
        require(n not in mins,"duplicate minimum")
        p = Parser(m[2], symbols)
        result,args = p.expr()
        require(not p.rest and 2<=len(args)<=5, f"bad minimum m{n}")
        mins[n] = args
        symbols[f"m{n} p"] = Expr(f"#{n}") if raw else result
    require(set(mins)=={4,*range(15,52)}, "minimum indices")
    require(Counter(map(len,mins.values()))=={2:26,3:10,5:2}, "minimum arities")
    title,*rest = reqs.replace("\n    "," ").splitlines()
    require(title=="structure Requirements (p : Profile) : Prop where", "bad Requirements")
    for line in rest:
        m = re.fullmatch(r"  req(\d+) : (.+)",line)
        require(m,"bad requirement "+line[:70])
        n = int(m[1])
        require(n not in actual,"duplicate requirement")
        actual[n] = Counter(Parser(t,symbols).relation() for t in m[2].split(" ∨ "))
    return symbols,mins,actual


def statement(src, expected):
    _,_,actual = parse(src)
    require(expected.keys()==actual.keys(), "missing or extra requirements")
    errors = [f"req{n} {label}" for n,(label,c) in expected.items() if actual[n]!=c]
    require(not errors,"mismatched paper clauses "+", ".join(errors))
    return sum(sum(c.values()) for c in actual.values())



# Pin LF-normalized copies of the three hand-reviewed, non-generated modules.
# A changed bridge or conclusion needs a new review, not a silent update.
HAND = {
    "AffineCore": "f30b96845493234fa04507a3855682e9a981aa3bc657ecb2f0e79b1ad6efca76",
    "RealBridge": "08aa39a712c7804436c8c2e64f256ad9c7e96ffa22a7133a8a52b89cca39c1a4",
    "Infeasible": "18cdd209630c6327c86b8a2d4f7c6d2a2b71a8d09ad7b95e899b12161c178e2d",
}


def exports(root):
    names = (*HAND, "Statement","Atoms","Clauses","Transfer","Arithmetic","Propagation")
    return {n:(root/f"{n}.lean").read_text(encoding="utf-8") for n in names}


def reference(s):
    if s in ("True","¬ True"):
        return 1 if s=="True" else -1
    m = re.fullmatch(r"(¬ )?a([0-9]+) x",s)
    require(m and 2<=int(m[2])<=300, "invalid reference "+s)
    return int(m[2])*(-1 if m[1] else 1)


def parse_theorems(text, shape):
    """Read clause statements from their Lean implications to False."""
    out = {}
    chunks = re.split(r"(?m)^theorem c(?=\d+ )",text)[1:]
    for chunk in chunks:
        head,proof = chunk.split("\n",1)
        m = re.fullmatch(r"(\d+) \(x : Point\)( \(_?h : Constraints x\))? : (.*) :=",head)
        require(m and bool(m[2])==(shape!="F"), "bad theorem signature "+head[:90])
        n = int(m[1])
        require(n not in out, f"duplicate c{n}")
        terms = m[3].split(" → ")
        require(terms.pop()=="False", f"bad target c{n}")
        out[n] = tuple(-reference(t) for t in terms),proof.split("\n\n",1)[0].splitlines()
    return out


def rows_and_clauses(files,src):
    require(files["Statement"]==src, "Statement differs from export")
    for n,digest in HAND.items():
        require(sha256(files[n].encode()).hexdigest()==digest, f"changed reviewed module {n}")
    for name,text in files.items():
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",text),
                f"unexpected keyword in {name}")
    symbols,mins,reqs = parse(src,raw=True)
    vector = files["Transfer"].split("noncomputable def vector (p : Profile) : Vars\n")[1]
    vector, _ = vector.split("  | _ => 0\n\nnoncomputable def pt (p : Profile) : Point := realPoint (vector p)")
    cols = [Expr(1)]
    free = iter(FIELDS)
    expected_vector = ["  | 0 => 1"]
    for i in range(1,52):
        name = f"m{i} p" if i in mins else "p."+next(free)
        cols.append(symbols[name])
        expected_vector.append(f"  | {i} => {name}")
    require(vector.splitlines()==expected_vector, "mismatched vector")
    rows, affine = {},{}
    atom_lines = [line for line in files["Atoms"].splitlines() if line.startswith("def ")]
    require(len(atom_lines)==598,"wrong number of rows or atoms")
    for i in range(2,301):
        r,a = atom_lines[2*(i-2):2*(i-1)]
        m = re.fullmatch(fr"def r{i} : Row := \[(.*)\]",r)
        require(m and a==f"def a{i} (x : Point) : Prop := x.test r{i}", f"bad row link a{i}")
        row = []
        for term in m[1].split(", "):
            hit = re.fullmatch(r"\((\d+),(-?\d+)\)",term)
            require(hit,"bad row term "+term)
            j,k = int(hit[1]),int(hit[2])
            require(0<=j<=51 and k and (not row or j>row[-1][0]),f"bad column r{i}")
            row.append((j,k))
        require(gcd(*(k for j,k in row))==1 and row[-1][0]>0, f"nonprimitive or constant r{i}")
        rows[i] = tuple(row)
        affine[i] = sum((k*cols[j] for j,k in row),Expr(0))
    require(len(set(rows.values()))==299, "repeated row")

    sems = re.findall(r"(?m)^theorem sem(\d+) \(p : Profile\) : a(\d+) \(pt p\) ↔ (.+) := by\n"
                      r"  change (.+)\n  apply compareReal _ _ _ \((\d+|\(\d+ / \d+\))\) \(by norm_num\)\n"
                      r"  push_cast\n  ring$",files["Transfer"])
    require(len(sems)==299, "missing semantic lemma")
    scales = Counter()
    direct = ["1"] + [line.split(" => ")[1] for line in expected_vector[1:]]
    for i,(tag,atom,ineq,expanded,factor) in enumerate(sems,2):
        scale = Qrat(factor.strip("()").replace(" ",""))
        require(int(tag)==int(atom)==i and scale>0, f"bad target or scale sem{i}")
        p = Parser(ineq,symbols)
        lhs,aa = p.expr()
        require(p.take()=="≤",f"strict sem{i}")
        rhs,bb = p.expr()
        require(not aa and not bb and not p.rest and
                ((rhs-lhs)*scale).key()==affine[i].key(),f"row mismatch sem{i}")
        total = "0"
        for col,coef in reversed(rows[i]):
            total = f"((({coef} : ℤ) : ℝ) * {direct[col]} + {total})"
        require(expanded=="(0 : ℝ) ≤ "+total+" ↔ _",f"changed row expansion sem{i}")
        scales[str(scale)] += 1
    require(scales=={"1":226,"2":30,"3":38,"6":4,"1/2":1},"unexpected row scales")

    parts,tail = files["Clauses"].split("structure Constraints (x : Point) : Prop where\n")
    groups = tail.split("\n\n",1)[0].splitlines()
    require(groups==[f"  p{i} : Part{i} x" for i in range(10)], "incomplete Constraints")
    initial = {1:(1,)}
    bounds = []
    for i,args in mins.items():
        m = symbols[f"m{i} p"]
        bounds.extend([Counter([m<=a]) for a in args])
        bounds.append(Counter(a<=m for a in args))
    require(len(bounds)==130, "unexpected minimum graph")
    hypotheses = [line for line in parts.splitlines() if line.startswith(("structure ","  h"))]
    for i in range(2,194):
        group = (i-2)//20
        if (i-2)%20==0:
            require(hypotheses.pop(0)==f"structure Part{group} (x : Point) : Prop where","bad Part")
        m = re.fullmatch(fr"  h{i} : (.*)",hypotheses.pop(0))
        require(m,f"bad h{i}")
        initial[i] = tuple(reference(q) for q in m[1].split(" ∨ "))
        require(all(abs(q) in rows for q in initial[i]),f"non-row literal h{i}")
        body = Counter((affine[q]>=0 if q>0 else affine[-q]<0) for q in initial[i])
        if i in reqs:
            require(reqs[i]==body, f"req{i} differs from h{i}")
        else:
            require(bounds and bounds.pop(0)==body, f"minimum bounds differ at h{i}")
    require(not bounds and not hypotheses,"unmatched minima or clauses")
    require({abs(q) for c in initial.values() for q in c}==set(range(1,301)),
            "unused arithmetic atom")
    base = parse_theorems(files["Clauses"],"base")
    require({j:c for j,(c,_) in base.items()}==initial,"initial clause theorem mismatch")
    for i in range(2,194):
        require(f"h.p{(i-2)//20}.h{i}" in base[i][1][0],f"bad source c{i}")
    # Cross-check each transfer reference against the actual signed row order.
    headers = re.findall(r"(?m)^theorem trans\d+ .+$",files["Transfer"])
    require(headers==[f"theorem trans{i} (p : Profile) (h : Requirements p) : Part{i} (pt p) where"
                      for i in range(10)], "changed transfer headers")
    prfs = re.findall(r"(?m)^  h(\d+) := Iff\.mpr (.*)$",files["Transfer"])
    require(len(prfs)==192,"missing transfer")
    for i,(num,proof) in enumerate(prfs,2):
        require(int(num)==i, f"bad transfer h{i}")
        signed = tuple(-int(j) if neg else int(j)
                       for neg,j in re.findall(r"(not_congr )?\(sem(\d+) p\)",proof))
        require(signed==initial[i], f"transfer signs h{i}")
        require(proof.count("not_le")==sum(v<0 for v in signed),f"transfer strictness h{i}")
        if i in reqs:
            require(proof.endswith(f" h.req{i}"),f"wrong input h{i}")
        else:
            require("h.req" not in proof,f"assumed minimum h{i}")
    target = "theorem transfer (p : Profile) (h : Requirements p) : Constraints (pt p) where\n"
    target += "\n".join(f"  p{i} := trans{i} p h" for i in range(10))
    require(target in files["Transfer"],"transfer conclusion")
    return rows,initial,scales


def arithmetic(n,items,rows,proof):
    require(items and len(items)%2==0, f"bad F length c{n}")
    total = [0]*52
    expected = []
    for lit,w in zip(items[::2],items[1::2]):
        require(abs(lit) in rows and w>0,f"bad weight or row c{n}")
        for j,k in rows[abs(lit)]:
            total[j] += (1 if lit>0 else -1)*k*w
        expected.append((f"r{abs(lit)}",lit>0,w))
    require(not any(total[1:]),f"nonconstant c{n}")
    require(total[0]<0 or (total[0]==0 and min(items[::2])<0),f"not a contradiction c{n}")
    if total[0]<0:
        expected.append(("negOne",False,-total[0]))
    require(len(proof)==2,f"bad refutation c{n}")
    m = re.fullmatch(r"  refute x \[(.+)\] rfl rfl ⟨(.+)⟩",proof[1])
    require(m, f"missing refutation c{n}")
    actual = []
    for s in m[1].split("⟩, ⟨"):
        match = re.fullmatch(r"(r\d+|negOne), (true|false), (\d+)",s.strip("⟨⟩"))
        require(match, f"bad term c{n}")
        actual.append((match[1],match[2]=="true",int(match[3])+1))
    require(actual==expected, f"Lean weights or slack differ at c{n}")
    args = [f"p{i}" for i in range(len(items)//2)]
    require(proof[0]=="  fun "+" ".join(args)+" =>",f"parameters c{n}")
    if total[0]<0:
        args.append("slack x")
    require(m[2].split(", ")==args+["True.intro"],f"proof terms c{n}")
    return tuple(-q for q in items[::2]),total[0]


def propagation(n,items,clauses,proof,free):
    """Check unit steps, proof references and the reverse resolution proof."""
    require(items.count(0)==1, f"bad R delimiter c{n}")
    split = items.index(0)
    body = tuple(items[:split])
    hints = items[split+1:]
    require(hints and all(0<abs(q)<=300 for q in body),f"bad R clause c{n}")
    require(len(proof)==len(hints)+bool(body),f"bad R proof length c{n}")
    facts = {}
    if body:
        binder = re.fullmatch(r"  fun (.+) =>",proof[0])
        require(binder and len(binder[1].split())==len(body),f"bad R parameters c{n}")
        for j,(name,lit) in enumerate(zip(binder[1].split(),body)):
            require(name in ("_",f"p{j}"),f"bad R name c{n}")
            facts[-lit] = name
    trail = []
    for j,(prev,line) in enumerate(zip(hints,proof[int(bool(body)) :])):
        require(prev in clauses, f"unknown or forward c{prev} in c{n}")
        cited = clauses[prev]
        alive = [q for q in cited if -q not in facts]
        args = [facts.get(-q,"u") for q in cited]
        require("_" not in args,f"unbound R argument c{n}")
        use = f"c{prev} x " + ("" if prev in free else "h ") + " ".join(args)
        if j==len(hints)-1:
            require(not alive and line=="  "+use,f"conflict c{n}")
            residual = set(cited)
        else:
            require(len(alive)==1,f"not unit c{n}, step {j}")
            v = alive[0]
            m = re.fullmatch(fr"  have t{j} : (.+?) := (.*)",line)
            require(m and reference(m[1])==v,f"wrong unit c{n}, step {j}")
            expr = "fun u => "+use
            if v>0:
                expr = "Classical.byContradiction ("+expr+")"
            require(m[2]==expr,f"wrong proof application c{n}, step {j}")
            facts[v] = f"t{j}"
            trail.append((v,set(cited)))
    for lit,reason in reversed(trail):
        if -lit in residual:
            residual.remove(-lit)
            residual.update(reason-{lit})
    require(residual<=set(body), f"reverse resolution leaves extra literals c{n}")
    return body,len(hints)


def replay(files,cert,rows,initial):
    F = parse_theorems(files["Arithmetic"],"F")
    R = parse_theorems(files["Propagation"],"R")
    require(len(F)==103 and len(R)==45 and F.keys().isdisjoint(R), "certificate theorem count")
    clauses = initial.copy()
    stats = Counter()
    free = set(F)
    for line in cert.splitlines():
        require(line.strip() and clauses[len(clauses)],"blank or trailing step")
        tag,*vals = line.split()
        items = list(map(int,vals))
        n = len(clauses)+1
        if tag=="F":
            require(n in F,f"wrong Lean step c{n}")
            conclusion,proof = F.pop(n)
            body,c = arithmetic(n,items,rows,proof)
            stats["negative" if c<0 else "strict"] += 1
        else:
            require(tag=="R" and n in R,f"wrong step c{n}")
            conclusion,proof = R.pop(n)
            body,length = propagation(n,items,clauses,proof,free)
            stats["R"] += 1
            stats["hints"] += length
        require(body==conclusion, f"incorrect conclusion c{n}")
        clauses[n] = body
    require(not F and not R and len(clauses)==341 and clauses[341]==(), "not the empty conclusion")
    require("theorem impossible (x : Point) (h : Constraints x) : False :=\n  c341 x h\n"
            in files["Propagation"], "changed impossible")
    return stats



def rejected(label, fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError(f"undetected alteration: {label}")


def change(text, before, after):
    require(before in text and before!=after, f"self-test pattern not found {before!r}")
    return text.replace(before,after,1)


def mutate_statement(src,expected):
    """Single-edit tests. Each altered source stays in memory."""
    count = Counter()
    for hit in re.finditer(r" [≤<] ",src):
        sign = " < " if hit[0]==" ≤ " else " ≤ "
        bad = src[:hit.start()]+sign+src[hit.end():]
        rejected(f"relation at {hit.start()}",statement,bad,expected)
        count["relations"] += 1
    # Change the first argument of each minimum to (argument + 1).
    for hit in re.finditer(r"noncomputable def m(\d+) \(p : Profile\) : ℝ := \(min \(",src):
        start = hit.end()-1
        depth = 1
        end = start+1
        while depth:
            depth += (src[end]=="(")-(src[end]==")")
            end += 1
        bad = src[:start]+"("+src[start:end]+" + 1)"+src[end:]
        rejected(f"shift m{hit[1]}",statement,bad,expected)
        count["minima"] += 1
    for before,after in (
            ("  O : ℝ","  O : ℕ"),
            ("p.J + p.O","p.J + p.Z"),
            ("p.g ≤ ((p.z + 1)","p.g ≤ ((p.z + 0)"),
            ("2 < p.y","p.y < 2"),
            ("((p.x + 1) - 2)","((p.x + 1) - 1)"),
            ("req50 : 4 < (p.y + p.Y)","req50 : 4 < (p.y + p.Z)"),
            ("(2 * (p.z + p.V))","(2 * (p.z + p.Y))"),
            ("    5 < ((p.Y + p.h) + p.Z) ∨\n",""),
            ("    (m48 p + m49 p) <","    (m49 p + m49 p) <"),
            ("  req193 : ","  req194 : "),
            ("    (p.V + p.Z) < p.y ∨\n",""),
            ("    (p.V + p.Z) < p.y ∨","    p.y < (p.V + p.Z) ∨"),
            ("(p.y + 3) - (p.V + p.Z)","(p.y + 4) - (p.V + p.Z)"),
            ("(p.y + 3) - p.b","(p.y + 4) - p.b"),
            ("(10 / 3) - p.b","(11 / 3) - p.b"),
            ("< m51 p ∨","< m47 p ∨"),
            ("(8 / 3)","(9 / 3)"),
            ("end Erdos644","axiom bad : False\nend Erdos644")):
        rejected(before,statement,change(src,before,after),expected)
        count["other"] += 1
    return count


def mutate_export(files,src,rows,initial,cert):
    count = Counter()
    for name,before,after in (
            ("AffineCore","t.pred.succ","t.pred"),
            ("RealBridge","if j = 0 then 1","if j = 0 then 0"),
            ("Infeasible","¬ Requirements p","True"),
            ("Statement","p.y ≤ p.x","p.y < p.x"),
            ("Transfer","  | 9 => p.b","  | 9 => p.g"),
            ("Transfer","(1) (by norm_num)","(2) (by norm_num)"),
            ("Transfer","((1 / 2)) (by norm_num)","((2 / 1)) (by norm_num)"),
            ("Transfer","(((9 : ℤ) : ℝ)","(((8 : ℤ) : ℝ)"),
            ("Transfer","(not_congr (sem39 p))","(not_congr (sem40 p))"),
            ("Transfer","theorem trans3 ","theorem trans7 "),
            ("Transfer","↔ p.y ≤ p.x","↔ p.x ≤ p.y"),
            ("Transfer","Iff.mpr (sem2 p) h.req2","Iff.mpr (sem3 p) h.req2"),
            ("Atoms","[(1,1), (2,-1)]","[(1,1), (2,1)]"),
            ("Atoms","x.test r2\n","x.test r3\n"),
            ("Clauses","  p2 : Part2 x","  p2 : Part1 x"),
            ("Clauses","  h9 : a9 x ∨ a10 x","  h9 : a9 x"),
            ("Clauses","  h40 : ¬ a48 x","  h40 : a48 x"),
            ("Clauses","theorem c13 (x : Point) (h : Constraints x) : ¬ a14 x",
             "theorem c13 (x : Point) (h : Constraints x) : a14 x")):
        altered = dict(files)
        altered[name] = change(files[name],before,after)
        rejected(name+" "+before,rows_and_clauses,altered,src)
        count["export"] += 1
    for name,before,after in (
            ("Arithmetic","⟨r15, true, 0⟩","⟨r15, true, 1⟩"),
            ("Arithmetic","⟨negOne, false, 2⟩","⟨negOne, true, 2⟩"),
            ("Arithmetic","p0, p1, p2","p1, p1, p2"),
            ("Propagation","c2 x h u","c4 x h u"),
            ("Propagation","have t0 : a2 x","have t0 : a4 x"),
            ("Propagation","  c341 x h","  c340 x h")):
        altered = dict(files)
        altered[name] = change(files[name],before,after)
        rejected(name+" "+before,replay,altered,cert,rows,initial)
        count["proof"] += 1
    for before,after in (
            ("F 15 1","F 15 0"),("F 15 1","F 15 -1"),
            ("F 15 1","F -15 1"),("F 15 1","F 301 1"),("F 15 1","F 15 2"),
            ("R 0 2 3 5","R 0 341 3 5"),("R 0 2 3 5","R 0 0 3 5"),
            ("R 0 2 3 5","R 0 2 3 6")):
        rejected(before+" -> "+after,replay,files,change(cert,before,after),rows,initial)
        count["certificate"] += 1
    for s in ("\n".join(cert.splitlines()[:-1]),cert.rstrip()+"\nR 0 341\n"):
        rejected("wrong ending",replay,files,s,rows,initial)
        count["certificate"] += 1
    return count


def main():
    home = Path(__file__).resolve().parent
    default = home
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("statement",type=Path,nargs="?",default=default,
                   help="path to Statement.lean or the directory containing it")
    p.add_argument("--export",type=Path,help="directory with the nine Lean modules")
    p.add_argument("--certificate",type=Path,help="defaults to certificate.txt beside Statement.lean")
    p.add_argument("--self-test",action="store_true",help="test single edits in memory")
    a = p.parse_args()
    if a.certificate and not a.export:
        p.error("--certificate requires --export")
    path = a.statement/"Statement.lean" if a.statement.is_dir() else a.statement
    src = path.read_text(encoding="utf-8")
    expected = paper()
    terms = statement(src,expected)
    print(f"PASS Statement: {len(FIELDS)} real inputs, 38 minima, {len(expected)} requirements, "
          f"{terms} signed literal occurrences.")
    print("PASS C2: the spare disjunct is ruled out by four slacks, one strict.")
    if a.export:
        files = exports(a.export)
        rows,initial,scales = rows_and_clauses(files,src)
        print(f"PASS export: {len(rows)} primitive rows (scales {dict(scales)}), "
              f"130 minimum clauses plus {len(expected)} requirements and True.")
        cert = (a.certificate or path.with_name("certificate.txt")).read_text(encoding="ascii")
        counts = replay(files,cert,rows,initial)
        print(f"PASS replay: {counts['negative']} negative constants, {counts['strict']} strict zeros, "
              f"{counts['R']} chains, {counts['hints']} references, reverse resolution to empty c341.")
    if a.self_test:
        counts = mutate_statement(src,expected)
        if a.export:
            counts.update(mutate_export(files,src,rows,initial,cert))
        print(f"PASS mutations: rejected {sum(counts.values())} changes {dict(counts)}.")
    print("Scope: hand-transcribed numerical clauses and restricted Lean source syntax. "
          "Run Lean separately. The geometric reduction is outside this check.")


if __name__=="__main__":
    main()
