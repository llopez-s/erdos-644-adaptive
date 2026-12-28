"""Stress the candidate's actual Python verifier, separate from the independent check.

Run with python -I -B -S -X utf8 stress_verifier.py. Only standard library.
The optional --regenerate flag executes the candidate's Lean source generator
without invoking Lean. It keeps temporary writes within this directory.
"""
from pathlib import Path
import argparse
import hashlib
from itertools import combinations_with_replacement, product
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import check_statement as audit
from check_statement import require, rejected


def tiny_f(verify):
    """Enumerate all multisets of up to three signed rows, weights 1 and 2."""
    dense = {i:r for i,r in enumerate(
        (r for r in product((-1,0,1),repeat=3) if r[1:]!=(0,0)),2)}
    sparse = {i:tuple((j,v) for j,v in enumerate(r) if v) for i,r in dense.items()}
    terms = [(s*i,w) for i,s,w in product(dense,(-1,1),(1,2))]
    total = passed = zeros = 0
    for size in (1,2,3):
        for ex in combinations_with_replacement(terms,size):
            eq = [sum(w*dense[abs(i)][j]*(1 if i>0 else -1) for i,w in ex)
                  for j in range(3)]
            expect = eq[1:]==[0,0] and (eq[0]<0 or (eq[0]==0 and any(i<0 for i,w in ex)))
            total += 1
            try:
                c = verify.arithmetic(sparse,[v for pair in ex for v in pair])
            except ValueError:
                require(not expect,f"rejected valid F {ex}")
            else:
                require(expect and c==tuple(-i for i,w in ex),f"bad F {ex}")
                passed += 1
                zeros += eq[0]==0
    print(f"PASS small F: {total} cases, {passed} accepted, including {zeros} strict zeros.")


def tiny_r(verify):
    """Every candidate on two atoms plus True, up to three hints, width <=2.

    Each candidate/antecedent may be empty, repeated or tautological.
    Every accepted clause must hold on all four valuations satisfying the
    cited premises. Repeat references are covered by repeated premises.
    """
    literals = (-3,-2,-1,1,2,3)
    sets = [c for m in (0,1,2) for c in combinations_with_replacement(literals,m)]
    valuations = [{1,i,j} for i,j in product((-2,2),(-3,3))]
    mask = {c:sum(1<<j for j,t in enumerate(valuations) if t.intersection(c)) for c in sets}
    total = accepted = 0
    for n in (1,2,3):
        tests = [(cl,[*cl,0,*range(1,n+1)]) for cl in sets]
        for premises in product(sets,repeat=n):
            bits = 15
            for clause in premises:
                bits &= mask[clause]
            prior = [None,*premises]
            for cl,data in tests:
                total += 1
                try:
                    got = verify.propagation(prior,3,data)
                except ValueError:
                    continue
                require(got==cl and not (bits & ~mask[cl]),f"unsound R {premises} -> {cl}")
                accepted += 1
    print(f"PASS small R: {total} cases, all {accepted} accepted conclusions semantically valid.")


def real_steps(verify,rows,initial,lines):
    prior = [None,*initial.values()]
    fterms = rhints = chains = 0
    for line in lines:
        tag,*args = line.split()
        data = list(map(int,args))
        if tag=="F":
            clause = verify.arithmetic(rows,data)
            for i in range(0,len(data),2):
                # Each primitive row contains a nonconstant term, hence these
                # single sign or weight changes invalidate cancellation.
                for j,v in ((i,-data[i]),(i+1,0),(i+1,data[i+1]+1)):
                    changed = data.copy()
                    changed[j] = v
                    rejected(f"c{len(prior)} field {j}",verify.arithmetic,rows,changed)
                fterms += 1
        else:
            clause = verify.propagation(prior,300,data)
            for i in range(data.index(0)+1,len(data)):
                changed = data.copy()
                changed[i] = len(prior)
                rejected(f"self reference c{len(prior)}",verify.propagation,prior,300,changed)
                rhints += 1
            rejected(f"missing conflict c{len(prior)}",verify.propagation,prior,300,data[:-1])
            chains += 1
        prior.append(clause)
    require(len(prior)==342 and prior[-1]==(), "not the designated empty conclusion")
    rejected("truncated",verify.verify,lines[:-1])
    rejected("after empty",verify.verify,lines+["R 0 341"])
    print(f"PASS actual steps: {fterms} weighted occurrences, {rhints} references, "
          f"{chains} chains. Rejected {3*fterms+rhints+chains+2} corruptions.")


def ancestry(verify,rows,initial,lines):
    """Report actual use, without claiming that the support is minimal."""
    refs = {}
    for i,line in enumerate(lines,len(initial)+1):
        tag,*vals = line.split()
        refs[i] = {int(x) for x in vals[vals.index("0")+1:]} if tag=="R" else set()
    live = {max(refs)}
    for i in reversed(refs):
        if i in live:
            live.update(refs[i])
    active = set(initial).intersection(live)
    reqs = set(audit.paper()).intersection(active)
    # Replay again after replacing every unused premise with the truth constant.
    prior = [None]+[initial[i] if i in live else (1,) for i in initial]
    for line in lines:
        tag,*vals = line.split()
        data = list(map(int,vals))
        prior.append(verify.arithmetic(rows,data) if tag=="F" else
                     verify.propagation(prior,300,data))
    require(prior[-1]==(), "reduced replay did not end in a contradiction")
    print(f"PASS replay using {len(live)-len(active)} derived clauses and {len(active)} premises "
          f"of which {len(reqs)} are req fields, all other initial entries replaced by True.")
    print("Cited requirements (not a minimality assertion):",sorted(reqs))


def regenerate(src,lib,export):
    with tempfile.TemporaryDirectory(prefix="regen-",dir=HERE) as raw:
        temp = Path(raw)
        target = temp/"result"
        env = dict(os.environ,TMP=str(temp),TEMP=str(temp),TMPDIR=str(temp))
        args = [sys.executable,"-B","-S","-X","utf8",str(src/"lean_check.py"),
                "--library",str(lib),"--check-source","--export",str(target)]
        subprocess.run(args,cwd=temp,env=env,check=True)
        a = {x.name:x.read_bytes() for x in target.glob("*.lean")}
        b = {x.name:x.read_bytes() for x in export.glob("*.lean")}
        require(len(a)==9 and a==b,"regeneration differs from export")
        print("PASS generation: all nine modules byte-identical to reference export.")
        # Negative control: alter the checked-in source in an isolated copy.
        replica = temp/"replica"
        replica.mkdir()
        for name in ("lean_check.py","statement.py","conditions.py","linear.py","verify.py",
                     "certificate.txt","Statement.lean"):
            (replica/name).write_bytes((src/name).read_bytes())
        fake = replica/"Statement.lean"
        bad = fake.read_bytes().replace(b"2 < p.y",b"1 < p.y",1)
        require(bad!=fake.read_bytes(),"failed to prepare mutation")
        fake.write_bytes(bad)
        args[5] = str(replica/"lean_check.py")
        args[-1] = str(temp/"bad-result")
        res = subprocess.run(args,cwd=temp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        require(res.returncode and b"generated statement differs" in res.stdout
                and fake.read_bytes()==bad and not (temp/"bad-result").exists(),
                "lean_check.py did not reject the changed statement cleanly")
        print("PASS generation negative control: altered Statement rejected without overwrite.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,default=HERE)
    parser.add_argument("--library",type=Path,default=HERE.parent/"lean")
    parser.add_argument("--export",type=Path,required=True)
    parser.add_argument("--regenerate",action="store_true")
    args = parser.parse_args()
    src = args.source.resolve()
    files = audit.exports(args.export)
    statement = (src/"Statement.lean").read_text(encoding="utf-8")
    audit.statement(statement,audit.paper())
    rows,initial,_ = audit.rows_and_clauses(files,statement)
    cert = (src/"certificate.txt").read_text(encoding="ascii")
    audit.replay(files,cert,rows,initial)
    for name in ("Statement.lean","certificate.txt","conditions.py","linear.py","verify.py",
                 "statement.py","lean_check.py"):
        print(hashlib.sha256((src/name).read_bytes()).hexdigest(),name)
    sys.path.insert(0,str(src))
    import verify, conditions, linear
    for module in (verify,conditions,linear):
        require(Path(module.__file__).resolve().parent==src,"wrong verifier module path")
    s = conditions.conditions()
    require(s.rows==rows and not s.definitions and s.count==300 and len(s.variables)==51 and
            {i:c for i,c in enumerate(s.clauses,1)}==initial,"Python/Lean data mismatch")
    lines = cert.splitlines()
    require(verify.verify(lines)==(51,299,193,103,45),"candidate verifier count mismatch")
    print("PASS Python system: exact exported row and clause identity, verifier counts.")
    real_steps(verify,rows,initial,lines)
    ancestry(verify,rows,initial,lines)
    tiny_f(verify)
    tiny_r(verify)
    if args.regenerate:
        regenerate(src,args.library.resolve(),args.export.resolve())
    print("Scope: finite stress tests, not a proof of Python interpreter or Lean kernel correctness.")


if __name__=="__main__":
    main()
