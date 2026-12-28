"""Verify the correspondence between short_check.py and a full Lean export."""
import argparse
from pathlib import Path
import sys
import importlib.util
import hashlib

sys.path.insert(0,str(Path(__file__).resolve().parent))
import check_statement as audit
from check_statement import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,required=True)
    parser.add_argument("--export",type=Path,required=True)
    parser.add_argument("--short",type=Path)
    args = parser.parse_args()
    shortfile = args.short or (args.source/"short_check.py")
    spec = importlib.util.spec_from_file_location("short_check",shortfile)
    short = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(short)
    print("short_check.py",hashlib.sha256(shortfile.read_bytes()).hexdigest())
    files = audit.exports(args.export)
    stmt = (args.source/"Statement.lean").read_text(encoding="utf-8")
    reqs = audit.paper()
    audit.statement(stmt,reqs)
    rows,initial,_ = audit.rows_and_clauses(files,stmt)
    cert = (args.source/"certificate.txt").read_text(encoding="ascii")
    audit.replay(files,cert,rows,initial)
    refs,atoms={},{}
    for i,line in enumerate(cert.splitlines(),len(initial)+1):
        tag,*vals=line.split()
        refs[i]={int(x) for x in vals[vals.index("0")+1:]} if tag=="R" else set()
        atoms[i]={abs(int(x)) for x in (vals[:vals.index("0")] if tag=="R" else vals[::2])}
    live={max(refs)}
    for i in reversed(refs):
        if i in live:
            live.update(refs[i])
    active=set(initial).intersection(live)
    premises={abs(k) for j in active for k in initial[j]}
    used=premises | {j for i in live if i in atoms for j in atoms[i]}
    require(len(active)==61 and len(premises)==103 and len(used)==105 and used-premises=={44,21},
            "different row or clause support")
    require(len(active & reqs.keys())==37 and 19 not in active and
            {i for i in active & reqs.keys() if i>=58}=={193}, "different cited requirements")
    require(tuple(sorted({p for j in used for p,v in rows[j] if p}))==short.COLUMNS,"different columns")
    require({i:initial[i] for i in active}==short.assumptions(),"different signed clauses")
    dense={i:tuple(dict(rows[i]).get(n,0) for n in (0,*short.COLUMNS)) for i in used}
    require(dense==short.reconstruct(),"different row coefficients or constants")
    require(short.replay(cert.splitlines())==(22,105,61,103,45),"different certificate replay")
    print("PASS 61 clauses, 105 rows and 22 coordinates coincide exactly with the corresponding entries of the Lean export.")
    print("103 rows in premises, plus rows 21 and 44 in the derived proof.")
    print("PASS reduced replay from the original certificate. No minimality claim.")


if __name__=="__main__":
    main()
