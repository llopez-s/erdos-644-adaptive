"""Two exact numerical controls for the 5/6 statement.

Run python -I -B -S -X utf8 test_witnesses.py beside check_statement.py
and Statement.lean, or pass the directory of Statement.lean. These points
are only numerical examples, with no assertion of geometric realizability.
Their discovery used Z3. Checking them here needs only the standard library.
"""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import check_statement as audit
from check_statement import require


# Index of the sole failed requirement, common scale, integer counts in
# Profile order x y z h c g a b V Y Z J O. Each input equals 6*count/k.
EXAMPLES = (
    (57,451,(166,165,105,106,167,14,178,229,137,150,46,135,0)),
    (193,79,(31,30,21,21,31,3,27,37,16,23,16,16,0)),
)


def evaluate(key,values):
    return sum((coef*values[name] for name,coef in key), Fraction())


def failures(clauses,values):
    def holds(literal):
        strict,key = literal
        value = evaluate(key,values)
        return value>0 if strict else value>=0
    return {i for i,clause in clauses.items() if not any(map(holds,clause))}


def main():
    source = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
    src = (source/"Statement.lean").read_text(encoding="utf-8")
    audit.Expr.magnitudes.clear()
    expected = audit.paper()
    magnitudes = tuple(audit.Expr.magnitudes.items())
    audit.statement(src,expected)
    _,mins,inputs = audit.parse(src,raw=True)
    for skip,k,count in EXAMPLES:
        require(len(count)==len(audit.FIELDS) and all(0<=v<=k for v in count),"bad example")
        fields = dict(zip(audit.FIELDS,(Fraction(6*v,k) for v in count)))
        fields[""] = Fraction(1)
        # Direct evaluation of the explicit minimum graph in Lean source.
        v = fields.copy()
        for i,args in mins.items():
            v[f"#{i}"] = min(evaluate(arg.key(),v) for arg in args)
        require(failures(inputs,v)=={skip},f"unexpected failed Lean fields for {skip}")
        # Independently evaluate the signed clauses transcribed from the paper.
        w = fields.copy()
        for key,name in magnitudes:
            w[name] = abs(evaluate(key,w))
        require(failures({i:c for i,(_,c) in expected.items()},w)=={skip},
                f"unexpected failed paper clauses for {skip}")
        print(f"PASS k={k}: only req{skip} fails, all {len(inputs)-1} other requirements hold.")
    print("Scope: numerical witnesses only. No geometric realization or minimal scale is claimed.")


if __name__=="__main__":
    main()
