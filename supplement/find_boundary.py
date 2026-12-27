"""Optional discovery script for the limiting numerical profile."""
import json
from pathlib import Path
import z3
from conditions import conditions
from discovery import problem


def find():
    S = conditions(vary=True)
    template, v = problem(S)
    s = z3.SolverFor("QF_LRA")
    s.add(template.assertions())
    print("Seeking a feasible side of the parameter boundary.", flush=True)
    s.add(v[1] == 413 - z3.RealVal("1/10000"))
    if s.check() != z3.sat:
        raise ValueError("no point on the proposed side")
    u = s.model()
    t = z3.SolverFor("QF_LRA")
    t.add(v[1] == 413)
    for row in S.rows.values():
        a = sum(c*v[j] for j, c in row)
        t.add(a >= 0 if z3.is_true(u.eval(a >= 0)) else a <= 0)
    if t.check() != z3.sat:
        raise ValueError("the closure of this cell misses K=413")
    w = t.model()
    return {name: [str(u.eval(a).as_fraction()), str(w.eval(a).as_fraction())]
            for name, a in zip(S.variables, v[1:])}


if __name__ == "__main__":
    data = find()
    print({n: pt[1] for n, pt in data.items() if not n.startswith("_")}, flush=True)
    with Path("endpoints.json").open("x", encoding="ascii", newline="\n") as out:
        json.dump(data, out, indent=2)
        out.write("\n")
