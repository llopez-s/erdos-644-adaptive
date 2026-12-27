"""Optional solver interface. Not imported by the certificate checker."""

import z3 as Z
from conditions import conditions


def problem(system):
    x = [Z.RealVal(1)] + [Z.Real(v) for v in system.variables]
    atoms = {}
    for i in range(1, system.count+1):
        if i in system.rows:
            atoms[i] = sum(a*x[j] for j, a in system.rows[i]) >= 0
        else:
            atoms[i] = Z.Bool("p%d" % i)
    solver = Z.SimpleSolver()
    for clause in system.clauses:
        solver.add(Z.Or(*(atoms[v] if v > 0 else Z.Not(atoms[-v]) for v in clause)))
    return solver, x


if __name__ == "__main__":
    S = conditions()
    print(len(S.variables), len(S.rows), len(S.clauses))
    s, variables = problem(S)
    result = s.check()
    print(result, flush=True)
    if result == Z.sat:
        model = s.model()
        for v in variables[1:]:
            if not str(v).startswith('_'):
                print(v, model.eval(v, model_completion=True))
    print(s.statistics())
