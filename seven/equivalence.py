"""Check the direct predicates against the clauses emitted by conditions.py.

This diagnostic checks groups separately, before using global inconsistency.
It uses CPython source line numbers to name the groups. When changing
conditions.py, update the mapping in cmp calls as well.
"""

from direct_model import root, mn, tests, coords, Z, And, Or, Not
from collections import defaultdict, Counter
import inspect
import sys

sys.path.insert(0, str(root))
import conditions as code


class Capture(code.System):
    def __init__(self):
        self.groups = defaultdict(list)
        self.mins = []
        super().__init__()

    def minimum(self, *args):
        p = len(self.clauses)
        result = super().minimum(*args)
        u = next(iter(result.terms))
        self.mins.append((u, [self.lin(x).terms for x in args], self.clauses[p:]))
        return result

    def clause(self, *literals):
        super().clause(*literals)
        f = inspect.currentframe().f_back
        if f.f_code.co_name == "require":
            f = f.f_back
        if f.f_code.co_name in ("__init__", "minimum", "either"):
            return
        line = f.f_lineno
        prefix = ""
        if f.f_code.co_name in ("spectrum", "trace"):
            f = f.f_back
        if f.f_code.co_name == "compare":
            prefix = f.f_locals["tag"]
        if f.f_code.co_name == "reply":
            prefix = f.f_locals["name"]
        self.groups[prefix, line].append(self.clauses[-1])


code.System = Capture


def run():
    S = code.conditions()
    D0 = {0: Z.RealVal(1)}
    for j, key in enumerate(S.variables, 1):
        if key in coords:
            D0[j] = coords[key]

    def lin(row):
        return sum(Z.RealVal(str(a)) * D0[j] for j, a in row)

    def atom(lit):
        if lit < 0:
            return Not(atom(-lit))
        if lit == 1:
            return Z.BoolVal(True)
        if lit in S.rows:
            return lin(S.rows[lit]) >= 0
        return Or(*map(atom, defs[lit]))

    def meaning(cs):
        return And(*[Or(*map(atom, cl)) for cl in cs])

    defs = {v: k for k, v in S.definitions.items()}
    direct = Counter()

    def check(desc, bad, *pre):
        solver = Z.SolverFor("QF_LRA")
        solver.add(*pre)
        solver.add(bad)
        result = solver.check()
        if result != Z.unsat:
            print("DIFFERENCE", desc, result, solver.model() if result == Z.sat else "")
            raise AssertionError
        direct[desc.split(":")[0]] += 1

    for j, args, cs in S.mins:
        D0[j] = Z.Real(S.variables[j - 1])
        target = mn(*[lin(arg.items()) for arg in args])
        check("minimum:" + str(j), meaning(cs) != (D0[j] == target))
        D0[j] = target
    nstruct = 1 + sum(len(cs) for _, _, cs in S.mins) + sum(1 + len(args) for args in defs.values())
    assert nstruct + sum(map(len, S.groups.values())) == len(S.clauses)
    assert S.clauses[0] == (1,)
    assert set(defs).isdisjoint(S.rows)
    expected = Counter(
        [(1,)]
        + [c for _, _, cs in S.mins for c in cs]
        + [c for cs in S.groups.values() for c in cs]
    )
    for out, args in defs.items():
        expected[(-out, *args)] += 1
        for a in args:
            expected[(out, -a)] += 1
    assert expected == Counter(S.clauses)
    done = set()

    def cmp(name, indices, prefix, lines, pre=()):
        keys = [name + str(j) for j in indices]
        direct_part = And(*[tests[k] for k in keys])
        assert not done.intersection(keys)
        done.update(keys)
        code_part = meaning([c for line in lines for c in S.groups.pop((prefix, line))])
        check("formula:" + name + str(lines), code_part != direct_part, *pre)

    cmp("range", range(5), "", [37])
    for a in "GIF":
        cmp(a, range(10), a, [57])
        cmp(a, [10], a, [41, 42, 43])
        if a != "F":
            cmp(a + "joint", [0], a, [64])
    cmp("small", [0], "", [51])
    cmp("i", range(4), "", [71])
    for j in range(4):
        cmp("R", [j], "", [76 + j])
    for t in ["GI", "IG", "IF"]:
        p = S.groups[(t, 117)].pop()
        S.groups[t, 999] = [p]
        cmp(t, range(9), t, [117])
        cmp(t, range(9, 13), t, [122])
        cmp(t, range(13, 16), t, [41, 42, 43])
        cmp(t, [16], t, [121])
        cmp(t, [17], t, [124], [tests[t + "8"]])
        cmp(t, [18, 19], t, [125])
        cmp(t + "end", [0], t, [999])
        cmp(t + "end", [1], t, [129])
        cmp(t + "end", [2], t, [104])
        cmp(t + "end", [3], t, [136])
    assert done == set(tests) and not S.groups
    print(
        "MATCH",
        len(done),
        "predicates",
        nstruct,
        "structural",
        len(S.clauses) - nstruct,
        "constraints",
        direct,
    )


if __name__ == "__main__":
    run()
