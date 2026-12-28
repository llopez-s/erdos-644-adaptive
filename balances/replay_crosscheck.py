"""Cross-check all integer conflicts and verify Boolean unsatisfiability twice.

Place this file next to conditions.py, linear.py and certificate.txt.
Run python replay_crosscheck.py with python-sat installed. Alternatively pass
the directory containing these three inputs as the first argument.
Only the input clauses and rows are shared with the standard checker.
"""

from pathlib import Path
from math import gcd
import sys
import hashlib
from collections import Counter
from pysat.solvers import Solver

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run without -O so that all checks are active")
sys.path.insert(0, str(root))
from conditions import conditions

s = conditions()
src = root / "certificate.txt"
print(src.name, src.stat().st_size, hashlib.sha256(src.read_bytes()).hexdigest())
clauses = {i + 1: frozenset(c) for i, c in enumerate(s.clauses)}
defs = set(s.definitions.values())
assert defs.isdisjoint(s.rows.keys())
assert defs | set(s.rows.keys()) | {1} == set(range(1, s.count + 1))
for row in s.rows.values():
    assert gcd(*(a for j, a in row)) == 1
    assert all(0 <= j <= len(s.variables) for j, a in row)
types = Counter()
fclauses = []
arities = Counter()
# Resolve strict zero combinations separately from negative constants.
for ln, line in enumerate(src.read_text().splitlines(), 1):
    kind, *vals = line.split()
    num = list(map(int, vals))
    types[kind] += 1
    assert clauses[len(clauses)]
    if kind == "F":
        assert num and len(num) % 2 == 0
        acc = [0] * (len(s.variables) + 1)
        for lit, w in zip(num[::2], num[1::2]):
            assert abs(lit) in s.rows and w > 0
            for j, a in s.rows[abs(lit)]:
                acc[j] += a * w * (1 if lit > 0 else -1)
        assert not any(acc[1:])
        assert acc[0] < 0 or (not acc[0] and min(num[::2]) < 0)
        cl = frozenset(-l for l in num[::2])
        fclauses.append(list(cl))
        arities["constant" if acc[0] < 0 else "strict"] += 1
    elif kind == "R":
        j = num.index(0)
        cl = frozenset(num[:j])
        assert all(1 <= abs(l) <= s.count for l in cl)
        assert num[j + 1 :]
        dead = set(cl)
        for cnt, step in enumerate(num[j + 1 :], j + 1):
            rem = clauses[step] - dead
            if cnt == len(num) - 1:
                assert not rem
            else:
                assert len(rem) == 1
                dead.add(-next(iter(rem)))
    else:
        raise ValueError(kind)
    clauses[len(clauses) + 1] = cl
assert not cl
print("CERTIFIED by replay:", types, arities, "base", len(s.variables), len(s.rows), len(s.clauses))
# Both solvers receive the original clauses and the arithmetic conflicts.
# The learned R steps, including the final empty clause, are omitted.
for name in ["minisat22", "cadical195"]:
    with Solver(name=name, bootstrap_with=[*s.clauses, *fclauses]) as sat:
        assert not sat.solve()
        print(name, "UNSAT of arithmetic conflicts ignoring R lines", sat.accum_stats())
