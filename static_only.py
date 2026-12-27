"""Exhibit a solution of the reduced numerical system without Proposition 7.

This example belongs to a relaxation. It is not a family of sets.
"""

from fractions import Fraction
import json
from pathlib import Path
from conditions import conditions


def check():
    S = conditions()
    point = json.loads(Path(__file__).with_name("static_only.json").read_text(encoding="ascii"))
    if set(point) != set(S.variables):
        raise ValueError("variable list changed")
    x = [Fraction(1)] + [Fraction(point[k]) for k in S.variables]
    values = {1: True}

    def true(lit):
        return values[abs(lit)] == (lit > 0)

    for i, row in S.rows.items():
        values[i] = sum(x[j]*c for j, c in row) >= 0
    for args, i in S.definitions.items():
        values[i] = any(true(v) for v in args)

    # Each row has a direct pivot and the two pivots in Section 7.
    # This map records the *uses*, leaving their Boolean definitions alone.
    uses = {130:158, 213:247, 240:276, 307:356, 389:440,
            416:469, 489:556, 571:638, 598:667}
    definitions = {v: k for k, v in S.definitions.items() if len(k) == 2}
    if set(uses.values()) != set(definitions):
        raise ValueError("pivot encoding changed")
    failed = []
    for i, clause in enumerate(S.clauses, 1):
        if not any(map(true, clause)):
            failed.append(i)
        if i in uses:
            pivot = uses[i]
            if -pivot not in clause:
                raise ValueError("missing pivot in specified clause")
            static, adaptive = definitions[pivot]
            clause = tuple(-static if v == -pivot else v for v in clause)
        if not any(map(true, clause)):
            raise ValueError(f"relaxation fails at clause {i}")
    if failed != [240, 489]:
        raise ValueError(f"unexpected original failures {failed}")
    print(f"PASS. All {len(S.clauses)} relaxed clauses hold.")
    print("Including the adaptive test rules out this point in clauses 240 and 489.")


if __name__ == "__main__":
    check()
