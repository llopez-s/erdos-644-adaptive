"""Check a segment of solutions of the real relaxation for slightly smaller K.

Only the left endpoint is included. This calculation says nothing about
the existence of hypergraphs realizing the displayed numerical profiles.
"""
from fractions import Fraction
import json
from pathlib import Path
from conditions import conditions


def check():
    S = conditions(vary=True)
    data = json.loads(Path(__file__).with_name("endpoints.json").read_text(encoding="ascii"))
    if set(data) != set(S.variables) or any(len(p) != 2 for p in data.values()):
        raise ValueError("the coordinates do not match the system")
    left, right = [
        [Fraction(1)] + [Fraction(data[name][i]) for name in S.variables]
        for i in (0, 1)
    ]
    if S.variables[0] != "K" or left[1] != Fraction(4129999, 10000) or right[1] != 413:
        raise ValueError("wrong interval")
    truth = {1: True}

    def true(lit):
        return truth[abs(lit)] == (lit > 0)

    for i, row in S.rows.items():
        a = sum(c*left[j] for j, c in row)
        b = sum(c*right[j] for j, c in row)
        # At a negative left value the right value is allowed to be zero.
        # The interpolated row is still strictly negative before that endpoint.
        if (a >= 0 and b < 0) or (a < 0 and b > 0):
            raise ValueError(f"atom {i} can change sign inside the segment")
        truth[i] = a >= 0
    for args, i in S.definitions.items():
        truth[i] = any(true(v) for v in args)
    for i, clause in enumerate(S.clauses, 1):
        if not any(map(true, clause)):
            raise ValueError(f"unsatisfied clause {i}")
    print(f"PASS. All {len(S.clauses)} parametric clauses hold for 412.9999 <= K < 413.")


if __name__ == "__main__":
    check()
