"""Reproduce the weights from masks. Needs SciPy only for discovery.

Print a candidate JSON file with --json or compare with the stored one.
The checked files in this directory are never overwritten.
"""
import argparse
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import runpy

import scipy
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parent
proof = runpy.run_path(str(ROOT / "check.py"))


def allocate(support, point):
    x, y, z = point
    sizes = [x, y, z, 27-y-z, 27-x-z, 27-x-y]
    variables = [(region, mask) for region, row in enumerate(support) for mask in row]
    totals = [[int(i == j) for i, mask in variables] for j in range(6)]
    blocks = [[(mask >> bit) & 1 for i, mask in variables] for bit in range(5)]
    result = linprog([mask.bit_count() for i, mask in variables],
                     A_eq=totals, b_eq=list(map(float, sizes)),
                     A_ub=blocks, b_ub=[21]*5, method="highs")
    if not result.success:
        raise ValueError(point, result.message)
    w = [Fraction(float(t)).limit_denominator(10000) for t in result.x]
    d = lcm(*(v.denominator for v in [*point, *w]))
    return [[int(d*v) for v in point], d] + [
        [int(d*t) for (a, mask), t in zip(variables, w) if a == i] for i in range(6)
    ]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--json", action="store_true")
    original = json.loads((ROOT / "certificate.json").read_text(encoding="utf-8-sig"))
    generated = []
    for template, extra in zip(original, proof["EXTRA"]):
        support = template["masks"]
        corners = sorted(proof["vertices"](proof["BASE"] + extra))
        generated.append({"masks": support, "vertices": [allocate(support, v) for v in corners]})
    proof["check_tables"](generated)
    if args.parse_args().json:
        print(json.dumps(generated, indent=2))
    else:
        print("PASS regenerated rational allocations. SciPy", scipy.__version__)
        print("Same weights as the paper:", generated == original)


if __name__ == "__main__":
    main()
