#!/usr/bin/env python3
"""Replay the 5/6 certificate using only its referenced initial clauses.

Run with Python 3.9+ and certificate.txt. No imports from the full model
or either other checker. All numbers retain the *original* certificate IDs.
The active clauses suffice for this proof. No minimality claim is intended.
"""

from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import re
import sys


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


# The 13 input quantities and nine auxiliary real variables in this proof.
# The list gives their positions when comparing with the full transcription.
COLUMNS = (*range(1, 15), 33, 35, 46, 47, 48, 49, 50, 51)
FIRST_DERIVED = 194


def residuals(point):
    """Affine forms, always in the orientation R >= 0 for a positive atom."""
    (x, y, z, band, h, c, g, a, b, V, Y, Z, J, L,
     minus_v, minus_theta, c2, gain_part, v_max, w_max, minus_w, gap) = point
    K, T, Q, P, U = 6, 5, 4, 3, Fraction(8, 3)
    M, D, d = 7-2*y, K-x-y, V+Z
    eps = 8-x-b-d
    v_private = K-x-z
    e = K-h-c-a
    # band = min(0, M-U). Atoms 21 and 44 are just linear forms.
    # Neither the disjunction (J) nor the lower gap for Y+Z is assumed.
    r = {
        2: x-y, 3: 2-y, 4: 7-2*x-y, 5: x-1-z, 6: z-x-y+P,
        7: -band, 8: M-U-band, 9: band, 10: band-M+U,
        12: c-x, 13: h-y-c+P, 15: z+1-x-g, 16: K-y-z+g-c,
        18: v_private-a, 19: e, 21: K-y-z-c,
        22: b-Y, 23: Y+D-b, 25: 2-Y, 27: v_private-V, 29: x-1-Z, 31: -eps,
        32: b, 33: 2+band-b, 34: b-y, 35: M-b, 36: U-b,
        39: d-y, 40: M-d, 41: U-d, 44: Y+Z-y, 45: M-Y-Z, 46: U-Y-Z,
        47: Q-z-Y-Z,                                      # C5
        48: T-x-Y-Z, 49: T-y-d, 50: T-z-b, 51: x+P-2*(Y+Z),  # C6
        52: T-y-a-g, 53: 2*T-y-a-2*g-h-b-Z,              # C1
        55: J-V-a+v_private, 57: V-J, 58: L, 59: e-L,
        61: T-y-g-b+Y-J, 62: T-Y-h-Z, 63: 2*T-y-g-b-h-Z-a,  # C2
        64: Q-y-Y,                                        # C3
        65: Q-d-z, 66: x+P-z-V-Y, 67: 2*x+2+D-b+Y-2*(z+V),  # C4
        68: T-b-J-L-y+Y, 69: 2*T-2*b-J-L-y+Y-c, 70: 3*T-K-2*b-y-Z,  # C8
        71: T-b-c, 72: T-y-J-L, 73: 3*T-K-Y-b-Z-y,       # C7
        75: 2+band-J-L, 76: J+L-y,
    }
    # C9. Its seventh displayed test is the already numbered atom 39.
    tx, ty = x-y+z-1, 2*y-Q
    sup = 1+x+ty
    r.update({
        79: Y-ty, 80: T-sup-eps, 81: Q-2*(sup-Q+y),
        82: Q-2*ty-2*K+x+y+Y+d, 83: Q-2*tx-D+b-Y-v_private+V,
        84: 2*Q-sup-1-z-K+x+b, 85: 2*Q-2*sup-K+b+d,
    })

    # The only explicit cut required here is choice 3 with earlier edge C.
    # The negative coordinates store negatives of the mathematical maxima.
    C = U-1
    j1, j2 = z-Z, y-Y
    theta, v0, w0 = -minus_theta, -minus_v, -minus_w
    amount = K-U-j1
    gain = y-1-eps-j2+gain_part
    vlo = (d+eps-j1)/2
    wlo = (x+eps-j1-c2)/2
    v_excess = Q-d-j1+U-y+gain
    w_excess = Q-x-j1-c2+U-y+gain
    v_diff = (amount+theta-2+gain)/2
    w_diff = (amount+theta-2-c2+gain)/2
    # Keep only referenced sides of minimum/maximum definitions. Setting
    # them to their mathematical values satisfies all these clauses.
    r.update({
        186: v0-vlo, 187: Z-v0, 188: vlo-v0,
        193: theta-y, 194: theta-(P+z-y), 195: y-theta, 196: P+z-y-theta,
        264: j2-c2, 265: 2*C-b-eps-c2, 266: c2-j2, 267: c2+b+eps-2*C,
        268: c2-gain_part, 269: C-Y-gain_part,
        270: gain_part-c2, 271: gain_part-C+Y,
        273: v_excess-v_max, 274: v_diff-v_max, 275: v_max-d,
        276: v_max-v_excess, 277: v_max-v_diff,
        279: w_excess-w_max, 280: w_diff-w_max, 281: w_max-x,
        282: w_max-w_excess, 283: w_max-w_diff,
        285: w0-wlo, 286: -w0, 287: wlo-w0,
        288: c2, 289: C-c2, 290: b+c2-C, 291: gain,
        292: M-gap, 293: U-gap, 296: Q+y-b-eps-j2+c2-gap,
        297: v_max-v0, 298: w_max-w0, 299: amount-v0-w0,
        300: v_max+w_max-amount,
    })
    return r


def reconstruct():
    # An affine form over the rationals is determined by its values at the
    # origin and the unit vectors. Every expression in residuals is affine.
    zero = [Fraction(0)]*len(COLUMNS)
    base = residuals(zero)
    vectors = {i: [b] for i, b in base.items()}
    for j in range(len(zero)):
        unit = zero.copy()
        unit[j] = Fraction(1)
        for i, value in residuals(unit).items():
            vectors[i].append(value-base[i])
    rows = {}
    for i, vec in vectors.items():
        den = lcm(*(x.denominator for x in vec))
        scaled = [int(x*den) for x in vec]
        scale = gcd(*scaled)
        check(scale and any(scaled[1:]), f"bad row {i}")
        rows[i] = tuple(a//scale for a in scaled)
    return rows


def assumptions():
    # Each entry uses the original clause number, independent of atom IDs.
    units = {
        2: 2, 3: -3, 4: 4, 5: -5, 6: -6, 7: 7, 8: 8,
        11: 12, 12: -13, 14: 15, 15: 16, 17: 18, 18: 19,
        20: 22, 21: 23, 23: 25, 25: 27, 27: 29, 29: -31, 30: 32,
        39: -47, 43: 55, 45: 57, 46: 58, 47: 59, 50: -64,
        124: 186, 129: 193, 130: 194,
        173: 264, 174: 265, 176: 268, 177: 269,
        180: 273, 181: 274, 184: 279, 185: 280, 188: 285,
        190: 292, 191: 293,
    }
    clauses = {i: (q,) for i, q in units.items()}
    clauses.update({
        9: (9, 10), 31: (33, 34), 32: (35, -36), 35: (40, -41), 38: (45, -46),
        40: (-48, -49, -50, -51), 41: (-52, -53), 49: (-61, -62, -63),
        51: (-65, -66, -67), 52: (-68, -62, -69, -70),
        53: (-71, -62, -72, -73), 55: (75, 76),
        57: (-79, -80, -81, -82, -83, -84, -39, -85),
        125: (187, 188), 131: (195, 196), 175: (266, 267), 178: (270, 271),
        182: (275, 276, 277), 186: (281, 282, 283), 189: (286, 287),
        193: (-288, -264, -289, -290, -291, -296, -265, -297, -298, -299, -300),
    })
    return clauses


def replay(lines):
    rows, book = reconstruct(), assumptions()
    initial = set(book)
    check(all(abs(q) in rows for c in book.values() for q in c), "unknown initial atom")
    references = {}
    nf = nr = 0
    for number, line in enumerate(lines, FIRST_DERIVED):
        try:
            fields = line.split()
            check(fields and fields[0] in ("F", "R"), "unknown step")
            check(all(re.fullmatch(r"-?[0-9]+", s) for s in fields[1:]), "bad integer")
            data = list(map(int, fields[1:]))
            if fields[0] == "F":
                check(data and len(data) % 2 == 0, "missing pair")
                clause = tuple(-q for q in data[::2])
                total = [0]*(len(COLUMNS)+1)
                for q, w in zip(data[::2], data[1::2]):
                    check(w > 0 and abs(q) in rows, "bad term")
                    for col, coeff in enumerate(rows[abs(q)]):
                        total[col] += coeff*(w if q > 0 else -w)
                check(not any(total[1:]), "unbalanced variables")
                check(total[0] < 0 or (total[0] == 0 and min(data[::2]) < 0),
                      "no arithmetic conflict")
                references[number] = ()
                nf += 1
            else:
                check(data.count(0) == 1, "separator")
                sep = data.index(0)
                clause, hints = tuple(data[:sep]), data[sep+1:]
                check(hints and all(abs(q) in rows for q in clause), "bad propagation")
                false = set(clause)
                check(not any(-q in false for q in false), "tautological target")
                for step, index in enumerate(hints, 1):
                    check(index in book and book[index], "absent, empty or forward reference")
                    alive = [q for q in book[index] if q not in false]
                    if step == len(hints):
                        check(not alive, "missing conflict")
                    else:
                        check(len(alive) == 1, "not a unit")
                        false.add(-alive[0])
                references[number] = hints
                nr += 1
            check(number == FIRST_DERIVED or book[number-1], "after empty clause")
            book[number] = clause
        except ValueError as exc:
            raise ValueError(f"line {number-FIRST_DERIVED+1}: {exc}") from exc
    check(references and not book[max(references)], "missing empty clause")
    # Trace the supplied references, without making a minimality assertion.
    used = {max(references)}
    for number in reversed(references):
        if number in used:
            used.update(references[number])
    check(used == set(book), "unexpected dependency set")
    check(set(rows) == {abs(q) for i in used for q in book[i]}, "unexpected atom set")
    return len(COLUMNS), len(rows), len(initial), nf, nr


if __name__ == "__main__":
    try:
        path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.txt")
        with path.open(encoding="ascii") as lines:
            n, a, c, nf, nr = replay(lines)
        print(f"PASS. {n} real variables, {a} atoms, {c} referenced initial clauses.")
        print(f"{nf} integer combinations and {nr} propagations. Empty clause.")
    except (OSError, ValueError) as error:
        sys.exit(f"FAIL. {error}")
