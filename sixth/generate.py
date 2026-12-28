"""Optional certificate discovery. Only the standard-library verifier is trusted.

Run with a *new* output filename. The generated proof is checked before it
is saved. Solver proof formats and search order are version dependent.
"""

import argparse
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

import z3 as Z
from pysat.solvers import Solver

from conditions import conditions
from discovery import problem
from linear import primitive
from verify import arithmetic, verify


def postorder(proof):
    """Emit shared proof nodes only once."""
    seen = set()
    stack = [(False, proof)]
    kind = proof.sort().kind()
    while stack:
        ready, node = stack.pop()
        if ready:
            yield node
        elif node.get_id() not in seen:
            seen.add(node.get_id())
            stack.append((True, node))
            for j in range(node.num_args() - 1):
                child = node.arg(j)
                if child.sort().kind() == kind:
                    stack.append((False, child))


def conclusion(proof):
    return proof.arg(proof.num_args() - 1)


def affine(term, columns):
    if Z.is_const(term):
        if Z.is_rational_value(term):
            return {0: term.as_fraction()}
        return {columns[str(term)]: Fraction(1)}
    if Z.is_mul(term) and term.num_args() == 2:
        return {k: v*term.arg(0).as_fraction()
                for k, v in affine(term.arg(1), columns).items()}
    if not Z.is_add(term):
        raise ValueError(f"unknown affine term {term}")
    result = {}
    for arg in term.children():
        for k, v in affine(arg, columns).items():
            result[k] = result.get(k, 0) + v
    return result


def identify(term, system, columns):
    """Look up a normalized Z3 inequality as a signed literal of the input."""
    if Z.is_not(term):
        return -identify(term.arg(0), system, columns)
    if Z.is_true(term) or Z.is_false(term):
        return 1 if Z.is_true(term) else -1
    if not (Z.is_le(term) or Z.is_lt(term) or Z.is_ge(term) or Z.is_gt(term)):
        raise ValueError("expected an inequality")
    a, b = term.children()
    if Z.is_le(term) or Z.is_gt(term):
        a, b = b, a
    vec = affine(a, columns)
    for k, v in affine(b, columns).items():
        vec[k] = vec.get(k, 0) - v
    idx = system.ids[primitive(vec)]
    return -idx if Z.is_lt(term) or Z.is_gt(term) else idx


def row_data(lits, weights):
    denom = lcm(*(w.denominator for w in weights))
    ints = [int(w*denom) for w in weights]
    factor = gcd(*ints)
    return [v for lit, w in zip(lits, ints) if w for v in (lit, w//factor)]


def conflicts(system, proof):
    """Mine selected arithmetic suggestions, independently validating each.

    Normalization of the solver rows may differ from that in linear.py.
    Try an exact dual search for supports with unknown multipliers.
    Discard any remaining unusable suggestions. The completion step adds
    verified arithmetic conflicts until there is no Boolean model left.
    """
    columns = {v: i for i, v in enumerate(system.variables, 1)}
    cache = {}

    def lit(expr):
        if expr not in cache:
            cache[expr] = identify(Z.simplify(expr), system, columns)
        return cache[expr]

    discarded = 0
    repaired = 0
    spares = set()
    for p in postorder(proof):
        if str(p.decl().name()) != 'th-lemma':
            continue
        params = list(map(str, p.decl().params()))
        if params[0] != "arith":
            continue
        result = conclusion(p)
        terms = [conclusion(p.arg(i)) for i in range(p.num_args() - 1)]
        terms += [Z.Not(c) for c in (result.children() if Z.is_or(result) else [result])]
        try:
            lits = [n for n in map(lit, terms) if abs(n) != 1]
            weights = [abs(Fraction(v)) for v in params[3 if params[1] == 'lp-linear' else 2:]]
        except (ValueError, KeyError, IndexError, ZeroDivisionError):
            discarded += 1
            continue
        if not lits or len(lits) != len(weights) or not any(weights):
            if lits:
                spares.add(tuple(sorted(lits)))
            discarded += 1
            continue
        scaled = [w/gcd(*(v for k, v in system.rows[abs(i)] if k))
                  for w, i in zip(weights, lits)]
        for trial in (weights, scaled):
            data = row_data(lits, trial)
            try:
                clause = arithmetic(system.rows, data)
            except ValueError:
                continue
            yield clause, data
            break
        else:
            spares.add(tuple(sorted(lits)))
            discarded += 1
    for lits in sorted(spares):
        try:
            pair = dual_conflict(system, lits)
        except (ValueError, ZeroDivisionError):
            continue
        yield pair
        repaired += 1
    print(f"Repaired {repaired} of {discarded} solver suggestions.", flush=True)


def explain(clauses, goal):
    """Justify a learned clause by unit propagation. Keep relevant steps."""
    known = {-a for a in goal}
    trail = []
    dead = None
    while dead is None:
        start = len(trail)
        for i in range(1, len(clauses)):
            last = None
            for v in clauses[i]:
                if v in known:
                    break
                if -v not in known:
                    if last is not None:
                        break
                    last = v
            else:
                if last is None:
                    dead = i
                    break
                known.add(last)
                trail.append((i, last))
        if start == len(trail) and dead is None:
            raise ValueError(f"propagation did not prove {goal}")
    use = [dead]
    want = {-v for v in clauses[dead]}
    for i, lit in reversed(trail):
        if lit in want:
            use.append(i)
            want.update(-v for v in clauses[i] if v != lit)
    return list(reversed(use))


def compress(n, clauses, steps):
    """Backward slice from the empty clause, renumbering surviving hints."""
    if clauses[-1]:
        raise ValueError("no empty clause")
    want = {len(clauses)-1}
    for j in range(len(clauses)-1, n, -1):
        if j in want and steps[j][0] == "R":
            want.update(steps[j][1])
    index = {i: i for i in range(n+1)}
    for i in range(n+1, len(clauses)):
        if i not in want:
            continue
        index[i] = len(index)
        kind, data = steps[i]
        if kind == "R":
            data = [*clauses[i], 0, *(index[v] for v in data)]
        yield kind + " " + " ".join(map(str, data))


def core_finder(system):
    """Cache the equivalences between signed labels and affine constraints."""
    v = [Z.RealVal(1)] + [Z.Real(name) for name in system.variables]
    solver = Z.Solver()
    assumptions = {}
    literals = {}
    for i, row in system.rows.items():
        atom = sum(a*v[j] for j, a in row) >= 0
        key = Z.Bool("track%d" % i)
        for label, lit in ((key, i), (Z.Not(key), -i)):
            assumptions[lit] = label
            literals[label] = lit
        solver.add(key == atom)

    def support(assignment):
        if solver.check(*(assumptions[i] for i in assignment if i in assumptions)) != Z.unsat:
            raise ValueError("the arithmetic assignment could not be refuted")
        return [literals[key] for key in solver.unsat_core()]

    return support


def dual_conflict(system, support):
    """Produce a verified nonnegative combination for a failed Boolean model."""
    # Ask for exact multipliers. Strict summands give a contradiction
    # at zero. With only weak summands the constant must be negative.
    w = [Z.Real("weight%d" % j) for j in range(len(support))]
    dual = Z.SolverFor("QF_LRA")
    total = {}
    strict = Z.RealVal(0)
    for literal, weight in zip(support, w):
        dual.add(weight >= 0)
        if literal < 0:
            strict = strict + weight
        for j, a in system.rows[abs(literal)]:
            total[j] = total.get(j, 0) + (a if literal > 0 else -a)*weight
    constant = total.pop(0, Z.RealVal(0))
    dual.add(*(a == 0 for a in total.values()))
    dual.add(constant <= 0, Z.Or(constant <= -1, strict >= 1))
    if dual.check() != Z.sat:
        raise ValueError("no dual multipliers")
    model = dual.model()
    data = row_data(support, [model.eval(a).as_fraction() for a in w])
    return arithmetic(system.rows, data), data


def complete(system, clauses, steps):
    """Separate any residual feasible Boolean assignments by arithmetic rows."""
    count = 0
    find_core = core_finder(system)
    with Solver(name="g3", bootstrap_with=clauses[1:]) as sat:
        while sat.solve():
            clause, data = dual_conflict(system, find_core(sat.get_model()))
            steps[len(clauses)] = ("F", data)
            clauses.append(clause)
            sat.add_clause(clause)
            count += 1
            if count % 250 == 0:
                print(count, "extra arithmetic steps", flush=True)
    print("Added", count, "arithmetic steps.", flush=True)


def generate():
    Z.set_param(proof=True)
    system = conditions()
    solver, _ = problem(system)
    solver.set("arith.solver", 2)
    print("Looking for arithmetic conflicts.", flush=True)
    if solver.check() != Z.unsat:
        raise ValueError("no contradiction from the first solver")
    clauses = [None] + system.clauses
    steps = {}
    print("Reading arithmetic proof.", flush=True)
    for clause, data in conflicts(system, solver.proof()):
        steps[len(clauses)] = ("F", data)
        clauses.append(clause)
    print(f"Testing {len(steps)} arithmetic conflicts.", flush=True)
    complete(system, clauses, steps)
    with Solver(name="g3", bootstrap_with=clauses[1:], with_proof=True) as sat:
        if sat.solve():
            raise ValueError("more arithmetic conflicts needed")
        proof = sat.get_proof()
    print("Boolean proof length:", len(proof), flush=True)
    for line in proof:
        if line.startswith("d"):
            continue
        goal = tuple(map(int, line.split()[:-1]))
        steps[len(clauses)] = ("R", explain(clauses, goal))
        clauses.append(goal)
        if not goal:
            break
    return list(compress(len(system.clauses), clauses, steps))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    path = parser.parse_args().output
    if path.exists():
        parser.error("output already exists")
    lines = generate()
    print("Verified (variables, atoms, clauses, F, R):", verify(lines))
    with path.open("x", encoding="ascii", newline="\n") as out:
        out.write("\n".join(lines)+"\n")
