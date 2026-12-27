# A two-gap bound for seven edges

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Numerical system](conditions.py) · [Certificate](certificate.txt) · [Checker](verify.py)

For every $k\ge1$, if every subfamily of at most seven edges has a transversal of at most two points, the transversal number of the $k$-uniform family satisfies

$$
\tau\le\left\lceil\frac{346k}{413}\right\rceil+1 .
$$

This is a partial result on [Erdős Problem 644](https://erdosproblemaday.com/problem/644). Both the proposed leading coefficient $3/4$ and the convergence question for all fixed sample sizes remain open here. Testing exactly seven distinct edges gives the maximum of the bound above and 6.

The difference in slope from the [first note](../paper.pdf) is $1/15281$. The improvement in the integer bound first occurs at $k=413$. This note gives a self-contained proof for all positive integers.

## Reproduce the checks

Use Python 3.12 from this directory. The following commands need only the standard library.

```sh
python verify.py
python -m unittest -v test_verify
python masks.py
python rounding.py
python boundary.py
```

* [The exact verifier](verify.py) reconstructs the 91 real variables, 604 arithmetic atoms and 544 initial clauses from [conditions.py](conditions.py) and [linear.py](linear.py). It checks 841 integer combinations and 336 unit propagation steps ending in the empty clause. It reads no solver output other than this certificate.
* [Incidence checks](masks.py) test 454 ordered pair and mask choices across 18 assignments. The paper supplies the capacity arguments.
* [Rounding checks](rounding.py) cover the exceptional small sizes and all 413 residue classes for the integer cuts in Lemma 13. Adding 413 to $k$ adds fixed integers to all four counts in that lemma. An additional stress test constructs feasible allocations for 28,564 sorted integer profiles through $k=129$.
* [A boundary example](boundary.py) checks an entire segment of the parametric numerical system for $412.9999\le K<413$ with $f=67$. It verifies the signs of the affine rows from the two rational columns of [endpoints.json](endpoints.json). The right endpoint is excluded. The example concerns only these necessary conditions. It makes no claim that sets realize the coordinates.

## Review guide

1. Check the two gaps in Lemmas 5 and 6. The upper endpoint $U^+$ accounts for integer rounding when all three contacts are restricted at once.
2. Check the two additional restrictions in Lemmas 9 and 10. For the latter, rows II and III handle different cases of the inequality $C\le Q-p$. Row IV handles $C>Q-p$.
3. Check Section 7 against the implementation. The lower-gap test retains the stronger hypothesis $2f+2\epsilon\le y$ for the pair of colour demands, even though the singleton and total estimates allow more. The simultaneous test uses a floor in the contact cut and three double regions.
4. Check the reduction against the code, especially strict inequalities and which pairs of edges enter each local contradiction. The certificate proves the inconsistency of the encoded real system. It cannot certify the translation of a set-theoretic argument into that system.

## Optional cross-checks from the adversarial review

[The incidence cross-check](pair_crosscheck.py) uses the standard library. It enumerates 285 unordered pair and mask choices across 21 assignments including the alternate branches in the proof. It checks all ten price vectors coefficient by coefficient.

```sh
python pair_crosscheck.py
python -m pip install -r requirements-discovery.txt
python replay_crosscheck.py
python direct_model.py
python equivalence.py
python local_arithmetic.py
```

- [A separate replay](replay_crosscheck.py) uses the original input rows and clauses. It checks the integer combinations and propagation steps again. It also checks Boolean inconsistency with MiniSat and CaDiCaL after discarding all 336 propagation lines, including the final contradiction.
- [The direct model](direct_model.py) uses Z3 to express 139 predicates on 34 geometric coordinates and the parameter $K$. It checks the half-open segment and the contradiction at $K=413$ without importing the published row or clause generator.
- [Local comparisons](equivalence.py) check the 57 auxiliary minima and the Boolean definitions, and compare the substantive clauses with the direct model in 54 groups. This diagnostic uses line numbers in the distributed copy of `conditions.py`.
- [Arithmetic implications](local_arithmetic.py) check 68 selected consequences under the hypotheses of individual steps. The hypotheses here come from the arguments in the paper.

Run these scripts without Python's optimization flags. They are additional tests of the proof and its translation. The standard certificate checker and the proof itself do not require these packages.

## Formal check of the numerical step

The [Lean statement](../lean/Statement.lean) contains the inequalities in the 34 real input coordinates. The [formal proof](../lean/Infeasible.lean) shows that they are inconsistent. See the [build and review guide](../lean/README.md) for reproduction and the scope of the proof.

## Optional discovery

The checker does not require Z3, PySAT or a network connection. In an isolated environment, the optional tools can look for another proof and another boundary example.

```sh
python -m pip install -r requirements-discovery.txt
python generate.py regenerated.txt
python verify.py regenerated.txt
```

[generate.py](generate.py) mines arithmetic conflicts, validates the multipliers by integer arithmetic, and seeks additional conflicts if a Boolean model survives. A SAT proof is converted to the replay format in the paper. Different solver versions can produce different proofs. [find_boundary.py](find_boundary.py) writes a new pair of endpoints to the working directory. It requires the discovery environment. Run it in a copy without an existing `endpoints.json` and then use `python boundary.py` there.

## Attribution

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed and wrote the mathematics, experiments, code and manuscript. A separate GPT-6 context performed an adversarial review and contributed the allocation for small sizes in Lemma 13 and the cross-checks above. This is a submission for independent assessment. No human peer review or priority determination is claimed.
