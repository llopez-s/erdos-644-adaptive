# A 61/73 bound for seven local edges

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Independent integer verifier](independent_check.py) · [Lean statement](Statement.lean) · [Research record](../RESEARCH.md)

For a family of $k$-sets with a transversal of at most two points for every subfamily of at most seven edges, we obtain

$$
\tau \le \lceil 61k/73\rceil + 2 .
$$

This is a partial result on [Erdős Problem 644](https://erdosproblemaday.com/problem/644). Both asymptotic questions remain open here. The proof covers all positive $k$ and extends to infinite families. For the variant testing exactly seven distinct edges take the maximum with 6.

## Check the proof

The argument from a family to a finite system of real inequalities is in Sections 2–7. From this directory use Python 3.12. All of these checks use only the standard library.

~~~
python -IB -S independent_check.py
python -IB -S independent_check.py --compare
python -B -S verify.py
python -B -S -m unittest -v test_verify test_independent_check
python -B -S masks.py
python -IB -S rounding.py
~~~

1. [independent_check.py](independent_check.py) reconstructs the inequalities with dense integer vectors. The default run reads only [certificate.txt](certificate.txt). The additional comparison loads [conditions.py](conditions.py) and [linear.py](linear.py) after the independent replay and compares every primitive row and initial clause in order.
2. [verify.py](verify.py) works with sparse integer rows. There are 154 real variables, 917 primitive comparisons and 681 initial clauses. The proof uses 428 nonnegative integer combinations of inequalities and 271 reverse unit propagation steps. Of the arithmetic contradictions, 391 have negative constant term and 37 have zero constant term with a strict summand. The final empty clause has index 1,380.
3. The 12 unit tests cover valid and corrupted inputs to the two implementations. The proof must be checked to its last line. An arithmetic sum of weak inequalities with zero constant term alone is inconclusive.
4. [masks.py](masks.py) checks 522 combinations of incidence types and masks across 20 assignments. It also checks the 80 coefficients of the ten price evaluations in Lemma 13. The resulting inequalities and the reasons that the indicated regions exist must still be checked in the paper.
5. [rounding.py](rounding.py) checks the correction to the ceilings in Lemma 14 with exact rational arithmetic. There are 53 patterns for the positions of fractional parts and the ceiling of their sum. Only two can overshoot the budget. In both of those cases, every required inequality is affine on each half of a simplex. Its vertices cover both possible tie choices and every denominator.

## What changed mathematically

The [previous paper](../seven/paper.pdf) gave $\lceil 67k/80\rceil+1$. The leading coefficient here is smaller by $11/5840$. Since the additive constant is one larger, use the smaller of the two integer bounds. For example, at $k=730$ the new bound gives 612 instead of 613.

* Section 6 spends part of the avoidance budget in the second double region of the minimizing triple. The remaining intersection $Y$ has size at most $Q/2$. This gives a new two-block test in Lemma 11.
* Lemma 14 orders the same triple in two ways. With $(B,E,W)$ it uses $R$ as the earlier edge. With $(E,B,W)$ it uses $C$. The new query can cut both private parts and pairwise intersections. The query contains the whole intersection of the first edge with the earlier edge.
* Contact with the earlier edge forces a lower bound outside the union of the triple. Under the last alternative in Lemma 14, if (6) were to fail at $i=3$, that same contact would be too small to satisfy the inequality for another triple. The last alternative of the lemma uses **both** bounds on the excess simultaneously. [equivalence.py](equivalence.py) compares that disjunction directly with its three encoded clauses in each application.

The proof is independent of every preceding upper estimate.

## Lean check of the numerical step

[Statement.lean](Statement.lean) has 34 free real coordinates. There are 120 defined minima, 18 auxiliary disjunctions and 203 fields in the conjunction of requirements. The following numbers refer to the suffixes of the fields. Gaps come from the encoding of definitions.

| Field numbers | Source |
| --- | --- |
| 2–6 | Initial triple |
| 10–24, 25–49, 53–66 | The three replies and auxiliary tests |
| 67–78 | Overlap and four further tests |
| 92–279, 290–477, 494–681 | Rows GI, IG and IF, respectively |

The proof of `noCounterprofile` states that no real values satisfy those requirements. The [driver](lean_check.py) reuses the [Lean proof generator](../lean/README.md) with the data in this directory. The temporary directory named `supplement` contains exactly four inputs copied from this directory. The generated statement must agree with the checked-in statement. The driver invokes [build.py](../lean/build.py) for fresh regeneration, compilation and inspection of the final axiom reports.

Use Lean 4.37.1 and a compiled [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) with its dependencies. The first command compares sources only. The second runs the Lean kernel. The optional export directory must be new.

~~~
python -IB -S -X utf8 lean_check.py --check-source
python -IB -S -X utf8 lean_check.py --mathlib /path/to/mathlib4 --lean /path/to/lean --export generated
~~~

This verifies the numerical contradiction. The proof that a counterexample to the bound would furnish such real coordinates is in the manuscript. There is no claim of formal verification of that implication.

Run `python -IB -S -X utf8 test_wrapper73.py` to check six source-driver behaviours in a disposable copy. The tests include altering a strict inequality and deleting the statement.

The [symbolic check](check_statement.py) is a separate transcription of the mathematical requirements. It compares all 203 fields after normalization, tests the overflow inequalities and rejects ten altered statements. With an export it can also parse the arithmetic atoms and initial clauses, check the references in the generated modules and replay the integer proof without the Python generator. The parser is specific to these files. Only compilation with Lean checks elaboration and the proof terms.

~~~
python -IB -S -X utf8 check_statement.py --self-test
python -IB -S -X utf8 lean_check.py --check-source --export exported
python -IB -S -X utf8 check_statement.py --export exported --certificate certificate.txt --self-test
~~~

The source generation and replay above do not run the Lean kernel. The full compilation used Lean 4.37.1 and reported only `propext`, `Classical.choice` and `Quot.sound` as axioms of both final theorems. Five generated parts of `Transfer.lean` derive minimum identities without using the local hypothesis `h`, so Lean prints unused-variable warnings.

## Additional diagnostics and regeneration

Install the optional packages in a separate environment. Their versions are recorded in [requirements-discovery.txt](requirements-discovery.txt).

~~~
python -m pip install -r requirements-discovery.txt
python local_arithmetic.py
python equivalence.py
python direct_model.py
python replay_crosscheck.py
python generate.py new-certificate.txt
python verify.py new-certificate.txt
~~~

[local_arithmetic.py](local_arithmetic.py) checks 157 arithmetic consequences of local hypotheses. [direct_model.py](direct_model.py) uses 169 predicates on the 34 original quantities and avoids the clause compiler. [equivalence.py](equivalence.py) substitutes all 120 minima and the Boolean definitions, tests the 478 auxiliary clauses, and checks 63 groups of formulas separately. This avoids inferring equivalence merely because the full systems are both inconsistent. [replay_crosscheck.py](replay_crosscheck.py) also checks the arithmetic and runs MiniSat and CaDiCaL without the recorded propagation instructions.

[generate.py](generate.py) needs a fresh output name. Solver proof formats and search order may vary. The supplied certificate is verified entirely with integers. To typeset the note, run `tectonic paper.tex` with [pivots.tex](pivots.tex), [responses.tex](responses.tex) and [closing.tex](closing.tex) in the same directory.

## Credits

Lidia López Sanz initiated and directed this project. OpenAI Codex (GPT-6) developed the mathematical argument, experiments, manuscript and code. Separate GPT-6 contexts attempted to refute the paper and the formal translation. The dense integer verifier adapts the independent implementation from the third paper. The direct real formulation and local equivalence comparisons were supplied by a fresh reviewer of this note. The numerical and combinatorial reductions are open to external review. No independent human review is claimed.
