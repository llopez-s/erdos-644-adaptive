# A 67/80 bound for seven local edges

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Independent integer verifier](independent_check.py) · [Lean statement](Statement.lean) · [Research record](../RESEARCH.md)

For a family of $k$-sets with a transversal of at most two points for every subfamily of at most seven edges, we obtain

$$
\tau \le \lceil 67k/80\rceil + 1 .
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
2. [verify.py](verify.py) works with sparse integer rows. There are 67 real variables, 480 primitive comparisons and 360 initial clauses. The proof uses 1,158 nonnegative combinations of inequalities and 469 reverse unit propagation steps. Of the arithmetic contradictions, 1,015 have negative constant term and 143 have zero constant term with a strict summand. The final empty clause has index 1,987.
3. The 12 unit tests cover valid and corrupted inputs to the two implementations. The proof must be checked to its last line. An arithmetic sum of weak inequalities with zero constant term alone is inconclusive.
4. [masks.py](masks.py) checks 490 combinations of incidence types and masks across 19 assignments. It also checks the 80 coefficients of the ten price evaluations in Lemma 12. The resulting inequalities and the reasons that the indicated regions exist must still be checked in the paper.
5. [rounding.py](rounding.py) verifies the small-size calculation in Lemma 13 independently, including 30 integer profiles for $2\le k<43$. The condition on $z$ rules out the apparent exception at $k=11$. From 43 onward the proof uses the slope of a linear lower bound. A separate grid of $80^3$ combinations of fractional parts is only a stress test.

## What changed mathematically

The earlier [second paper](../supplement/paper.pdf) had an explicit obstruction to lowering its coefficient by adjusting its parameters. Here the three comparison rows retain their earlier edge $R$. In the local notation of Section 7, $BR\subseteq BE$ and $W$ misses $BE$. This gives two new restrictions.

* Lemma 12 marks points of $R$ in the triple $B,E,W$ and assigns masks to their incidence regions. Only two of the three doubles can be marked. This makes one unmarked private region dispensable. The ten prices reduce to seven tests.
* Lemma 13 cuts three disjoint doubles at once. The $BE$ cut must contain $BR$ and the $EW$ cut takes $ERW$ first. For a disjoint reply $H$, the triple $B,R,H$ has empty intersection. The choice of the original minimizing triple forces a lower bound on $RH$. Most of the possible contact inside $B\cup E\cup W$ has already been excluded. The resulting lower bound outside the union supplies the missing condition for Lemma 11. When the three upward roundings would cost too much, rounding just the first cut down preserves all pair sums.

The reduction uses the two new restrictions separately in each of the three rows. The final lower-gap and upper-gap closing tests and the extra gap-middle test of the second paper are unnecessary. No previous upper bound is assumed.

## Lean check of the numerical step

[Statement.lean](Statement.lean) has 34 free real coordinates. There are 33 defined minima, 18 auxiliary disjunctions and 155 fields in the conjunction of requirements. The following numbers refer to the suffixes of the fields. Gaps come from the encoding of definitions.

| Field numbers | Source |
| --- | --- |
| 2–6 | Initial triple |
| 10–23, 24–47, 51–63 | The three replies and auxiliary tests |
| 64–75 | Overlap and four further tests |
| 89–170, 181–262, 279–360 | Rows GI, IG and IF, respectively |

The proof of `noCounterprofile` states that no real values satisfy those requirements. The [driver](lean_check.py) reuses the [Lean proof generator](../lean/README.md) with the data in this directory. The temporary directory named `supplement` contains exactly four inputs copied from this directory. The generated statement must agree with the checked-in statement. The driver invokes [build.py](../lean/build.py) for fresh regeneration, compilation and inspection of the final axiom reports.

Use Lean 4.37.1 and a compiled [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) with its dependencies. The first command compares sources only. The second runs the Lean kernel. The optional export directory must be new.

~~~
python -IB -S -X utf8 lean_check.py --check-source
python -IB -S -X utf8 lean_check.py --mathlib /path/to/mathlib4 --lean /path/to/lean --export generated
~~~

This verifies the numerical contradiction. The proof that a counterexample to the bound would furnish such real coordinates is in the manuscript. There is no claim of formal verification of that implication.

The [symbolic audit](audit80.py) separately transcribes the 155 requirements, parses the generated sources and reconstructs the arithmetic and propositional proof. Run the following in this directory. The scripts use the common tools in [lean](../lean/). They exercise altered statements, invalid proof data, malformed axiom reports and incompatible command options.

~~~
python -IB -X utf8 audit80.py
python -IB -X utf8 test_audit80.py -v
python -IB -X utf8 test_wrapper80.py
~~~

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

[local_arithmetic.py](local_arithmetic.py) checks 69 arithmetic consequences of local hypotheses. [direct_model.py](direct_model.py) uses 121 predicates on the 34 original quantities and avoids the clause compiler. [equivalence.py](equivalence.py) compares 45 groups and 33 definitions separately, before using global inconsistency. Its source line references must be adjusted if the layout of [conditions.py](conditions.py) changes. [replay_crosscheck.py](replay_crosscheck.py) also checks the arithmetic and runs MiniSat and CaDiCaL without the recorded propagation instructions.

[generate.py](generate.py) needs a fresh output name. Solver proof formats and search order may vary. The supplied certificate is verified entirely with integers. To typeset the note, run `tectonic paper.tex` with [pivots.tex](pivots.tex), [responses.tex](responses.tex) and [closing.tex](closing.tex) in the same directory.

## Credits

Lidia López Sanz initiated and directed this project. OpenAI Codex (GPT-6) developed the mathematical argument, experiments, manuscript and code. Separate GPT-6 contexts attempted to refute the paper and the formal translation. They contributed the independent integer verifier, the symbolic audit and the associated tests. The numerical and combinatorial reductions are open to external review. No independent human review is claimed.
