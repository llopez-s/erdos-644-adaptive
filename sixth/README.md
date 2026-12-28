# A 5/6 bound for seven local edges

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Formal numerical statement](Statement.lean) · [Research record](../RESEARCH.md)

For a $k$-uniform family in which every subfamily of at most seven edges has a transversal of at most two points, the manuscript proves

$$
\tau\le\lceil5k/6\rceil+1 .
$$

This is a partial result on [Problem 644](https://erdosproblemaday.com/problem/644). The proposed leading term $3k/4$ and convergence for every fixed sample size remain unresolved.

## Verification with standard Python

Work in this directory with Python 3.12. For the shortest independent check download only [short_check.py](short_check.py) and [certificate.txt](certificate.txt), then run the first command. All other commands here assume a checkout of the repository.

~~~
python -IB -S -X utf8 short_check.py
python -IB -S -X utf8 independent_check.py
python -IB -S -X utf8 independent_check.py --compare
python -B -S -X utf8 verify.py
python -B -S -X utf8 -m unittest -v test_verify test_independent_check test_rounding test_choices
python -B -S -X utf8 masks.py
python -IB -S -X utf8 incidences.py
python -IB -S -X utf8 test_witnesses.py
~~~

Section 7 of the paper defines the certificate rules. The three checkers use different transcriptions and representations of the inequalities. The short checker reconstructs only the 61 premises, 105 arithmetic rows and 22 real coordinates needed by the derivation. The comparison mode also executes [conditions.py](conditions.py) from the directory of the certificate to compare the names, primitive rows and ordered clauses. It should only be used with trusted source files.

| Item | Count |
| --- | ---: |
| Input sizes | 13 |
| Defined minima | 38 |
| Affine inequalities | 299 |
| Requirements after expanding the definitions | 62 |
| Initial clauses including True and minimum definitions | 193 |
| Integer contradictions with negative constant | 37 |
| Strict contradictions at zero | 66 |
| Unit propagation chains | 45 |
| Cited clauses counted with multiplicity | 1,309 |
| Final empty clause number | 341 |

The 27 unit tests include rational cut choices, rounding and deliberately invalid certificates. [masks.py](masks.py) checks 632 ordered combinations of incidence types and masks across 22 assignments and recomputes 60 price coefficients. [incidences.py](incidences.py) uses a separate enumeration and checks that the C5 and C6 product list is exact. The capacity arguments are in the paper. [test_witnesses.py](test_witnesses.py) checks two rational profiles that each violate exactly one of the 62 requirements. One violates (C9), the other the last trace cut. Thus each constraint matters even in the full model. Neither example asserts that a family of sets realizes the profile.

## Lean verification and scope

[Statement.lean](Statement.lean) expresses the final requirements over the 13 original real coordinates. [statement.py](statement.py) emits this statement and a proof that it implies the clause system. The [driver](lean_check.py) reuses the arithmetic proof infrastructure in [lean](../lean/) in a clean temporary directory. It compares the regenerated statement with the committed source. Give each export a fresh directory.

~~~
python -IB -S -X utf8 lean_check.py --check-source --export exported
python -IB -S -X utf8 check_statement.py --export exported --self-test
python -IB -S -X utf8 check_short_projection.py --source . --export exported
python -IB -S -X utf8 test_wrapper.py
python -IB -S -X utf8 stress_verifier.py --export exported --regenerate
~~~

The first command generates nine Lean modules and checks source reproduction. The second matches the numerical requirements against a separate transcription, replays the proof and rejects 228 edits. The third command checks the projection onto the short proof against the exported clauses and their coefficients. The wrapper tests exercise six behaviours, including a changed strict inequality and a missing statement. The stress tests include 4,131 corruptions of actual proof lines.

To compile all nine modules, use Lean 4.37.1 and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) with its dependencies.

~~~
python -IB -S -X utf8 lean_check.py --mathlib /path/to/mathlib4 --lean /path/to/lean
~~~

The compiled theorems Erdos644.noRealSolution and Erdos644.noCounterprofile reported only propext, Classical.choice and Quot.sound. Two parts of the transfer proof use no local requirements because they derive identities for minima. They produce unused-variable warnings. The formal theorem rules out numerical profiles. The proof that a violating family would produce such a profile, including the integer choices of queries, is in the manuscript.

## Optional diagnostics and regeneration

Install the [pinned packages](requirements-discovery.txt) in a separate environment. Use a new filename for generation.

~~~
python -m pip install -r requirements-discovery.txt
python run_audits.py
python replay_crosscheck.py
python generate.py new-proof.txt
python verify.py new-proof.txt
~~~

[The direct model](independent.py) uses 23 groups of constraints. [translation.py](translation.py) checks equivalence one group at a time and the semantics of the 38 minima. The [audit driver](run_audits.py) also runs the independent incidence tests, 62 branch tests, 22 closing tests, checks for integer queries and two models using the individual incidence types of five edges. [contacts.py](contacts.py) treats (C9) and [full_trace.py](full_trace.py) treats the last reply. [logic.py](logic.py) checks the integer conflicts without relying on their weights and checks each propagation implication without using the given order. The SAT cross-check uses MiniSat and CaDiCaL with only the original clauses and the integer conflicts. Generation uses Z3 to find candidate conflicts and, if necessary, reconstruct their multipliers by linear programming. Search order may depend on the solver version. Every generated proof is checked with exact integers.

The manuscript can be typeset with **tectonic paper.tex** in this directory. The source includes [pivots.tex](pivots.tex), [responses.tex](responses.tex), [forcing.tex](forcing.tex) and [closing.tex](closing.tex).

## Attribution

Lidia López Sanz initiated and directed this project. OpenAI Codex (GPT-6) developed the mathematical argument, experiments, code and text. Separate GPT-6 contexts attempted to refute the set-theoretic proof, reconstructed the arithmetic and audited the Lean translation. No independent human review is claimed. The paper explains its use of [Crick's grouped rounding](https://doi.org/10.5281/zenodo.25719385), [Osorio Oviedo's assignment](https://github.com/osvo/erdos-644-three-blocks/tree/main/offsets) and earlier work.
