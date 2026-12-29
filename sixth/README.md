# A 5/6 bound for seven local edges

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Formal numerical statement](Statement.lean) · [Research record](../RESEARCH.md)

For a $k$-uniform family in which every subfamily of at most seven edges has a transversal of at most two points, the manuscript proves

$$
\tau\le\lceil5k/6\rceil+1 .
$$

This is a partial result on [Problem 644](https://erdosproblemaday.com/problem/644). The proposed leading term $3k/4$ and convergence for every fixed sample size remain unresolved.

## Details for checking the combinatorial reductions

The following details apply to the [minimum argument](pivots.tex) here and to its [earlier form](../seven/pivots.tex). Use $T=K-f$. The respective values of $K+f$ are 7 and 93.

* In the case $p<P+q$, the inequality $p\le a$ follows from minimality because $q,h<p$. For the upper bound, the initial query has size $K-p+r$. Completing it to at least $T$ removes at least $p-r-f$ from $Q_1$. Thus $a\le K-q-r-(p-r-f)=K+f-p-q$. The additional point from $P_1$ does not change this estimate.
* In the initial minimization, first apply the two-edge selection to $q$ using $p+q\le K$. This gives $2p+q\le K+f$, hence $p\le(K+f)/2$, before the argument for any $s<p$. In the third note this gives $p\le46.5$.
* In the lower gap lemma, $|RW|=u+v+o\le b+d+p-T+K-b-d=p+f$. Hence the first block $BE\cup RW$ has size at most $2p+f$.

The [third note's further query](../seven/responses.tex) uses both orientations. In the case $b\ge y$, for $G$ one has $r=y$ and $b<x$ would improve the largest entry, so $b\ge x=l$. For $I$ one has $l=y$ and $b\ge l$ immediately. The [present argument](responses.tex) uses only the first orientation in that lemma.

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

## Experiments below the 5/6 bound

These two experiments are independent of the proof above. Run them in this directory with standard Python.

~~~
python -IB -S -X utf8 check_rescaling.py
python -IB -S -X utf8 symmetric_replies.py
~~~

### Changing the numerical parameter

[The rescaling check](check_rescaling.py) compares its source for the constraints to [conditions.py](conditions.py). Apart from naming the function and qualifying its class, the only change makes $K$ a real variable in place of $6$, with $f=1$. The trial ratio is $1-1/K$. The resulting system has 52 coordinates, 300 nonconstant atoms and 193 clauses, including the clauses that define the minima.

[Four rational vectors](rescaling.txt) are given in variable order, starting with $K$. The first two witness $[4,5]$, the last two $[5,6)$. The two witnesses at $5$ may differ. In each clause the checker finds a single literal that holds at both ends of a segment, allowing a strict inequality to become equality only at the omitted right end. Each row is affine in the full vector, so the same literal holds along the linear interpolation. This proves feasibility of this particular numerical system throughout $[4,6)$. As a negative control the checker rejects the second pair for the closed interval.

With the [optional dependencies](requirements-discovery.txt) above, the following command searches for new vectors using Z3, checks them using rational arithmetic and writes only the four vectors to standard output. The search imposes a disjunction of paired endpoint tests for each clause. A timeout is inconclusive, and different runs may find different valid vectors.

~~~
python check_rescaling.py --search
~~~

The paper justifies the transfer from set families at $K=6$. One delicate step occurs in the [pair query in the proof of the gap](pivots.tex). Write $\sigma$ for the sum of the three doubles. When they all exceed $Q/2$ and are at most $Q$, test (S) becomes $\sigma>3Q-T=2K-5$ with $Q=K-2$ and $T=K-1$. At $K=6$ this contradicts the query bound $\sigma\le K+1$.

For $5<K<6$ these two inequalities are compatible even if both new doubles strictly exceed the starting one. Take $s=(K+7)/6$ and give each new double the query cap $t=(K+1-s)/2$. Then $Q/2<s<t<2Q/3$ and $s+2t=K+1>2K-5$. This example concerns only that step. Neither the triple nor the interpolated vectors establish the existence of a counterexample family.

### Two symmetric replies

[The incidence test](symmetric_replies.py) uses four sets $A,B,R,S$ of size 59 with $|A\cap B|=23$. Each of $R,S$ avoids $A\cap B$, takes 23 points in each exclusive side and has 13 points outside $A\cup B$. The overlap of $R,S$ in the two sides and the exterior has sizes $x,y,z$, respectively. Both sides have size 36, so $10\le x,y\le23$ and $0\le z\le13$.

Each type of point gets a three-bit mask indicating its assigned blocks. The program checks that whenever two points together hit all four sets, their masks share a block. The loads are

$$
(23+x+y+z,\ 26+x+y,\ 26+x+y).
$$

For this assignment a cap of 49 holds exactly when $x+y\le23$ and $x+y+z\le26$. This gives 50 of the 2,744 integer triples. When $x=y=10$, increasing $z$ from 6 to 7 takes the first load from 49 to 50. Other assignments may work where this one fails. This is a local calculation, with no assertion about the transversal number of a family satisfying the seven-edge condition.

## Attribution

Lidia López Sanz initiated and directed this project. OpenAI Codex (GPT-6) developed the mathematical argument, experiments, code and text. Separate GPT-6 contexts attempted to refute the set-theoretic proof, reconstructed the arithmetic and audited the Lean translation. No independent human review is claimed. The paper explains its use of [Crick's grouped rounding](https://doi.org/10.5281/zenodo.25719385), [Osorio Oviedo's assignment](https://github.com/osvo/erdos-644-three-blocks/tree/main/offsets) and earlier work.
