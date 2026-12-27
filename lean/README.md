# Lean verification of the numerical step

[Statement](Statement.lean) · [Final theorems](Infeasible.lean) · [Paper](../supplement/paper.pdf) · [Short Python check](../supplement/verify.py)

The [second note](../supplement/paper.pdf) reduces a hypothetical counterexample to its upper bound to a set of real inequalities. This directory verifies the contradiction for those inequalities in Lean 4.

```lean
theorem noCounterprofile (p : Profile) : ¬ Requirements p
```

The theorem quantifies over the 34 real coordinates in the paper. [Statement.lean](Statement.lean) imports only the basic real number library. It has no reference to a solver, a certificate or a satisfiability test. Its functions `m` with numerical suffixes are explicit minima. Its functions `aux` are disjunctions. The field numbers of `Requirements` are the original clause numbers, so there are gaps where the auxiliary definitions entered the clause list.

| Fields in `Requirements` | Corresponding part of the proof |
| --- | --- |
| 2–6 | Initial triple |
| 10–23, 24–47, 51–63 | Replies G, I, F, including the small-trace and joint tests where used |
| 64–75 | Overlap variable and restrictions on G and F |
| 89–232 | Comparison GI |
| 243–385 | Comparison IG |
| 402–544 | Comparison IF |

**Scope.** The combinatorial deductions leading to these conditions still require review in the paper. In particular, Lean does not prove that a hypergraph yields such a profile. Neither of the two asymptotic questions in Erdős problem 644 is resolved by this check.

## Reproduce

Use Python 3.12 and Lean 4.37.1. The proof uses [Mathlib at this revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Use a trusted checkout of that revision with its compiled library and dependencies. The build script checks the Git revision when Git and the repository metadata are present. It assumes that the compiled library matches the checkout. For a fresh checkout, run `lake exe cache get` in the Mathlib directory first.

From the directory containing this file, run

```sh
python -B build.py --check-source
python -B audit.py
python -B -m unittest -v test_audit
python -B build.py --mathlib /path/to/mathlib4 --lean /path/to/lean
```

The first three commands use only Python's standard library. The final command includes the first and then checks all nine modules using one Lean worker in a new temporary directory. The compiled proof takes longer to check than the integer certificate. The script checks that the two final axiom reports use only ordinary Lean foundations (`propext`, `Classical.choice`, `Quot.sound`, or subsets). There is no `sorry`, custom axiom or `native_decide` in the proof.

## How the check works

1. [AffineCore.lean](AffineCore.lean) implements sparse sums of integer rows. Column zero stands for the constant one. A positive literal means the row evaluates to a nonnegative real. A negative literal means its value is strictly negative. We multiply by the weight on the certificate line, reversing the multiplier's sign for negative literals. A term with field `pred` has magnitude `pred + 1`.
2. [RealBridge.lean](RealBridge.lean) proves that a sum containing at least one strict summand cannot vanish under these assumptions. If the certificate gives a negative constant, the proof includes the true strict inequality $-1<0$ with multiplier equal in magnitude to that constant. The sum then cancels exactly.
3. [Atoms.lean](Atoms.lean) defines the 604 arithmetic tests and 27 disjunctions. [Clauses.lean](Clauses.lean) derives the 544 input clauses. [Arithmetic.lean](Arithmetic.lean) gives 841 proofs. In each, definitional equality checks the vanishing sum and the presence of a strict term. [Propagation.lean](Propagation.lean) derives the 336 further clauses by ordinary proof terms, ending with the empty clause.
4. [Transfer.lean](Transfer.lean) constructs the 91 coordinates from the 34 inputs. It proves the equivalences between the tests and the displayed inequalities, verifies the constraints for the minima and derives the input conditions. [Infeasible.lean](Infeasible.lean) specializes the abstract calculation to the real numbers and proves both contradiction theorems.

[generate_lean.py](generate_lean.py) reads the [published Python system](../supplement/conditions.py) and [certificate](../supplement/certificate.txt). [statement.py](statement.py) records the unnormalized inequalities and the definitions of the auxiliary quantities. These scripts emit ordinary Lean declarations. The Lean files are included so that the mathematical statements and proof terms can be checked independently of the Python programs.

## Independent transcription check

A separate GPT-6 context wrote [audit.py](audit.py). The script compares a direct transcription of the mathematical requirements with the 179 fields of the Lean statement by normalizing rational expressions and absolute values. It decodes the Lean clauses, verifies the positive scale factors and replays the certificate. Only then does it import the Python system for comparison. It assumes the supplied text format and does not replace checking the paper or compiling the Lean files. [test_audit.py](test_audit.py) injects 14 errors in memory and tests the axiom parser on 14 simulated reports.

OpenAI Codex (GPT-6) wrote the proof and code under the direction of Lidia López Sanz.
