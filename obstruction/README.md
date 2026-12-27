# Two residual families at an eight-edge obstruction

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py)

Theorem 1 is a result for a family satisfying the seven-edge condition that contains **eight prescribed edges**. It applies to rank at most $7a$ and arbitrary extra vertices. Its coefficient in units of $k=7a$ is $68/91$. The general upper bound for $P_7$ is in the [second note](../supplement/paper.pdf). The eight prescribed edges do not themselves have a two-point cover.

The [original example](https://erdosproblems.ai/wiki/research/erdos_644/six_row_exchanges) gives the two residual families used here and the earlier estimate. The new comparison with a second chosen edge gives a strict improvement for every $a$ before rounding. Lemma 2 allows both repetitions among the weighted sets and overlap between the deleted sets. Corollary 3 only uses a few cardinality conditions.

From this directory, run the following with Python 3.10 or later. No third-party packages are needed.

~~~sh
python -IB check.py
~~~

The script checks the 105 unordered pairs with repetition of 14 labels, the deletion witnesses, the two compulsory subsets and the incidence table. It also recombines the affine inequalities symbolically, checks the 16 possible memberships in four sets, stress-tests the level counts and tests 256 members of the equality family. The finite computations are diagnostics. The proof is in the paper.

The PDF can be rebuilt with `tectonic paper.tex`.

## Formal proof of Theorem 1

[Obstruction.lean](Obstruction.lean) proves `Erdos644.Obstruction.Frame.obstruction`. Its conclusion is that some finite set of at most $\lfloor (68a+6)/13\rfloor$ points hits every edge. The family can be infinite. A frame labels the points in a finite domain by the thirteen part names. Use the union of the parts as the domain. Points outside it may be labelled arbitrarily. `Present` supplies the eight edges as unions of these parts and `Sizes` only fixes the sizes of $A_1,A_2,B_1,B_2,B_3$. Thus the theorem also handles other sizes for the remaining parts, subject to the same rank bound. Classical decidable equality suffices for the vertex type.

The proof derives the mandatory hits, residual pair inequalities, the two replies avoiding their respective queries and overlap count in Lean. In the last step `Avoids` is discharged by contradiction. This file covers the main theorem of this paper. It does not formalize Lemma 2, its equality example, Corollary 3 or the unrestricted theorem in the other papers.

Use Lean 4.37.1 and [Mathlib at this revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). In a trusted checkout of that revision with matching compiled dependencies, run the following from the Mathlib root. Set the path to the downloaded file on your machine.

~~~sh
lake env lean -j1 /path/to/obstruction/Obstruction.lean
~~~

The last line of the proof asks Lean for the axioms of the result. The expected list contains only `propext`, `Classical.choice` and `Quot.sound`. The construction of the transversal is existential. The Lean source was written by OpenAI Codex (GPT-6) and checked in a separate GPT-6 context against the paper.
