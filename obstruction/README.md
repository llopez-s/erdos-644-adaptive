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
