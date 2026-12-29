# An unavoidable triple at the five-sixths bound

**Partial result for [Erdős problem 644](https://www.erdosproblems.com/644), 29 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py) · [Triple tests used in the proof](../opposite/paper.pdf) · [Research record](../RESEARCH.md)

Consider $k$-uniform families in which every seven members can be hit by two points. Suppose $k$ grows and the transversal number divided by $k$ tends to $5/6$. A good triple consists of three members with **empty common intersection**.

Write $x\ge y\ge z$ for the three sizes of the pairwise intersections of a good triple, measured in units of $k/6$. Write $p_*$ for the minimum possible largest size. The paper proves that good triples exist for large $k$ and we can choose one with

$$
x=p_*+o(1),\qquad y\ge2-o(1),\qquad 2x+y\le7+o(1),\qquad z\le x+y-3+o(1).
$$

Thus in ordinary point counts the largest intersection is at most $(5/12+o(1))k$, the second is at least $(1/3-o(1))k$ and the smallest is at most $(5/18+o(1))k$. The union has at least $(35/18-o(1))k$ points. The statement has no hypothesis on the number of vertices. The [earlier bound](../sixth/paper.pdf) still gives the general coefficient $5/6$.

## Proof structure

1. Use limiting compact sets of profiles so that optimization over triples survives all further choices. A cut on a pair gives a gap in its possible sizes.
2. Exclude a limiting minimum of at least $8/3$. The endpoint cases require different arguments. At $10/3$, equality forces both smaller intersections to equal $1/3$. Two requests in opposite orders then give a pair in the gap.
3. Apply [Lemma 2 of the preceding note](../opposite/paper.pdf). A possible exception has all three intersections equal to $7/3$. Replies to neighboring requests are forced to agree outside two fixed edges, violating the upper bound on the sum of the three intersections.

## Reproduction

Use Python 3.10 or later with only its standard library.

~~~sh
python -IB -S check.py
~~~

The script verifies 51 affine implications by exact Fourier–Motzkin elimination with explicit strict inequalities, including checks that the hypotheses of each test are feasible. It also checks 12, 6, 9, 3 and 4 pairs of options for the five cover assignments. In Section 4, $O_W$ denotes the part of $W$ outside the two fixed edges, just as for $O_R$. The choices of requests, Hausdorff limit and propagation argument are proved in the text. The script checks selected steps and is independent of the certificates in the main note.

To build the PDF, run the following command here.

~~~sh
tectonic paper.tex
~~~
