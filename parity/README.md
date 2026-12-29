# An exact transversal bound for layers defined by parity equations

[Eight-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Arithmetic and local tests](check.py) · [Full examples](examples.py)

Assign binary vector labels to the points. Include **all** $k$-sets whose sum of labels is a specified vector. Equivalently, impose an arbitrary fixed system of parity equations on the incidence vector, in addition to the size condition. No restriction is placed on the number of equations or the number of distinct labels.

For $k\ge2048$, maximizing the transversal number over all such families with the seven-edge property and all ground set sizes $n\le11k/6$ gives exactly

$$
 \left\lfloor\frac{3k+5}{4}\right\rfloor.
$$

At $k=2048$ this maximum is 1537. The upper bound applies at each admissible ground set size. The examples attaining the maximum need only one such size per $k$. The paper leaves the unrestricted Erdős question open.

## Why the hypotheses matter

The first three members have a prescribed joint distribution on the points. The proof reserves three disjoint affine bases and then makes choices in reverse reservation order. It needs membership to follow from the size and label sum alone. If some admissible members have been deleted, even a correct sum need not give an available member.

The [erdos644 project](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex) discusses special cases in Theorem 9′ and in the reports B1, S0 and S1. The proof here uses switches of disjoint pairs, related to its Theorem D, and includes the required packing and switching arguments. The example for $4\mid k$ uses [Fon-Der-Flaass, Kostochka and Woodall, Theorem 1](https://doi.org/10.1016/S0012-365X(99)00114-4).

## Reproduction

From this directory, using Python 3.10 or later with only the standard library, run

~~~sh
python -IB -S -X utf8 check.py
python -IB -S -X utf8 examples.py
~~~

The first file checks the integer entropy comparisons, 7,259 binomial identities, the four affine corner inequalities, all 81 pairs of maximal supports, 113,285 parameter choices including 14,199 changes to the fourth request, and the 16 local pair exchanges. It also checks 5,829 reservations in dimensions at most three by enumerating the attainable sums with seeded additional labels.

The second file constructs 16 full instances with $2048\le k\le2055$ and $n=\lfloor11k/6\rfloor$. Each uses 10 internal and 25 exterior parity coordinates. Even after discarding all exterior points, any pool of $k+r$ points retains enough internal points to carry ten disjoint independent switches. The script verifies this by bounding the number of labels in any affine hyperplane, even after removing twenty points. Thus these families have large transversal number and are supposed to **fail** the seven-edge property. The code constructs the seven distinct members, checks all seven sizes and sums, and tests every pair of occurring incidence patterns for a cover. These instances have low enough dimension to put each reservation in a single bin. The paper treats the general case.

The finite checks are independent of the mathematical proof. To rebuild the PDF, run

~~~sh
tectonic paper.tex
~~~
