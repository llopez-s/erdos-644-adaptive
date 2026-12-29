# Pairs with a fixed union in the seven-edge problem

[Six-page note](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py)

Assume every seven members of a family of $k$-sets on $n$ points can be met by two points. Put $b_0=\lfloor(3k+5)/4\rfloor$. For some absolute $\eta>0$ and all sufficiently large $k$, if $n\le k+b_0+\eta k$ then

$$
 \tau\le\max\{b_0,\lceil(n+2k)/5\rceil\}.
$$

The main information is about possible answers to random requests. Fix $b_0\le b<\tau$ and put $r=n-k-b\le\eta k$. Choose a uniform member $A$, then a uniform $b$-subset $S$ of $A$. With probability at least $1-\exp(-ck)$, **every** $B$ missing $S$ leaves more than $(r+4b-3k)/2$ points outside $A\cup B$. Theorem 1 gives two further restrictions on this exterior. A family with a larger transversal number than the conjectured leading term has not been ruled out.

## What to verify

1. The input from the literature is the supersaturation form of the [Frankl–Rödl theorem, restated by Keevash and Long as Theorem 1.1](https://people.maths.ox.ac.uk/keevash/papers/fvvi-journal.pdf#page=1). Both applications are on middle layers with both endpoints at distance at least one sixteenth of the dimension. The second density requirement determines how small to take the first output loss.
2. The partition on page 3 gives four original members. The last three choices must have a common point in the exterior for each triple. This point may depend on the triple.
3. Every ordered pair in a fixed section gives the same number of possible requests. Projecting the set of exceptional triples onto the first two entries can only decrease its size. The loss is at most the square of a binomial coefficient, absorbed by the exponential estimate for sufficiently small $\eta$.

## Reproduce the local checks

Run in this directory with Python 3.10 or later and standard-library modules only.

~~~text
python -IB -S -X utf8 check.py
~~~

Expected counts from the verification run

~~~text
Line-free masks and ordered pairs: 64 4096
Integer parameter cases and preliminary bounds: 428201 955
Oriented quadruples, full and punctured: 1013760 486192
Sampling checks, with and without coverage: 101 51
~~~

The script tests rounding, the four-member construction, and the counting argument using full layers and reproducible samples from subfamilies. The finite sampling check uses a proxy density threshold of two thirds. It does not estimate $c$ or $\eta$ or prove the asymptotic result. To rebuild the PDF, run `tectonic paper.tex` in this directory.
