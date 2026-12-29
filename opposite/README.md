# Opposite requests and three intersecting edges

**Partial result for [Erdős problem 644](https://www.erdosproblems.com/644), 29 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact check of Section 4](check.py) · [Research record](../RESEARCH.md)

For a family of $k$-sets in which any seven members can be hit by two points, write $\tau$ for its transversal number. Measure sizes in units of $k/6$. Fix $0<\delta\le1/6$.

For all sufficiently large $k$, if $\tau/k\ge5/6-\eta$ for a sufficiently small $\eta>0$ depending only on $\delta$, **every** pair $B,E$ with $p=|B\cap E|$ in $[2+\delta,7/3-\delta]$ admits a third edge $R$ disjoint from $B\cap E$ with

$$
\max(|B\cap R|,|E\cap R|)\le8/3-\delta/40,\qquad
\min(|B\cap R|,|E\cap R|)\le p-1/3-\delta/40.
$$

The result gives a strict improvement over the leading coefficient $5/6$ when some pair in that interval lacks this extension. The proof gives no explicit $\eta$.

## How to read the proof

Suppose a pair has no such extension. Each request specifies points that a new edge must avoid. A request using fewer than $\tau$ points always has a reply. The triple tests force replies to fill prescribed subsets on both sides of the pair, up to a vanishing fraction. A common request covering both complements then bounds the change outside the pair between replies to nearby targets.

A second type of request yields two disjoint possible ranges for an intersection. The four-edge cover in Section 4 rules out the smaller range at one end. The gap is wider than the largest possible change at each step. After exchanging the order of the requests, the outside parts must in fact agree in the limit. The resulting three intersections have sum greater than 8, contradicting the first triple test.

## Reproduction

In this directory run the following command using Python 3.10 or later with only its standard library.

~~~sh
python -IB -S check.py
~~~

The script checks all 24 combinations of options for pairs hitting the four edges, reconstructs the price rays from the menus, and verifies all ten affine cost bounds by exact arithmetic. Positive slack follows by checking the vertices of the parameter triangle, with strict slack at its vertex with positive $\delta$. The limit and interpolation arguments are mathematical arguments in the paper. No numerical search is a premise.

The PDF was built with Tectonic from the single source file.

~~~sh
tectonic paper.tex
~~~
