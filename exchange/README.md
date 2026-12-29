# Separating the largest intersection from one third

[Five-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Local checks](check.py)

Assume every seven members of a family of $k$-sets admit a transversal of at most two points. For some absolute $\eta,\delta>0$ and all sufficiently large $k$, if $\tau\ge (5/6-\eta)k$, every triple with empty common intersection contains two members sharing more than $(1/3+\delta)k$ points. No constant is computed here.

## How to read the proof

The two inputs (S) and (M) are [proved for the same limit convention](../opposite/paper.pdf#page=2). In units of $k/6$ the case to exclude has intersections $(2,2,z)$ with $z\le1$. The argument forces $z=1$. An exchange leaves one large trace almost unchanged and moves the small intersection into the other member's private part. Lemma 3 proves that the exterior part is preserved up to vanishing mass. Two exchanges move in different directions and create a forbidden $(2,2,2)$ triple.

Exact avoidance matters. The reply $F$ of Lemma 3 can contain points of $Z$ and $U$ even though both contacts have limiting size zero. The next request includes those points. Their partners still have to be allocated in the last two blocks. The last lemma also treats profiles with unequal large intersections.

## Reproduce the checks

Run in this directory with Python 3.10 or later. No third-party packages are needed.

~~~text
python -IB -S -X utf8 check.py
~~~

Expected output

~~~text
Mask combinations checked 57
Admissible five-edge columns 20 pair types 4
Strict load or size comparisons 30 and one infeasible case
~~~

The script checks mask intersections, enumerates the possible five-edge memberships under the exact exclusions and verifies implications of strict linear inequalities by integer Fourier–Motzkin elimination. The mathematical argument supplies the hypotheses, the choices of sets, the limits and the final contradiction. To rebuild the PDF, run `tectonic paper.tex` in this directory.
