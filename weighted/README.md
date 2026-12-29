# A weighted bound for the two largest intersections

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact checks](check.py) · [Research record](../RESEARCH.md)

For [Erdős problem 644](https://erdosproblemaday.com/problem/644), suppose every seven members of a family of $k$-sets admit a transversal of at most two points, and the transversal number of the family is at least $(5/6-o(1))k$. In any triple with empty common intersection let $X_1$ and $X_2$ be the two largest pairwise intersection sizes, in decreasing order. Then

$$X_1\ge(7/18-o(1))k \quad\text{or}\quad 3X_1+4X_2\ge(5/2-o(1))k.$$

In particular $X_1\ge(5/14-o(1))k$. This makes the gap in [an earlier result](../exchange/paper.pdf) explicit. The largest intersection of a suitable triple is at most $(5/12+o(1))k$ by [the unavoidable triple bound](../threshold/paper.pdf). The interval left between the two bounds is nonempty. The paper does not settle either asymptotic question.

## Reproduction

Run `python -IB -S check.py` from this folder with Python 3.10 or later. No third-party packages are used. Build the paper with `tectonic paper.tex` with its TeX bundle available.

The script reads four assignment rows from the TeX, checks all options on every required pair (24, 29, 29 and 20), generates the ten price rays, and checks all 40 strict inequalities directly from the masks. It verifies another 32 linear implications from the proof. A failed implication would have a feasible system consisting of the premises and the negation of the conclusion. Fourier–Motzkin elimination uses integer coefficients and preserves open endpoints. The script checks that the domains it uses are nonempty. The letters R and E in the last checks mean the small positive parameter and the size of the overlap of the two private regions, respectively.

The checks cover the finite assignments and selected inequalities. The limiting argument, the geometric construction, the price reduction and the uses of [the triple tests](../opposite/paper.pdf), [the unequal case](../exchange/paper.pdf) and [the middle endpoint](../turning/paper.pdf) are mathematical arguments in the texts. A separate AI review examined those steps and recomputed the assignments. Human review remains welcome.

Project directed by Lidia López Sanz. Mathematical work and software by OpenAI Codex (GPT-6).
