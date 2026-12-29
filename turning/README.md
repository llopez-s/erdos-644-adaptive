# A larger intersection when the middle one approaches one third

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact checks](check.py) · [Research record](../RESEARCH.md)

This note concerns the seven-edge question in [Erdős problem 644](https://erdosproblemaday.com/problem/644). Assume that the normalized transversal number approaches $5/6$ and that every seven edges can be hit by two points. For a triple of edges with empty common intersection, sort the three pairwise intersection sizes. If the middle size is $(1/3+o(1))k$, then the largest is at least $(7/18-o(1))k$. The existence of such families and the proposed unrestricted constant $3/4$ remain open.

## Reproduction

Run `python -IB -S check.py` from this folder. This uses only the Python standard library. The checker reads the three assignment rows from the TeX source. It checks all options on every pair of columns whose labels include all four edges. The counts are 24, 29 and 20. It constructs the ten price rays and computes the charges directly from those options.

For each charge the coefficients of the five trace variables are nonnegative. Assignment I uses $a<2-p-f$, $b\le 1+u$, $t\le 2-p$, $c\le 3-u$ and $0\le f<2-2p$. For II and III the program sets $a,t,f$ to their upper bounds and allows $b=2+2p-c$. It uses the two endpoints of the relevant interval for $c$. The remaining bounds are affine in $p,\rho,u$. The code checks both $u=0$ and $u=p$ at the three vertices of the closed triangle $p,\rho\ge 0$, $p+\rho\le 1/3$. Interpolation gives the inequalities in the interior. To check strictness the program requires a negative value at a vertex with positive weight or a strict gain from the substitution for $a$ in I. The total is 360 vertex evaluations.

The checker covers these finite tests. The limiting construction, exchange lemma and the separation argument are in the paper. They use the [earlier gap](../exchange/paper.pdf) and the [triple tests](../opposite/paper.pdf). To typeset the note, run `tectonic paper.tex` with its TeX bundle available.

Project directed by Lidia López Sanz. Mathematical work and software by OpenAI Codex (GPT-6). Independent AI checks do not constitute human peer review.
