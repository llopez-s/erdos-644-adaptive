# Four balanced requests and two large intersections

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py) · [Project](../README.md)

Suppose $P_7$ holds and $\tau\ge(5/6-o(1))k$. For any three edges with empty common intersection let $X_1\ge X_2\ge X_3$ be their pairwise intersection sizes. The [balanced requests argument](paper.pdf) gives

$$
 X_1\ge (29/80-o(1))k,\qquad
 X_1\ge (4/9-o(1))k\quad\text{or}\quad X_1+X_2\ge(29/40-o(1))k.
$$

The proof uses the three-block flow from [A strict bound on the union of three edges](../saturation/paper.pdf). Section 2 varies the allowances in two regions and controls just two of four replies outside the union. At a middle intersection of size $(1/3+o(1))k$, where the first double can have no slack, the argument switches which intersection plays that role. The proof uses the assignments from [Moving the intersection](../moving/paper.pdf) and [A weighted bound](../weighted/paper.pdf) over the ranges given in Section 3. Both general questions in Erdős problem 644 remain open.

## Reproduce the local checks

From the repository root with Python 3.10 or later, run

```console
python -IB -S halves/check.py
```

Expected output

```text
Fano colorings and contacts 128 64
Pair cases 29 24 20 22
Strict prices 68
Linear implications 97
```

The standard-library checker reads rows II, V and III from the manuscript. It adds row IV from the earlier paper, checks all options for transversal pairs and computes ten price tests per assignment in the relevant cases. It separately checks the eight strict bounds still needed when the last use of V leaves two possible failures. In particular price 100 is strict because Section 7 has already proved $e<3-q$. The linear checks use exact Fourier–Motzkin elimination with strict endpoints and verify feasibility of each stated test domain. They include the shifted flow bounds, both branches of the exterior prescription and the last two alternatives in Section 8. The construction of the limiting edges, the order of quantifiers and earlier results are proved in the texts. The checks are local and do not constitute a formal proof.

To rebuild with Tectonic, run `tectonic paper.tex` inside `halves/`.
