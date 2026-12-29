# A strict bound on the union of three edges

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py) · [Project](../README.md)

Assume $P_7$ and $\tau\ge (5/6-o(1))k$. Any triple of edges with empty common intersection has union of size at least $(5/3+1/858-o(1))k$. The gain over $5/3$ increases to $1/66$ if the three pairwise intersections each have size at most $(1/2+o(1))k$.

The proof uses the triple tests from [Opposite requests](../opposite/paper.pdf) and the restriction on the two largest intersections from [Moving the intersection](../moving/paper.pdf). Theorem 1 of the present paper also gives an intermediate bound depending on the largest intersection. Both questions of Erdős problem 644 remain open.

## Reproduce the local checks

From the repository root with Python 3.10 or later, run

```console
python -IB -S saturation/check.py
```

Expected output

```text
Pair cases 24 27 16
Fano colorings and allowed contacts 128 72
Linear identities 23
Linear implications 62
```

The standard-library checker enumerates local pairs for the three covers, verifies the Fano obstruction and tests the allowed contacts in each region. It compares coefficients in the capacity and counting formulas and uses exact Fourier–Motzkin elimination on the linear inequalities, including both signs of the deviations in Section 4. The argument for the existence and order of replies, the flow step, the subsequence arguments and the earlier results are in the papers. These checks cover selected parts of the proof.

To rebuild with Tectonic, run `tectonic paper.tex` inside `saturation/`.
