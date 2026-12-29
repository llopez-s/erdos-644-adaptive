# Retaining both replies on a small set

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py) · [Project](../README.md)

Theorem 1 concerns $P_7$ on ground sets of size $n$ near $7k/4$. The new coefficient $3/(61-18\sqrt{7/11})$ on the excess improves the earlier $1/(9+4\sqrt2)$. It does not lower the unrestricted upper coefficient of $5/6$.

The proof uses the covering triples and common test from [Simultaneous traces](../outer/paper.pdf), together with the preceding [triple estimates](../triples/paper.pdf) and the [bounded case](../testing/paper.pdf).

## Reproduce the local checks

From the repository root with Python 3.10 or later, run

```console
python -IB -S feedback/check.py
```

Expected output

```text
Point patterns 58
Union count regressions 157464
Measured region identities 16
Linear implications 4
Coefficient checked
```

The standard-library checker enumerates local Fano memberships after the reassignment, checks table sizes for holes both inside and outside the exceptional set, checks region identities, uses integer Fourier–Motzkin elimination on the linear bounds and verifies the crossing and coefficient in a quadratic field. It includes a capacity check on representatives of the parity cases. The paper gives the general capacity formulas. The checker does not formalize the density inputs, the order of the requests, the Ramsey extraction or the Cauchy–Schwarz argument.

To rebuild with Tectonic, run `tectonic paper.tex` inside `feedback/`.

Two details of the counting argument can be useful when reading the proof. In Section 3, the set union $(D\cap Q)\cup(P_D\cap H)$ lies in $D\cap(Q\cup H)$. In Section 7 the loss from an earlier $D_i$ to the union of two later sets equals $w$ by inclusion–exclusion. Each single measure is the same, all pair intersections have the same measure, and the same triple intersection occurs whichever of the three sets is taken first.
