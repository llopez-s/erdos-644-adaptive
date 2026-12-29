# Synchronizing two witnesses on a random set

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py) · [Project](../README.md)

If a block of $w\ge k$ points contains a positive fraction $\delta$ of its possible $k$-sets as edges of a $P_7$ family, the [coupling argument](paper.pdf) gives

$$
 \tau\le \lceil k/2\rceil+(2k-w)_+ +4\sqrt{k\log(4/\delta)} .
$$

In particular, for $w\ge7k/4$ this gives the conjectured leading upper bound whenever $\log(1/\delta)=o(k)$. This improves the [cube-root error](../density/paper.pdf). Theorem 2 gives a different estimate on a Boolean cube, with a sharp leading error constant in the regime of Corollary 3.

Theorem 5 proves a limitation. Without $P_7$, on $2k$ points there are families with $\tau=(5/6-o(1))k$ satisfying **all** the numerical inequalities in Theorems 1 and 2 simultaneously. Thus using only these inequalities and the ability to avoid all sets of size below $\tau$ cannot lower the unrestricted leading coefficient. The example violates $P_7$. Both general questions in Erdős 644 remain open here.

## Reproduction

Run from the root with Python 3.10 or later. No third-party packages are needed.

```console
python -IB -S resampling/check.py
```

The exact portion should report

```text
Fano colorings, group pairs and capacities 128 64 176850
Nonempty upsets, synchronizations and noise inequalities 7773 611994 38637
Bit couplings and reflected transitions 22878 915849
Covering parameter checks 76853
```

The script verifies the Fano incidence conditions and capacity arithmetic for $k\le100$. It enumerates all nonempty increasing families on one through five coordinates. Joint success is counted at every agreement set and compared with each one-coordinate enlargement. The noise inequality for $p=k/m$ is checked with integers by raising both sides to the power $k$. The next tests cover both bit couplings for common denominators up to 31 and the reflected walk on a grid. The last exact checks use a relaxation of the parameter range of Theorem 5 on five small grids to test the moment and radical calculations.

The final output is an **illustration in floating point**. It computes the binomial tail in Corollary 3 by taking the logarithm of its first term and summing successive terms relative to the first. For $k=h^3$ from $h=8$ to $512$ in powers of two the observed ratios rise from about 1.3593 to 1.7140. The limit $\sqrt3$ follows from the entropy expansion in the paper. Neither the limit nor the random construction relies on a simulation.

To rebuild with Tectonic, run `tectonic paper.tex` in `resampling/`.
