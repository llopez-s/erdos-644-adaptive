# Bounded error in the cycle estimate

[Addendum](paper.pdf) · [LaTeX](paper.tex) · [Diagnostics](check.py) · [Cycle estimate](../paper.pdf)

In the anchored setting with no exceptional points, the additive error in the [cycle bound](../README.md) can be bounded independently of $d$. For a finite family with the seven-edge property and transversal number $t$, suppose a set of $a+t-1$ vertices contains an edge of size $a$ and each edge has at most $d\le a/4$ vertices outside this set. Then

$$
t\le 3a/4+2d/3+O(1).
$$

For $2d\ge 10^{26}$ the additive term can be taken to be 5. This sufficient threshold is deliberately conservative. Use the original finite formula for smaller examples. The existence of such a core in arbitrary families remains unresolved.

## The sign lemma

For any two maps $F,G$ from the sign cube of dimension $N$ to the Euclidean unit ball, there are signs $x,y$ with

$$
\left|\langle x,y\rangle+\frac N3\langle F(x),G(y)\rangle\right|<6
$$

for all $N\ge10^{26}$. A Fourier integral localizes the positive weight from the cycle paper. Uniformity on a complex disc controls the sum after replacing the parameter by an inner product that depends on both inputs. Section 4 supplies an explicit threshold.

## Reproduction

Run **python -IB -S -X utf8 check.py** in this directory with standard Python 3.12. To build the addendum run **tectonic paper.tex**.

The parameter inequalities, selected estimates at the cutoff and integer capacity checks use rational or integer arithmetic. The Fourier expansion checks and the samples of the limit use floating point quadrature. They illustrate the argument and cannot certify a uniform limit. The written proof is independent of these diagnostics.

Lidia López Sanz initiated and directed this project. OpenAI Codex (GPT-6) developed the mathematical argument, software and text. Separate GPT-6 contexts challenged the proof and contributed the bound on the second factor and the treatment of the remaining anchor points. External mathematical review is pending.
