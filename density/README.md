# Dense blocks in the seven-edge transversal problem

[Five-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](check.py) · [Research record](../RESEARCH.md)

For a family of $k$-sets with the seven-edge property, let $\delta$ be the proportion of the $k$-subsets of a block of $w$ points that occur as members. For $\delta>0$ the **whole** family satisfies

$$
 \tau \le 1+k/2+\max(2k-w,0)+4\big(k^2\log(8/\delta)\big)^{1/3}.
$$

At $w=\lceil 7k/4\rceil$ any positive constant density suffices for the sharp leading upper coefficient $3/4$. The complete family on $w-1$ of those points has density $(w-k)/w$ and transversal number $w-k$. Even a density of $\exp(-\sqrt{k})$ suffices for the asymptotic upper bound. The unrestricted problem is still open here.

## How to read the proof

1. A witness is a set containing some member. Four witnesses and a fifth member determine the remaining two exclusions in a Fano configuration.
2. Lemma 4 uses a family of complementary pairs of witnesses. Keep the four traces on the fifth member exact. Elsewhere only additions to the proposed patterns consume the exclusion budget. Choose a first trace of maximum fibre density before estimating the distance to the second.
3. Theorem 2 supplies the pairs by a small amount of random noise applied to the complement of a fair subset. The proof includes the needed special case of the [two-function inequality](https://arxiv.org/abs/math/0410560).
4. Theorem 1 follows by taking a link on the block and using half of its remaining points on average.

## Reproduction

From this directory with Python 3.10 or later, run

~~~sh
python -IB -S -X utf8 check.py
~~~

The script uses integers only. It tests the 4,096 pairs of line-free masks and 393,216 instances of the reverse inequality on the three-dimensional cube. It then constructs the four witnesses and both last replies for all 4,215 nonempty complement-closed families with a marked subset of coordinates in dimensions zero through four, and runs 480 additional tests with a fixed seed in dimensions five through ten. Each test checks the final absence of a two-point cover by direct enumeration. These are local tests of the construction with synthetic masks. The paper needs no computation.

Logarithm lower bounds use the first eleven terms of $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ for $z=(x-1)/(x+1)$ after reducing the argument $x$ to $[1,2]$. Every term is rounded down on a grid of spacing $2^{-30}$. The final checks include a counterexample to an estimate in an earlier draft.

To rebuild the paper with Tectonic, run

~~~sh
tectonic paper.tex
~~~
