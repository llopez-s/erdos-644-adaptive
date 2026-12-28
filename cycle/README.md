# Balancing exterior intersections on a cycle

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact finite checks](check.py) · [Earlier core estimate](../cores/README.md) · [Main bound](../sixth/paper.pdf)

Let a finite family have transversal number $t$, and suppose every subfamily of at most seven edges has a transversal of at most two points. Assume an edge $A$ of size $a$ is contained in a set of $a+t-1$ vertices and every edge contains at most $d\le a/4$ points outside that set. Then

$$
t\le 3a/4+2d/3+O(\sqrt{d+1}).
$$

For comparison, the [path estimate of F. Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/master/addenda/path.pdf) has coefficient $3/4$ on $d$ in this setting. With $a=120000$ and $d=12000$ its divisible case gives 99000. The cycle estimate gives 98077. For small $d$ the path estimate can be better.

## Bounded error for large exterior sets

The [addendum](bounded/paper.pdf) improves the error in the displayed bound to an absolute constant. For $2d\ge10^{26}$ one may use $t\le3a/4+2d/3+5$. The [proof and checks](bounded/README.md) include a sufficient threshold. The finite formula below still applies for every admissible $d$.

## Exact form

Theorem 1 allows $c$ additional vertices in the core. It also permits a separate exterior set $Z$ whose points do not count against $d$. For every subset of $Z$ of size at most twice the maximum edge size, assume all edges meeting that subset can be hit by $s$ points. Take $s=0$ if $Z$ is empty.

Put $m=4\lceil a/4\rceil$ and require $4d\le m$. Take $b_0=0$ and $b_d=\sqrt{2d+6}$ for positive $d$. For $r=s+\lfloor 4d/3+b_d\rfloor$ the conclusion is

$$
t\le\max\left\{m/2+r,\left\lceil 3m/4+c/2+r/2\right\rceil\right\}.
$$

The choice of two partitions balances the costs of two final queries. Lemma 2 works even when the replies depend arbitrarily on their respective partitions. For any two maps $F,G$ from the sign cube of dimension $N$ to the Euclidean unit ball, there are signs $x,y$ with

$$
\left|\langle x,y\rangle+\frac N3\langle F(x),G(y)\rangle\right|\le\sqrt{N+6}.
$$

The proof weights pairs of sign vectors and applies Parseval to tensor powers at each fixed exponent. Finding appropriate cores in arbitrary families remains open.

## Reproduction

Run **python -IB -S -X utf8 check.py** in this directory with standard Python 3.12. Run **tectonic paper.tex** to build the paper.

The script checks all 16 exterior patterns and all pairs of anchor labels. It verifies polynomial identities and moment inequalities on 322 pairs of maps, including every pair of scalar sign functions in dimensions one and two and seeded vector examples through dimension five. It also checks 70,812 allocations, the example and the integer rounding of the query costs. These finite checks complement the proof.

Lidia López Sanz initiated and directed this project. OpenAI Codex (GPT-6) developed the mathematics, software and text. Two separate GPT-6 contexts reviewed the proof. One proposed the refinement to $N+6$ during review. External mathematical review is pending.
