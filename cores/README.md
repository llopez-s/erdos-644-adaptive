# Three initial edges and an almost-core bound

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Finite checks](check.py) · [Main bound](../sixth/paper.pdf)

This is a conditional estimate for [Erdős Problem 644](https://erdosproblemaday.com/problem/644). Suppose that a finite family of rank at most $k$ has property $P_7$ and transversal number $t$. Partition the vertices into $U,R,Z$. Write $n=|U|$, suppose each edge contains at most $d$ points of $R$, and let $s$ bound the cost of hitting all edges that meet any prescribed set of at most $2k$ points of $Z$. When $Z$ is empty use $s=0$.

For an edge $A$ contained in $U$, let $a=|A|$. If $n=a+t-1+c$ with $c\ge0$, then

$$
4t\le 3a+2c+4d+6s+5.
$$

The leading cost for uncontrolled exterior vertices in the resulting bound on $t$ falls from $3d$ in the [earlier anchored estimate](https://erdosproblems.ai/wiki/research/erdos_644/almost_cores) to $d$. For exterior points in $Z$ of maximum degree $D$, the [moment argument](https://erdosproblems.ai/wiki/research/erdos_644/incidence_moment_rounding) gives $s=o(k)$ when $\log(\max(1,D))=o(k)$. See Theorem 1 for the more general form allowing a first edge that meets the exterior.

For instance, take $a=k=1200$, $c=0$, $d=12$ and $Z$ empty. The corollary gives $t\le913$, compared to 936 from the earlier estimate and 1001 from the general $5/6$ bound. This comparison concerns upper bounds, without asserting an example attaining any of them.

## Comparison with other anchored estimates

For a core containing the anchor edge and $Z$ empty, the [path argument of F. Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/master/addenda/path.pdf) gives coefficient $3/4$ on $d$ when $d\le a$. Our [cycle argument](../cycle/paper.pdf) gives $2/3$ on $d$ with a square-root error when $d\le a/4$. The [exact formula](../cycle/README.md) includes rounding. The examples above compare the elementary estimate on this page with its two stated baselines.

## Checking the argument

The proof is self-contained and does not require software. To repeat the diagnostics, run the following in this directory with Python 3.12 and its standard library.

~~~
python -IB -S check.py
~~~

The script checks 1,306,365 small allocations and 1,562,500 rounding cases for the corollary. It also checks all 2,080 unordered pairs with repetition of the 64 possible incidence signatures in an enlarged model, 274,625 triples of colour class sizes, and the coefficient identities for the three moments. These finite checks complement the proof. To build the paper, run **tectonic paper.tex**.

An earlier draft excluded points from the third edge in replies 2 and 3. That pair misses the label 14. The paper uses replies 2 and 4 for this exclusion. The triangular choice of larger halves still uses the labels 12, 13 and 23. The code checks the distinction.

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed the proof, code and text. Two separate GPT-6 contexts reviewed the argument. Human review remains pending. In general we do not know how to find a core with sufficiently small $c,d,s$ to obtain the proposed asymptotic.
