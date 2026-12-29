# Small transversals for seven and eight edges

**Partial result on [Erdős Problem 644](https://www.erdosproblems.com/644) · 29 December 2026**

[Main result (PDF)](sixth/paper.pdf) · [Verification guide](sixth/README.md) · [Numerical statement in Lean](sixth/Statement.lean) · [Eight local edges](eight/paper.pdf) · [Eight prescribed edges](obstruction/paper.pdf) · [Almost cores](cores/paper.pdf) · [Ordered chains](chains/paper.pdf) · [First paper](paper.pdf) · [Seven-tenths occupancy](seven-tenths/paper.pdf) · [Shattered traces](shattering/paper.pdf) · [Opposite requests](opposite/paper.pdf) · [An unavoidable triple](threshold/paper.pdf) · [Projected traces](projection/paper.pdf) · [Fractional transversals](fractional/paper.pdf) · [Reallocating queries](reallocation/paper.pdf) · [Six exact lines](six-lines/paper.pdf) · [Dense blocks](density/paper.pdf) · [Parity layers](parity/paper.pdf) · [Pairs with a fixed union](sections/paper.pdf) · [A gap above one third](exchange/paper.pdf) · [Repeated coverage](iteration/paper.pdf) · [Covering triples](triples/paper.pdf) · [Simultaneous traces](outer/paper.pdf) · [Tests at bounded excess](testing/paper.pdf) · [Changing one trace](turning/paper.pdf) · [Two largest intersections](weighted/paper.pdf) · [Moving the intersection](moving/paper.pdf) · [Retaining both replies](feedback/paper.pdf) · [Three-edge unions](saturation/paper.pdf) · [Balanced requests](halves/paper.pdf) · [Density via coupling](resampling/paper.pdf) · [Random covers](patterns/paper.md) · [Research notes](RESEARCH.md) · [Problem tracker](https://erdosproblemaday.com/problem/644)

Suppose every subfamily of at most seven edges in a $k$-uniform hypergraph has a transversal of at most two points. For every integer $k \ge 1$ the sixth note gives

$$
\tau \le \left\lceil\frac{5k}{6}\right\rceil+1.
$$

The result also applies to infinite families. If the hypothesis is tested only on seven distinct edges, use the maximum of this bound and 6 for families with fewer than seven edges.

Taking all $k$-subsets on $\lceil7k/4\rceil-1$ points gives a lower leading coefficient of $3/4$. The new upper coefficient $5/6$ is $1/12$ above this. It improves the [previous note](balances/paper.pdf) by $1/2292$ and [Crick's $61/73$ bound with additive one](https://github.com/Keven-Crick/erdos644-r7-61-73-and-request-barriers) by $1/438$. At $k=438$ both earlier bounds give 367 and the new bound gives 366. The conjectured asymptotic and the existence of a limit for every fixed sample size remain open here.

| Note | Upper bound | Main ingredients |
| --- | --- | --- |
| [Sixth](sixth/paper.pdf) | $\lceil 5k/6\rceil+1$ | Forcing two contacts with a single reply and cancelling an overlap in the first load |
| [Fifth](balances/paper.pdf) | $\lceil 637k/764\rceil+1$ | Simultaneous control of two loads, integer colour balances and grouped rounding |
| [Fourth](cuts/paper.pdf) | $\lceil 61k/73\rceil+2$ | Cutting private regions and using two earlier edges to bound the trace of a reply |
| [Third](seven/paper.pdf) | $\lceil 67k/80\rceil+1$ | Cutting three intersections while covering a prescribed trace of an earlier reply |
| [Second](supplement/paper.pdf) | $\lceil 346k/413\rceil+1$ | Two gaps in the intersection sizes and a simultaneous restriction on three contacts |
| [First](paper.pdf) | $\lceil 31k/37\rceil+1$ | Coordinated choices of disjoint and nested traces and a pair of static and adaptive tests |

## Random covers and seven simultaneous edges

The [random pattern note](patterns/paper.md) gives the exponential threshold for a specific seven-edge configuration under independent sampling. In the random covering construction of [Theorem 5](resampling/paper.pdf), even before the seven special edges are added, with probability tending to one at least $\lfloor\exp(k/10)\rfloor$ violations of $P_7$ occur with no edge used twice. This is compatible with every numerical density estimate of the coupling paper. The result concerns random families and leaves the general bound unchanged. See the [exact checks](patterns/README.md).

## Synchronizing two witnesses on a random set

If a block of $w\ge k$ points contains a positive fraction $\delta$ of its possible $k$-sets as edges of a $P_7$ family, the [coupling argument](resampling/paper.pdf) gives

$$
 \tau\le \lceil k/2\rceil+(2k-w)_+ +4\sqrt{k\log(4/\delta)} .
$$

In particular, for $w\ge7k/4$ this gives the conjectured leading upper bound whenever $\log(1/\delta)=o(k)$. This improves the [cube-root error](density/paper.pdf). Theorem 2 gives a different estimate on a Boolean cube, with a sharp leading error constant in the regime of Corollary 3.

Theorem 5 proves a limitation. Without $P_7$, on $2k$ points there are families with $\tau=(5/6-o(1))k$ satisfying **all** the numerical inequalities in Theorems 1 and 2 simultaneously. Thus using only these inequalities and the ability to avoid all sets of size below $\tau$ cannot lower the unrestricted leading coefficient. The example violates $P_7$. Both general questions in Erdős 644 remain open here. See the [proof and checks](resampling/README.md).

## Four balanced requests and two large intersections

Suppose $P_7$ holds and $\tau\ge(5/6-o(1))k$. For any three edges with empty common intersection let $X_1\ge X_2\ge X_3$ be their pairwise intersection sizes. The [balanced requests argument](halves/paper.pdf) gives

$$
 X_1\ge (29/80-o(1))k,\qquad
 X_1\ge (4/9-o(1))k\quad\text{or}\quad X_1+X_2\ge(29/40-o(1))k.
$$

This improves the coefficients $13/36$ and $13/18$ in [Moving the intersection](moving/paper.pdf). The proof includes a restriction on triples whose union has size close to $5k/3$. The [local checks](halves/README.md) include all three assignments in Section 7 and both ways the last price test can fail. The unrestricted coefficient $5/6$ remains unchanged.

## A strict bound on the union of three edges

Suppose $P_7$ holds and $\tau\ge(5/6-o(1))k$. For any three edges with empty common intersection, the [union bound](saturation/paper.pdf) gives

$$
 |A\cup B\cup E|\ge\left(\frac53+\frac{1}{858}-o(1)\right)k.
$$

If the largest of the three pairwise intersections has size at most $(1/2+o(1))k$, replace $1/858$ by $1/66$. This strengthens the earlier bound of $5/3$ in [Opposite requests](opposite/paper.pdf) without a hypothesis on the number of vertices. The [local checks](saturation/README.md) include all three pair covers. The unrestricted upper bound on $\tau$ remains unchanged.

## Retaining both replies on a small set

The [two-reply argument](feedback/paper.pdf) lowers the coefficient on the excess $n-7k/4$ to

$$
 \kappa = \frac{3}{61-18\sqrt{7/11}} \approx 0.06432114.
$$

For every $\varepsilon>0$ there is some $\eta>0$ such that for sufficiently large $k$ and $n\le (7/4+\eta)k$, a $k$-uniform family on $n$ points with $P_7$ has

$$
 \tau \le \max\left\{ \left\lfloor \frac{3k+5}{4}\right\rfloor,\quad
 1+\left\lfloor\frac{3k}{4}+(\kappa+\varepsilon)(n-7k/4)\right\rfloor\right\}.
$$

The [checks](feedback/README.md) include all allowed point patterns in the local reassignment. The neighbourhood is not quantified. For bounded excess the earlier [testing argument](testing/paper.pdf) gives a stronger estimate.

## Moving the intersection in a triple of edges

The [moving intersection proof](moving/paper.pdf) strengthens the bound on good triples near the upper coefficient. Under $P_7$ and $\tau\ge(5/6-o(1))k$, let $X_1\ge X_2\ge X_3$ be the pairwise intersection sizes in any triple with empty common intersection. Then

$$
 X_1\ge(4/9-o(1))k\qquad\text{or}\qquad
 X_1+X_2\ge(13/18-o(1))k .
$$

In particular $X_1\ge(13/36-o(1))k$. The proof uses a finite chain of replacements to prescribe an intersection after seeing a fourth edge. The [exact checks](moving/README.md) cover the additional assignments and linear implications. This still leaves open whether the hypothesis on $\tau$ is attainable.

## A weighted bound for the two largest intersections

[The new inequality](weighted/paper.pdf) applies to every triple with empty common intersection in a family approaching the $5/6$ upper bound. Its two largest pairwise intersection sizes $X_1\ge X_2$ satisfy $X_1\ge (7/18-o(1))k$ or $3X_1+4X_2\ge(5/2-o(1))k$. Thus $X_1\ge(5/14-o(1))k$, with no condition on the middle size. [Proof and exact checks](weighted/README.md).

## A larger intersection when the middle one approaches one third

The [change of trace](turning/paper.pdf) gives a new restriction on families approaching the $5/6$ upper bound. In any triple with empty common intersection and middle intersection of size $(1/3+o(1))k$, the largest has size at least $(7/18-o(1))k$. The choice of the replacement edge depends on an earlier reply. [Source and exact local checks](turning/README.md).

## Testing earlier replies at bounded excess, 29 December 2026

[Paper](testing/paper.pdf) · [Verification guide](testing/README.md)

For each fixed $K>0$, if $n\le7k/4+K$ and $k$ is sufficiently large, put $\delta=1+(k\bmod 2)$. Then

$$
\tau\le\max\left\{\left\lfloor\frac{3k+5}{4}\right\rfloor,\ 1+\left\lfloor\frac{3k}{4}+\frac{n-7k/4-\delta}{17}\right\rfloor\right\}.
$$

In particular $\tau\le3a+1$ for $k=4a$ on at most $7a+17$ points and $\tau\le3a+2$ for $k=4a+1$ on at most $7a+24$ points, for sufficiently large $a$. The broader neighbourhood below still has the coefficient $1/(9+4\sqrt{2})+\varepsilon$.

## Simultaneous traces and the excess over seven quarters, 29 December 2026

[Paper](outer/paper.pdf) · [Verification guide](outer/README.md)

For each $\varepsilon>0$ there is $\eta>0$ such that for all large $k$ on $n\le(7/4+\eta)k$ points,

$$
\tau\le\max\left\{\left\lfloor\frac{3k+5}{4}\right\rfloor,\ 1+\left\lfloor\frac{3k}{4}+\left(\frac1{9+4\sqrt{2}}+\varepsilon\right)(n-7k/4)\right\rfloor\right\}.
$$

If $n\le7k/4+K$ for a fixed $K>0$, the coefficient of the excess can be replaced by $1/15$ for all sufficiently large $k$. The earlier coefficient was $1/13+\varepsilon$. Section 9 shows where the finite set argument reaches its limit. The question for arbitrary ground sets remains open here.

## Changing the cell counts of covering triples, 29 December 2026

[Paper](triples/paper.pdf) · [Verification guide](triples/README.md)

For each $\varepsilon>0$ there is $\eta>0$ such that for all large $k$ on $n\le(7/4+\eta)k$ points,

$$
\tau\le\max\left\{\left\lfloor\frac{3k+5}{4}\right\rfloor,\ 1+\left\lfloor\frac{3k}{4}+\left(\frac1{13}+\varepsilon\right)(n-7k/4)\right\rfloor\right\}.
$$

The previous slope was $1/9+\varepsilon$. A separate parity argument gives $\tau\le3a+1$ for $k=4a$ on at most $7a+15$ points for large $a$. Neither conclusion improves the unrestricted $5/6$ coefficient.

## Repeated coverage near seven quarters, 29 December 2026

[Paper](iteration/paper.pdf) · [Verification guide](iteration/README.md)

For each $\varepsilon>0$ there is $\eta>0$ such that for all sufficiently large $k$ and $n\le(7/4+\eta)k$ points,

$$
\tau\le\max\left\{\left\lfloor\frac{3k+5}{4}\right\rfloor,\ 1+\left\lfloor\frac{3k}{4}+\left(\frac19+\varepsilon\right)(n-7k/4)\right\rfloor\right\}.
$$

This reduces the coefficient of the excess $n-7k/4$ from $1/5$ to arbitrarily close to $1/9$ in a neighbourhood whose size is unspecified. For $k=4a$ and $n=7a+6$ the bound becomes $3a+1$ for large $a$. The unrestricted coefficient remains $5/6$.

## A gap above one third, 29 December 2026

[Paper](exchange/paper.pdf) · [Verification guide](exchange/README.md)

For some absolute $\eta,\delta>0$ and all large $k$, if $\tau\ge(5/6-\eta)k$, **every** triple with empty common intersection has two members sharing more than $(1/3+\delta)k$ points. This strengthens the lower endpoint in the [earlier triple analysis](threshold/paper.pdf). The proof uses two exchanges that preserve the exterior part in the limit. The unrestricted $5/6$ bound is unchanged.

## Pairs with a fixed union, 29 December 2026

[Paper](sections/paper.pdf) · [Verification guide](sections/README.md)

There is an absolute $\eta>0$ such that for sufficiently large $k$, if $n\le k+b_0+\eta k$ and $b_0=\lfloor(3k+5)/4\rfloor$, then

$$
 \tau\le\max\{b_0,\lceil(n+2k)/5\rceil\}.
$$

For $k=4t$ and $n=7t+5$ this gives $3t+1$ for large $t$. The [projection bound](projection/paper.pdf) gives $3t+2$ there and has a larger explicit range. The new result also restricts **all replies** to almost every random request within one member. The proof uses two applications of Frankl–Rödl. No explicit value of $\eta$ is claimed.

## Exact bound for parity layers, 29 December 2026

[Paper](parity/paper.pdf) · [Proof and examples](parity/README.md)

For $k\ge2048$ and $n\le11k/6$, take **all** $k$-sets satisfying any one fixed system of parity equations. Under the seven-edge hypothesis,

$$
 \tau\le\left\lfloor\frac{3k+5}{4}\right\rfloor.
$$

This is attained for every such $k$ when $n$ can vary in the indicated range. The number of equations and the number of distinct point labels are unrestricted. Arbitrary subfamilies need not allow the exchanges used in the proof.

## Dense blocks, 29 December 2026

[Paper](density/paper.pdf) · [Proof and checks](density/README.md)

Suppose some block of $w\ge k$ points contains a positive fraction $\delta$ of its possible $k$-sets as members. For the entire family we obtain

$$
 \tau\le 1+k/2+\max(2k-w,0)+4\big(k^2\log(8/\delta)\big)^{1/3}.
$$

If $\log(1/\delta)=o(k)$ this gives the sharp upper coefficient $3/4$ for $w\ge7k/4$, and coefficient $1/2$ for $w\ge2k$. Members outside the block are unrestricted except for the original seven-edge hypothesis. A counterexample with $\tau\ge (3/4+\varepsilon)k+1$ would have density at most $8\exp(-\varepsilon^3 k/64)$ on **every** block of at least $7k/4$ points. The bound for unrestricted families remains $5/6$ in this repository.

## Six lines in a seven-set obstruction, 29 December 2026

[Paper](six-lines/paper.pdf) · [Proof and checks](six-lines/README.md)

Suppose seven sets of size at least $k$ have no two-point transversal. Write $n$ for the size of their union and record, for each point, the indices of the sets omitting it.

* Below $15k/8$ at least six lines of one Fano plane occur as exact records. At $15k/8$ even five can fail.
* For $n\le 11k/6$ every record contains a line of one common plane. This can fail at $6n-11k=1$ for infinitely many ranks.

The elementary proof includes equality in [Srivastava's computer-assisted strict bound](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex#L170-L199). These statements classify local obstructions. They leave the general transversal bound above unchanged.

## Reallocating three queries, 29 December 2026

[Paper](reallocation/paper.pdf) · [Proof and checks](reallocation/README.md)

Suppose a set of $k+\tau-1$ points contains a member and every member has at most $b$ points outside that set. Then

$$
\tau\le\left\lfloor\frac{3k}4+\frac{2b}3+\frac54\right\rfloor .
$$

This reduces the coefficient of $b$ from $3/4$ in [Moreno Ruiz's path bound](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/8a769f7b22a9a407a1772ae05d1e70293a575449/addenda/path.pdf) to $2/3$. For finite families with $\tau/k\to\alpha\in(3/4,5/6]$ and $k\to\infty$ it gives $\liminf\tau^*\ge1+8\alpha/(17-12\alpha)$, where $\tau^*$ is the fractional transversal number. At $5/6$ this gives $41/21$, superseding the fractional threshold in the preceding paper.

## A necessary fractional bound, 29 December 2026

[Fractional transversals](fractional/paper.pdf) · [Proof and checks](fractional/README.md)

For finite families as above with $\tau/k\to\alpha>3/4$ as $k\to\infty$, write $x=\alpha-3/4$. The fractional transversal number satisfies

$$
\liminf\tau^*>1+\frac{\alpha}{1-4x/3-x/500}.
$$

At $\alpha=5/6$ this raises the threshold of [Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/master/fractional/fractional.tex) from $31/16$ to $30997/15997$. The result places a restriction on such sequences. Their existence remains unresolved.

## A larger range for the ground set bound, 29 December 2026

[Projected traces](projection/paper.pdf) · [Proof and checks](projection/README.md)

When $n\le179k/96$, the transversal number is at most $\lceil(n+2k+2)/5\rceil$. Projecting away a set of coordinates strengthens the prescribed-intersection test used in [the earlier proof](shattering/paper.pdf), which gave the same estimate through $163k/88$. At $k=9600$ the largest covered $n$ increases from 17781 to 17900. The [trace experiment](projection/traces.py) exhibits the gain on 41 points.

## A triple forced by the five-sixths bound, 29 December 2026

[An unavoidable triple](threshold/paper.pdf) · [Proof and checks](threshold/README.md)

Suppose $\tau/k\to5/6$ as $k\to\infty$. Some three members have empty common intersection. The largest of their three pairwise intersections has at most $(5/12+o(1))k$ points, the second has at least $(1/3-o(1))k$, and the smallest has at most $(5/18+o(1))k$. This can be achieved while minimizing the largest intersection up to $o(k)$ points. There is no assumption on the ground set size.

## A necessary condition near five sixths, 29 December 2026

[Opposite requests](opposite/paper.pdf) · [Proof and checks](opposite/README.md)

Measure sizes in units of $k/6$. In a sequence with $\tau/k$ tending to $5/6$, every pair meeting in size $p$ bounded away from both ends of $(2,7/3)$ eventually extends to a triple with empty common intersection. Both new intersections are smaller than $8/3$, and one is smaller than $p-1/3$. Thus a family with even one pair in a fixed closed subinterval lacking this extension has a strictly smaller asymptotic upper bound. The general upper bound at the top of this page is unchanged.

## A bound in terms of ground set size, 29 December 2026

[Paper](shattering/paper.pdf) · [Proof and exact checks](shattering/README.md)

For $n\le 163k/88$ points the seven-edge condition gives

$$
\tau\le\left\lceil\frac{n+2k+2}{5}\right\rceil .
$$

This holds even if only seven distinct members are tested. The integer 2 in the numerator is optimal. A counting argument finds a large family of traces that can compensate exactly for the points omitted by another member. This gives a prescribed intersection and an application of [Srivastava's three-member reduction](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex). The leading coefficient is still above $3/4$ at every fixed ratio $n/k>7/4$ in this range.

## Seven-tenths occupancy, 29 December 2026

[Paper](seven-tenths/paper.pdf) · [Proof and exact checks](seven-tenths/README.md)

A profile specifies how many points to take from each block. For full profile classes with no entry above $7/10$ of its block, the sharp leading coefficient is $3/4$ if the number of blocks is sublinear in $k$. The finite estimate is $\lfloor 3k/4\rfloor+2s$, with only nonlight blocks counted in $s$. It also holds if more than six sevenths of each class is retained. The proof raises [Osorio Oviedo's occupancy cap](https://github.com/osvo/erdos-644-three-blocks/blob/d530ffd12dd67ba0d6aef52f5e0b1e4c458908b2/cap/cap644.tex) from $67/100$ with the same error term. It uses six of the seven Fano lines and a choice between two query budgets. The unrestricted estimate above is unchanged.

## Two further results for seven edges

* The [cycle argument](cycle/paper.pdf) bounds the transversal number by $3a/4+2d/3+O(1)$ when an edge of size $a$ lies in a core of $a+t-1$ points and every edge uses at most $d\le a/4$ exterior points. Here $t$ is the transversal number. The [bounded-error addendum](cycle/bounded/paper.pdf) gives an explicit threshold. The [finite formula](cycle/README.md) includes low-degree exterior points and rounding.
* The [three-block criterion](replies/paper.pdf) determines the minimum block size needed to cover the two-point transversals of four finite sets with empty common intersection. The [solver and worked example](replies/README.md) include a family of configurations with a closed formula. At rank 59 and block size 49 the formula admits 126 of 2,744 overlap triples.

Both results are partial. The general upper bound above is unchanged.

## Check the main result

The [sixth paper](sixth/paper.pdf) is self-contained. In the directory [sixth](sixth/), run the following with Python 3.12 and its standard library.

~~~
python -IB -S short_check.py
python -IB -S independent_check.py --compare
python -B -S verify.py
python -B -S -m unittest -v test_verify test_independent_check test_choices test_rounding
python -B -S masks.py
~~~

The [short checker](sixth/short_check.py) and [certificate](sixth/certificate.txt) suffice to replay the 103 integer combinations and 45 propagation steps. Following the dependencies of the empty clause uses 61 initial clauses on 22 real coordinates. The second checker independently reconstructs all 299 arithmetic rows and 193 initial clauses. The [verification guide](sixth/README.md) explains how to check the arithmetic contradiction in Lean 4 over the 13 geometric coordinates. The argument from the family to these coordinates is in the paper.

The [fifth note](balances/README.md) includes an [endpoint certificate](balances/BOUNDARY.md) for its earlier test system. Every coefficient in $[5/6,637/764)$ admits a real profile for that system. The sixth note uses additional inequalities from the edges to exclude the endpoint $5/6$. Feasibility in a numerical relaxation by itself does not give a family of sets.

The [fourth note](cuts/README.md) and [third note](seven/README.md) have separate verification guides.

### Correction to the first three notes, 28 December 2026

At the static test on page 5 of the first note and page 6 of the second and third notes, the products covered by the masks are

$$
X\times AW,\qquad L\times (E\setminus X),\qquad R\times (B\setminus X).
$$

Earlier files claimed coverage of $R\times B$ in full. An element of $R\setminus W$ assigned mask 23 and one of $X$ assigned mask 1 need not share a block. This pair misses $W$. Every transversal using $X$ needs a point in $AW$, and the first product covers it. The three current PDFs correct the sentence. The assignments, inequalities, certificates and conclusions are unchanged.

## A conditional bound near three quarters

The [almost-core note](cores/paper.pdf) gives a separate, elementary bound. Suppose a core of $k+t-1$ vertices contains an edge of size $k$, where $t$ is the transversal number, and every edge uses at most $d$ exterior vertices. Then $4t\le3k+4d+5$. The leading coefficient of $d$ in the bound on $t$ decreases from three in the [earlier anchored estimate](https://erdosproblems.ai/wiki/research/erdos_644/almost_cores) to one. The [full statement](cores/README.md) also allows exterior vertices of low degree. Finding such a core with $d=o(k)$ in general remains open.

## A limitation of ordered chains

The [ordered-chain paper](chains/paper.pdf) concerns the convergence question. It constructs families with transversal number greater than $n/10000$ on $n$ points in which any nine edges have a two-point transversal. Even after deleting up to $n/3510000$ vertices, closing the surviving family under all moves to earlier positions on at most $n/3510000$ ordered chains creates seven distinct edges with no two-point transversal, for every choice of the chains. The paper extends this to infinitely many sample sizes. The examples need not be nearly extremal. See the [proof outline and finite checks](chains/README.md).

## Eight local edges

The [eight-edge paper](eight/paper.pdf) gives a separate upper bound when each subfamily of **at most eight** edges has a transversal of at most two points.

$$
f(k,8) \le \lfloor 7k/9 \rfloor + 2.
$$

This reduces the coefficient by $5/387$ compared with the $34/43$ of [Lopez](https://github.com/Javilop/erdos-644-local-transversals). The argument uses a fourth edge when three initial edges can have a common point. Its final step selects a fifth edge avoiding two specified regions. See the [verification guide](eight/README.md) for the tables, integer tests and independent checks. The stronger sampling hypothesis matters here.

## A restricted case below three quarters

The [companion paper](obstruction/paper.pdf) considers a $P_7$ family of rank at most $k=7a$ containing the eight edges from [Six row exchanges, equation (8)](https://erdosproblems.ai/wiki/research/erdos_644/six_row_exchanges). It proves

$$
13\tau\le 68a+6,\qquad \frac{68}{91}=\frac34-\frac1{364}.
$$

The result applies to all families containing those eight edges, even if other edges use new points. A separate weighted inequality allows perturbations of the intersection sizes. [Obstruction.lean](obstruction/Obstruction.lean) proves this restricted bound starting with the family and its eight edges. See the [verification guide](obstruction/README.md).

## Earlier bound of 346/413

The [second paper](supplement/paper.pdf) is self-contained. Run the following in a terminal from the repository root with Python 3.12. These commands use only the standard library.

```sh
cd supplement
python verify.py
python boundary.py
python rounding.py
cd ..
```

The checker should report 91 real variables, 604 arithmetic atoms, 544 input clauses, 841 integer combinations and 336 propagation steps. See the [second note's guide](supplement/README.md) for additional checks, including a separate encoding and a limiting example for the inequalities. The combinatorial reduction and its translation require mathematical review.

### Formal verification for the second paper

[Statement.lean](lean/Statement.lean) lists the necessary inequalities directly in the 34 geometric coordinates. The [Lean proof](lean/Infeasible.lean) shows that no real values satisfy them. The [reproduction guide](lean/README.md) includes an independent symbolic translation check. The argument from a hypothetical hypergraph to those inequalities is in the second paper.

## First note and its checks

Start in the repository root with Python 3.12. The following commands need only the standard library.

```sh
python verify.py
python -m unittest -v test_verify
python masks.py
python rounding.py
python static_only.py
```

The expected result of the first command is

```text
PASS. 99 real variables, 630 arithmetic atoms, 598 initial clauses.
1036 integer combinations and 372 propagation steps prove inconsistency.
```

1. **Check the reduction.** Sections 2–7 of the first paper construct small sets of points. If the theorem fails, each such set has a disjoint edge. Some choices of those edges would leave all possible transversal pairs covered by too few blocks, contradicting the seven-edge hypothesis.
2. **Compare the conditions.** Section 8 and [conditions.py](conditions.py) specify the necessary inequalities. In particular, check the exact disjointness and nesting in Section 5, the two tests in Section 4, and the two choices at the end of Section 7. The code uses the weaker upper gap with $U$ after the rounded $U^+$ has been used in the proof.
3. **Check the contradiction.** [linear.py](linear.py) constructs primitive integer rows and clauses. [verify.py](verify.py) checks every line of [certificate.txt](certificate.txt), ending with the empty clause. It never invokes a solver. A strict inequality can contribute to a contradiction with zero constant. A sum of weak inequalities needs a negative constant.
4. **Try the auxiliary checks.** [masks.py](masks.py) enumerates transversal pairs and block assignments and prints the ten price vectors of Section 4. [rounding.py](rounding.py) stresses integer queries through $k=740$. [test_verify.py](test_verify.py) exercises the checker, including corrupted inputs. [static_only.py](static_only.py) checks an exact witness that survives when the adaptive test is removed.

The logical certificate proves infeasibility over the reals. The combinatorial reduction and its translation to the inequalities are written mathematical arguments. The finite size tests are diagnostic. There is no claim of end-to-end proof-assistant verification.

## Optional regeneration

Tectonic can build the paper with `tectonic paper.tex`. The source also uses [pivots.tex](pivots.tex), [responses.tex](responses.tex) and [closing.tex](closing.tex).

To explore the system and generate a fresh proof, install the optional dependencies into a Python environment, then choose a new output file.

```sh
python -m pip install -r requirements-discovery.txt
python discovery.py
python generate.py regenerated.txt
python verify.py regenerated.txt
```

The recorded environment was CPython 3.12.4 on Windows, Z3 5.5.0.0 and python-sat 1.9.dev27. The generator extracts arithmetic suggestions from a Z3 proof, validates their integer combinations and uses Glucose 3 to find a propositional refutation. Only steps needed for the contradiction are retained. The generator checks the result before writing it. Search order and proof formats can change across installations. Verification of the supplied certificate is independent of these packages.

## Context and disclosure

The paper builds on [Fon-Der-Flaass, Kostochka and Woodall](https://doi.org/10.1016/S0012-365X(99)00114-4) and recent work by [Xiang](https://github.com/xccElephant/erdos-644-transversal-bounds), [Crick](https://github.com/Keven-Crick/erdos-644-property-7-2-upper-bound), [Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds) and [Lopez](https://github.com/Javilop/erdos-644-local-transversals). [Crick, version 1.0.1](https://github.com/Keven-Crick/erdos-644-r7-499-595-upper-bound) reports $499/595$. Relative to that claim the first note decreases the coefficient by $18/22015$ and the second by $31/35105$. [Osorio Oviedo](https://github.com/osvo/erdos-644-three-blocks/tree/main/offsets) reports $57/68$, exceeding $346/413$ by $13/28084$. The third paper improves on $57/68$ by $1/1360$ and on $346/413$ by $9/33040$. The fourth improves on $67/80$ by $11/5840$. Crick flags a gap in the reported $499/595$ derivation in his [companion repository](https://github.com/Keven-Crick/erdos-644-two-beyond-three-quarters). The proofs here use full avoidance of the specified traces and assume none of those upper bounds. The comparison does not certify priority.

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed the mathematical argument, manuscript, experiments and code. A separate GPT-6 context attempted to refute the argument, independently checked the numerical system and certificate, and contributed the redundancy observation at the end of Section 7 of the first paper. A further context reviewed the second paper and supplied additional checks and the all-size allocation in Lemma 13. Reviewers of the third paper independently reconstructed the inequality system and audited its formal translation. Fresh reviewers of the fourth note independently transcribed its constraints and checked its Lean translation. For the fifth note, separate GPT-6 contexts reviewed the combinatorial proof, reconstructed the 294 rows in dense integer form and audited the numerical Lean translation. For the sixth, three fresh contexts examined the geometric reduction and its endpoints, rederived the clauses and checked the short proof against the Lean export. The companion paper was reviewed in another GPT-6 context, which also supplied the equality example in the weighted lemma. No independent human review is claimed.
