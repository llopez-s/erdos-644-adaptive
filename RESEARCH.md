# Research record

**29 December 2026.** This note records a partial answer to [problem 644](https://erdosproblemaday.com/problem/644), listed as open in the [community catalogue](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml). The main theorem and the complete derivation are in the [sixth note](sixth/paper.pdf).

## Target

Write $f(k,r)$ for the largest possible transversal number of a family of $k$-sets in which every subfamily of at most $r$ edges has a transversal of at most two points. The two questions are whether $f(k,7)=(3/4+o(1))k$ and whether $f(k,r)/k$ has a limit for every fixed $r\ge3$. The theorem here gives

$$
\lceil 7k/4\rceil-k \le f(k,7) \le \lceil 5k/6\rceil+1.
$$

Only the upper bound is claimed as a contribution. The lower bound comes from the complete family. Both questions remain open in this work.

## Random covers and seven simultaneous edges

The [random pattern note](patterns/paper.md) of 29 December 2026 asks whether the last construction in the [density paper](resampling/paper.pdf) needs planted edges. It does not. In the independent model one can find exponentially many Fano witnesses with no edge shared. To bound the second moment one must count overlap in arbitrary positions, including permutations of the common sets. The symmetry group is transitive on labels and need not be transitive on triples of labels.

The finite checks cover the orbit counts, projection sizes for five sample tables and the logarithmic margin used for the covering parameters. The mathematical argument underwent a separate adversarial AI reading, with no outstanding objection. There has been no independent human review and no assertion of priority.

The next step is to control the number of simultaneous patterns for deterministic covering families. The proof uses independence for disjoint lists of edges and exact joint probabilities for overlapping lists. The covering property alone supplies neither. In particular the eligibility condition cannot be imposed on a family chosen after looking at the sample.

## Synchronizing two witnesses on a random set

On 29 December 2026 the [coupling proof](resampling/paper.pdf) reduced the earlier error $4(k^2\log(8/\delta))^{1/3}$ to $4\sqrt{k\log(4/\delta)}$ and removed an additive one. The earlier argument paid for common ones by keeping the noise small. Instead use the fifth edge's spare avoidance capacity to miss an entire random agreement set. After the fifth edge is fixed, monotonicity lets the two witnesses agree everywhere outside that edge. Conditional couplings of two successful samples balance the disagreement count on the fifth edge and control their overlap elsewhere. The leading constant $\sqrt3$ is sharp for the whole-ground cube statement when $m=(3/2+o(1))k$ and $1\ll\log(1/\alpha)\ll k$. This is not a sharpness result for the block inequality.

An independent AI reading identified a missing positivity condition on $\varepsilon$ in the first version's example and suggested two refinements. Rounding the contradiction threshold removes the additive one. Accounting separately for the entropy used on the two parts drops the $2L$ term if $8L\le m-k$. The revised paper includes these changes and a new construction. The second adversarial reading covered the complete revised manuscript and found no unresolved objection. The [finite checks](resampling/check.py) are independent of the mathematical proof. No independent human review or claim of priority.

The next question is how to use $P_7$ to relate the locations of successful witnesses in different cubes. A counting argument using just the existence of an edge in every $(n-\tau+1)$-set gives too little density. Theorem 5 goes further. Random covering families with one prescribed largest edge-free set and seven additional edges violate $P_7$ while satisfying every one of the new density estimates. At $n=2k$ their transversal number can be $\lfloor5k/6-2\sqrt{k\log k}\rfloor$. This limits deductions from those estimates alone.

## Four balanced requests and two large intersections

On 29 December 2026 the [balanced requests argument](halves/paper.pdf) improved the largest intersection bound from $13/36$ to $29/80$ and the sum bound, in the indicated range, from $13/18$ to $29/40$. All are conditional on a large transversal number.

The first version of the argument paid for two separate overlaps. Both pairs of replies can use the same common part of the private region. The next step was to shift the allowed sizes for just two of the four replies, as only one exterior size per pair needs controlling. This gives Lemma 2. At zero excess the new argument applies it to a different intersection, using the two prices that could prevent assignment V from fitting. One must count the private contacts separately when bounding the sum of the two contacts with the fixed pair. For the upper bound involving the fourth edge's full size, overlap of private contacts must be allowed.

A separate AI reviewer read both versions against the source manuscripts. The reviewer suggested changing the distinguished intersection at zero excess and separating those private contacts. The final review found no outstanding objection after checking the shifted flow, the end cases of the price test, 80 strict price inequalities and 215 further implications. The [local checker](halves/README.md) covers a separate selection of inequalities. There has been no independent human review and no assertion of priority.

The next target is to exploit the freedom of choosing both exterior parts at once. If the two smaller intersections stay close to $k/3$ and $k/6$ respectively, the new lower bound on the sum may have slack. In particular this argument does not eliminate all the profiles from [An unavoidable triple](threshold/paper.pdf).

## A strict bound on the union of three edges

On 29 December 2026 the [union argument](saturation/paper.pdf) used a split of three private parts across three blocks. A fourth edge with prescribed upper bounds on its six traces must occupy much of their union. For triples with no very large double, two or four such replies give new triples, eventually contradicting the earlier union bound if the initial union was too small.

An early attempt near the profile $(4,2,2)$ in units of $k/6$ used two blocks after five edges. It missed pairs with one point common to both replies in the large double and any partner in the third edge. Section 4 instead uses two kinds of requests and three blocks on four edges. The second prescription is applied first so that the overlap with its actual reply can be minimized. Singletons with a possible partner are included in the loads.

An independent adversarial AI reading of the manuscript and its inputs found no outstanding objection. Its checks included the local assignments, 128 Fano colorings, 25 bounds on a polytope for the exceptional case and 50 charges in the earlier assignments. The [repository checks](saturation/README.md) include a separate elimination of strict linear inequalities. There has been no human review of this result and no claim of priority.

The next step is to understand simultaneous contacts with two edges meeting near one third of the uniformity. There the union of three edges can lie well above this lower bound, so the same deficit iteration alone does not give a contradiction.

## Retaining both replies on a small set

On 29 December 2026 the [two-reply argument](feedback/paper.pdf) kept both answers to the first requests on the Fano plane. Releasing planned omissions on points already handled by these answers forces a gain on a symmetric difference. A first approach compared averages in $L^2$. The measure of an arbitrary trace after normalization can be unbounded, so that comparison alone would not justify testing it against the averages. Finite Ramsey selection on the measurements inside the relevant sets avoids this issue. Three successive pairs of replies then control the loss to their intersections.

An independent adversarial AI reading identified a count in an early draft that excluded only holes outside the exceptional set. The corrected count also removes the holes inside that set from the union and the parity calculation. The reallocation treats those inner holes directly. The reviewer rechecked the corrected manuscript, including 1,048,576 combinations in the cell counts, and reported no outstanding objection. The [public checker](feedback/README.md) includes a separate regression for the correction. No claim of human review or priority.

When $r=n-k-\tau+1$ is a positive fraction of $k$, the comparison of a chosen reply with a uniform one can cost a factor exponential in $k$. The next question is whether a structured collection of possible replies can replace that comparison.

## Moving the intersection in a triple of edges

On 29 December 2026 the [moving intersection proof](moving/paper.pdf) replaced the one-step change in the preceding note by a sequence of changes. In units of $k/6$, minimize the sum of the two largest entries under the cutoff $7/3$. Assume these entries are $2+p,2+q$ and $L=p+q<1/3$. Taking a replacement before the fourth edge permits counting two overlapping portions of that edge. When the count gives no contradiction, the first trace must fill its target. A second request returns to the minimizing profile and allows changing up to $2L$ of the trace. Iterating this operation a finite number of times permits a target chosen after the fourth edge. The final count only needs to bound how much of that edge lies outside the first two.

The [checker](moving/README.md) reads one new assignment and two earlier ones. An independent adversarial AI reading covered 124 pairs of mask options across five assignments including the earlier tests, 270 linear implications from the proof and dependencies, the limiting choices and the two orders of selecting edges. It reported no outstanding objection. There is no claim of human review or priority. The argument does not eliminate the profiles with $L\ge1/3$ allowed by the earlier existence theorem. A next question is whether further replies can exclude the branch with a large second contact without needing $3L<1$.

## A weighted bound for the two largest intersections

On 29 December 2026 the [weighted bound](weighted/paper.pdf) extended the choice of a new trace after an earlier reply. In units of $k/6$ the minimizing profile has largest two entries $2+p,2+q$. In the case $3p+4q<1$, the third entry $1+u$ must satisfy $p\le u\le p+q$. A first attempt kept the same target size as in the middle endpoint proof. The available portion of the second edge can be too small for that choice. The replacement now has target size $2+u$, and its actual first contact can drift between $2+p$ and $2+u$. Splitting the common part of the first two edges in an additional assignment gives a lower bound that survives this drift.

The [checks](weighted/README.md) include all 40 prices. An independent AI reading checked the limiting steps, the dependencies used, 102 pairs of options and the linear inequalities with open endpoints. It reported no remaining objection. There is no claim of priority or human peer review. The case $3p+4q\ge1$ is compatible with the earlier necessary conditions for an unavoidable triple. Excluding such profiles, or obtaining a global argument that bypasses them, remains open.

## A larger intersection when the middle one approaches one third

On 29 December 2026 the [new argument](turning/paper.pdf) uses an edge whose intersection with the first edge can be changed after inspecting a reply. This avoids estimates for the density of a chosen trace. A trial that fixed the replacement in advance allowed both lower bounds to charge the same part of the reply. In the proof the larger part of that overlap is removed, giving the inequality $w\le 2+2p$ in units of $k/6$. The three mask assignments then exclude $0<p<1/3$ when the middle entry is exactly 2 in the limit.

A separate AI reading checked the limiting argument and recomputed the coverings and price inequalities. The proof clarifies the use of (M), the passage to a diagonal subsequence and agreement after intersecting with the earlier reply. [Reproduction notes](turning/README.md) distinguish the finite checks from the mathematical argument. No human review or claim of priority. The general upper bound is unchanged. For a larger limiting middle entry the change of trace need not preserve both the size of the new trace and the same control of the exterior part.

## Testing earlier replies at bounded excess, 29 December 2026

[Proof](testing/paper.pdf) · [Guide and code](testing/README.md)

**Change of strategy.** In [Simultaneous traces](outer/paper.pdf) the common test is applied once at the end. Here its output becomes an input at each later round. We use two members with the same earlier trace. A later test then controls all the replies accumulated so far. The proof uses the actual traces before any trimming.

**Parity.** When $g$ is even and $r-z$ is odd, increase one double count by one and repair one point outside the prescribed set. The reassignment leaves $g-1$ spare places in a single request. This removes a loss of one for all even $g\ge4$. Two adversarial AI readings also pointed out the extra unit in the earlier bound on the exterior trace when $g+t$ is even. Restoring it gives $r\ge4g+1+(k\bmod 2)$.

**Scope.** The number of rounds is fixed before $k$ tends to infinity. It can depend on the bound for $r$. The recurrence in Section 4 would require unboundedly many rounds for unbounded $r$, where the density estimates only justify fixed lists. The unrestricted coefficient and the limit question are unchanged.

**Next step.** For growing $r$, examine the size of the intersections retained by the common tests, or replace the ordered triple argument by a bound that uses only a fixed number of rounds. A solution for arbitrary support still requires control of the density loss when a request has exponentially many possible answers.

## Simultaneous traces and the excess over seven quarters, 29 December 2026

[Proof](outer/paper.pdf) · [Guide and code](outer/README.md)

**Idea.** For a set $M$ with $o(k)$ points, keep the traces of many triples on $M$. A single request tests all these traces at once. As long as $r/g$ is bounded, the number of times we need to enlarge $M$ and restart is bounded for any fixed accuracy. In the successful run each new round must supply sets avoiding every pair of earlier choices.

**What changed.** Comparing each round against a single fixed one loses information about the order of the other rounds. Averages over successive halves of intervals preserve the order. The sum of the increases in squared norm gives two halves with nearby averages, yielding the factor $1+\sqrt{2}$. Repetition gives a stronger factor of three for bounded sizes. The paper derives different coefficients for these two regimes.

**Checks.** Adversarial AI reviews examined the passage to subsequences, the earlier pair restriction, the unequal margins in the partition argument, the strict parity case and the consecutive interval argument. The source spells out both margins and the dependence of the restart threshold on $k$. The finite checks include unequal margins, the exceptional request repair and a seeded instance of Section 9.

**Boundary and next step.** Section 9 proves that extra rounds alone cannot improve the limiting factor for the trimmed sets. Preserving the discarded parts of the traces may help. To address unrestricted support, a different argument is needed where a uniform request can have exponentially many possible replies. Neither the general $3/4$ estimate nor the existence of the general limits has been established here.

## Changing the cell counts of covering triples, 29 December 2026

[Proof](triples/paper.pdf) · [Guide and code](triples/README.md)

**Problem.** The average coverage in the [preceding paper](iteration/paper.pdf) prevents improving the recurrence just by taking a longer list. The reply used in the recurrence also has a large trace on the complement of the union. We used this information a second time.

**New argument.** Fix the set of points of a triple that belong only to one designated member. This leaves an ordinary two-by-three matrix. The [intersection theorem for two partitions](https://people.maths.ox.ac.uk/keevash/papers/fvvi-journal.pdf#page=20) gives enough triples with new counts, even when some old cells were empty. Three such changes balance the four subsequent requests. Conditioning on the exterior and on the trace of the reply gives two separate dense families. Recombining them gives a triple that can be used in the new argument.

**Checks and revisions.** The first move with fixed singleton counts near $3k/10$ was too rigid in tests beyond the original neighbourhood. The new choice depends on the union size and covers $3k/2\le N\le(2-\delta)k$ for the triple restriction. The slope result has a smaller, unspecified neighbourhood. Adversarial AI reviews checked the original argument, the extended interval, the marginal conventions in the intersection theorem and the integer case. The latter uses maximality on subsequences when the excess is bounded.

**Next step.** The changes preserve the union. To go further, find a way of obtaining triples covering more points or handling points missed by the triple using the restrictions on possible replies. The general upper bound and the limit question are unresolved.

## Repeated coverage near seven quarters, 29 December 2026

[Proof](iteration/paper.pdf) · [Finite checks and guide](iteration/README.md)

The [fixed-union paper](sections/paper.pdf) gave a restriction on where one reply deletes points. To iterate, the pair selected after the reply must belong to a class with sufficiently many orientations. A bare existence statement supplies no control on its distribution.

**Approach.** Sample a cyclic list of orientations. Enforce all previously lost occurrences on subsequent steps by a simultaneous bound over all small loss sets. The reference experiment projects to uniform nested pairs. Conditioning, corrections, selection of an index and padding preserve the pointwise upper bound up to factors of $e^{o(k)}$.

**Iteration.** With $b=\tau-1$, $g=4b-3k$ and $t=k-b-|E\cap F|$, an abundant value leads to another one with $(4d+2)t'\ge d(g+2t)$. The number of rounds and the multiplicity are fixed before passing to large ranks. This yields a slope arbitrarily close to $1/9$ near $7k/4$. An earlier draft used five orientations and reached $3/23$. Repeated coverage improved this step.

**Review.** Adversarial AI readings prompted an explicit support condition for the sampling law, clarification of the guaranteed minimum frequency, the choice of a slice by joint probability, and further details on the concentration and padding bounds. The code checks local identities and examples, independently of the asymptotic proof.

**Next step.** The balanced-block example on the last page prevents an improvement based only on the density of one family of orientations. Determine what extra restrictions follow because the deletion set itself comes from a member of the original family. Both unrestricted questions remain open.

## A gap above one third, 29 December 2026

[Proof](exchange/paper.pdf) · [Reproduction](exchange/README.md)

The [threshold note](threshold/paper.pdf) left open a limiting triple $(2,2,1)$, in units of $k/6$. The new result rules out all limiting profiles with maximum $2$ under $\liminf 6\tau/k\ge5$. Moreover, if the middle entry equals $2$ and the largest $x$ is below $8/3$, the smallest is in $[1,x-1]$.

**An obstacle and its repair.** Three doubles of total size $5$ cannot all be kept in a limiting request. If a double meets the reply in even one point, its opposite side still matters. Protect the two large doubles and keep both possible negligible traces in the analysis of a fifth member. Distribute their partner sets in the last two blocks. The resulting containment suffices to identify the exterior part after an exchange. In the two exchanges the allowed errors lie in disjoint sets, keeping the final triple exactly free of a common point.

**Checks and scope.** Two adversarial AI readings examined the main argument, the second also covering the last lemma. The first prompted clarification of the middle-entry test, the size of the exchanged trace and the strict margins in the splits. The program checks local covers and linear implications. These checks do not certify priority or replace independent human review.

**Next step.** With unequal large intersections, spending the whole budget in the doubles can leave a substantial part of one double unrequested. Determine how the two possible orientations constrain each other. The unrestricted coefficient and the limit question are still open.

## Pairs with a fixed union, 29 December 2026

[Proof](sections/paper.pdf) · [Reproduction](sections/README.md)

Let $\lfloor(3k+5)/4\rfloor\le b<\tau$, $g=4b-3k$ and $r=n-k-b$. For $r\le\eta k$ and large $k$, choose a uniform member $A$ and then a uniform $b$-subset of $A$. With exponentially small exception every member $B$ missing the subset has $h=|V\setminus(A\cup B)|>(r+g)/2$. The exterior $Z$ also satisfies $\tau(\mathcal H[-Z])\le b-(r-h+g)+2$. Taking $b=\tau-1$ gives the rounding improvement in Corollary 2.

**Method.** Arbitrary subfamilies can lose the exchanges of the parity proof. Instead, fix both the intersection and union of a pair and count the ways to orient the symmetric difference. First find many pairs of orientations differing on the right number of points. Fix both the differing positions and the common trace, then find two choices inside those positions at a second prescribed distance. This uses [Frankl–Rödl supersaturation](https://people.maths.ox.ac.uk/keevash/papers/fvvi-journal.pdf) twice. Four members now have just three types of double memberships outside their common intersection. The final count projects exceptional triples onto requests, allowing answers to depend on both random choices.

**Boundary.** The conclusion concerns the joint sample and need not hold for every fixed first member. The three exterior traces must meet for each admissible triple, with a possibly different point each time. Abstract traces on $\Delta+1$ points show why the remaining allowances alone cannot finish the argument. They need not arise from a common family. The next question is how the required traces for different pairs constrain one another.

## Exact bound for parity layers, 29 December 2026

[Proof](parity/paper.pdf) · [Reproduction](parity/README.md)

For $k\ge2048$, the maximum over complete layers specified by binary linear equations and ground set sizes $n\le11k/6$ is $\lfloor(3k+5)/4\rfloor$. This removes class and dimension restrictions in this range. See the [earlier class conditions](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex#L395-L405) and the [reports B1, S0 and S1](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex#L648-L671). The final example for multiples of four uses [the original odd-intersection layer](https://doi.org/10.1016/S0012-365X(99)00114-4).

**Route.** Two pairs with the same symmetric difference would be useful if their uncovered parts were almost disjoint. An abundance of pairs gives no such control. Instead choose three members covering an interior set and having the same prescribed count in each of the three exact double patterns. The remaining four requests fit after a single change in one residue case. Only the first member uses exterior points. A basis of the exterior quotient can be left out of one request without changing what that request forces.

The core maximizes its size minus three times its augmented rank. Counting exterior traces in a pool of twice the necessary trace size controls the dimension lost on passing to the core. Three disjoint affine bases suffice. Reserving disjoint pairs in advance would consume two points per direction. Reserving just the bases and finding the partners afterwards lets us impose the pattern counts and the three label sums successively.

**Boundary.** The proof does not apply to a family merely contained in a parity layer. Testing whether the same three-member criterion can be reached with nonlinear membership rules is the next question. The numerical examples verify the construction for concrete layers. They provide no information about priority or formal proof status.

## Dense blocks, 29 December 2026

[Proof](density/paper.pdf) · [Reproduction](density/README.md)

**What changed.** The [fixed-request obstruction](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/notes/BARRIER.md) motivates using information from many members at once. Let $T,U$ be disjoint finite sets and let $\alpha$ be the probability that $T$ together with a uniformly random subset of $U$ contains a member. At $\alpha>0$ the new inequality is

$$
 \tau\le 1+|T|+k/2+(5/2)\big(|U|^2\log(4/\alpha)\big)^{1/3}.
$$

Two applications of averaging give the density theorem. This differs from [the near-complete block criterion](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex), which asks for a member in every subset of a given size. A star on the block has positive limiting density when the block has size proportional to $k$, yet removing one point kills every internal member.

**Failed approach.** With four chosen witnesses one could try to cover every point by the remaining three Fano exclusions. That costs at least the ground set size and fails for large ground sets. Choosing a fifth member before rearranging the four witnesses reduces the remaining coverage requirement to this member. It must avoid the intersection of each designated pair exactly. Approximating all four witnesses by nearby members could destroy this disjointness. Starting with many complementary pairs and retaining their traces on the fifth member makes the disjointness exact. The supply of pairs comes from [reverse hypercontractivity](https://arxiv.org/abs/math/0410560).

**Correction during adversarial review.** For trace length $f$ and remaining length $s$ a preliminary calculation tried to estimate a sum with separate factors $\sqrt f$ and $2\sqrt s$ by a single factor $\sqrt{f+4s}$. It fails even for $f=1000,s=4000,\rho=2^{-9}$ with the original logarithms. Choosing a trace whose fibre has maximal density $\beta$ permits splitting $\log(8/\rho)$ into $\log(8\beta/\rho)$ and $\log(1/\beta)$. Both internal reviews checked the revised argument. There is no claim of external certification or priority.

**Remaining question.** A fixed positive excess over $3k/4$ forces exponential sparsity on every block of size at least $7k/4$. The next step is to treat sparse families whose upward closure contains every set of size $n-\tau+1$. The argument does not force any of these families to have a dense block. In fact, adding a new private point to each member of a $(k-1)$-uniform family preserves $P_7$ and $\tau$ but leaves at most $w$ members on any $w$ points. A private point in a transversal can be replaced by an old point of its unique member. This illustrates why size alone cannot force the density hypothesis.

## Six exact lines, 29 December 2026

[Proof](six-lines/paper.pdf) · [Reproduction](six-lines/README.md)

The [request barrier](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/notes/BARRIER.md) explains why a short strategy based solely on asking for a member missing a small set cannot prove the conjecture. Checking the underlying classification led to a direct question about the triples among the omission sets. Replacing the whole maximal family by these triples initially loses control of the larger sets. The proof restores this through the incidence budget, including the contribution of triples entirely on the four high labels.

A first version counted only the three colours, giving $n<13k/7$. Keeping all triples and assigning weights $2,0,1,1$ in the one-matching case gives $n<15k/8$. The two adversarial reviewers found direct weight proofs and the boundary example at $n=15$, $k=8$. Both checked the revised paper. The separate integer test covers all 1,278,686 intersecting systems of triples on seven labels and all 5,832 compatible colour assignments.

At $11k/6$ equality in the weight bound determines the remaining types. The first example above that threshold has six exact lines and one exceptional high triple. Asking only whether six lines occur therefore loses information. A next step is to force enough control of the exceptional points simultaneously across choices of seven members. The global asymptotic and the general limit remain open here.

## Reallocating three queries, 29 December 2026

[Paper](reallocation/paper.pdf) · [Verification guide](reallocation/README.md)

The [fractional note](fractional/paper.pdf) sought almost-equality information from three exterior traces. In the unweighted case an attempt to control just their common intersection left the two extreme overlaps possible. The new argument uses the freedom to assign points to the last three queries after two actual replies are known.

Start with an anchor $A$ and $B=\tau-1$ further points $T$, and write $b$ for the largest number of points of a member outside $A\cup T$. In the contrary range an application of the path argument to a single member forces a gap in its intersection with $T$. Choose two members using this gap. On some points of $T$ we already know the first row is absent. Reassigning these points from rows 03 and 12 to row 23 saves one place per point. Splitting $A$ according to the observed exterior intersection directs that saving to the necessary rows.

The result is $\tau\le\lfloor3k/4+2b/3+5/4\rfloor$. A first version used padding to a multiple of four. The residue argument from the adversarial review removes it. Two readers checked the final general argument. All reviews were by separate AI contexts. The [small-family experiment](reallocation/families.py) also checks the actual hypotheses through six vertices. Its 287 equalities concern the rounded inequality. Two disjoint singletons give exact equality even before rounding and in the fractional formula.

The resulting necessary bound $\liminf\tau^*\ge1+8\alpha/(17-12\alpha)$ supersedes the earlier one for $3/4<\alpha\le5/6$. It is a lower bound. It does not force a core with $b=o(k)$.

**Next step.** The proof only asks for control of the exterior of the first three replies. A bound on their relevant overlaps for some choice of $A$ and $T$ might replace a uniform bound on the exterior. No such general guarantee has been proved here.

## A stricter fractional obstruction, 29 December 2026

[Paper](fractional/paper.pdf) · [Verification guide](fractional/README.md)

For $\tau/k\to\alpha$ with $3/4<\alpha\le5/6$, set $x=\alpha-3/4$ and $a=1-4x/3$. The [fractional bound of Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/master/fractional/fractional.tex) gives $\liminf\tau^*\ge1+\alpha/a$. We obtain $\liminf\tau^*>1+\alpha/(a-x/500)$.

Simply bounding the exterior of a single edge loses information about the distribution of fractional weight. Varying the last reserve in the path construction forces three large exterior traces with small common intersection. Put the heaviest points of an anchor in the first query. Account for the missing weight of the three replies jointly. This produces a smaller core in which every member must have a large trace.

Inside that core use seven overlapping targets, one per Fano position, with a private allowance for each. The four-block test on a triple limits the overlap outside the core whenever two targets meet slightly below $a/2$. Forbidding all earlier exterior points is too expensive. Instead forbid only overlaps of two previous replies that would complete a line. The needed extra allowances are proportional to $0,0,0,0,2,2,7$. The proof pays for all integer adjustments using spare space at least $63e/200$ in normalized units, where $e=x/500$.

Two adversarial AI reviews examined both drafts. The revised path lemma specifies integer reserves, the allocation uses the parity of $k+r$, and the deficit calculation is exact. The two checkers include a rational optimization and all 5,040 Fano orders. The allocation example checks sizes alone.

**Next step.** The joint restriction on three exterior traces is also available for unweighted cores. Determine whether varying the partitions can force distinct replies with incompatible exterior intersections. No general reduction to the needed core is known.

## Counting projected traces, 29 December 2026

[Paper](projection/paper.pdf) · [Verification guide](projection/README.md) · [Earlier range](shattering/README.md)

To force a pair meeting in $i$ points, suppose each $(k+r)$-set contains a member. Set $d=k-i$, choose a reserve of $t$ points with $r\le t\le n-k$, and write $M=n-k-t$ and $0\le D=d+r-t\le M$. A sufficient condition is

$$
\binom MD\binom tr>\binom{k+r}{r}\sum_{a=0}^{r-1}\binom Ma .
$$

Counting full members in the link loses the factor $\binom{k+r}{r}$. Instead fix one witness per $(k+r)$-set and randomly place its omissions in the reserve. When all omissions fall there, the witness realizes a prescribed trace on the remaining coordinates. The count is of distinct traces. Projecting gains the factor $\binom tr$ and reduces the number of coordinates in the Sauer–Shelah threshold.

Taking $t=\lfloor5k/16\rfloor$ yields the bound $\lceil(n+2k+2)/5\rceil$ through $n=179k/96$ whenever the endpoint is integral. The proof covers all smaller $n$. The integer comparison uses a scale of 480. The margin from the derivative pays for rounding the size of the reserve. Checks include size parameters through $k=500$ and explicit constructions on 8 and 41 points. Two independent adversarial AI reviews examined the counting and the real and integer inequalities. No priority claim is intended.

**Next step.** The current reduction chooses two members whose symmetric difference contains at least $k+r$ points and then chooses a third inside. Improving the slope requires saving points in the union of the three members or changing the final four requests. The projection step by itself only extends the range.

## Existence of an asymmetric triple, 29 December 2026

[Paper](threshold/paper.pdf) · [Verification guide](threshold/README.md) · [Exact computations](threshold/check.py)

The preceding note considers a pair in a prescribed open interval. Such a pair need not be available at the start of an argument. Instead minimize the largest of the three intersections over triples with empty common intersection. In units of $k/6$, let $p$ be this minimum in the limit. The question is whether one can take a limiting triple $(p,y,z)$ with $y\ge2$ and $z<2$.

Simply passing to the limit in the strict estimates of the [sixth note](sixth/pivots.tex) leaves equality cases. At $p=8/3$, a preliminary comparison with a second reply bounds the smallest intersection when the middle one is $5/3$. Maximizing the sum of the two smaller intersections then controls an additional cut. At $p=3$, a split cut gives strict slack in the total capacity. At $p=10/3$, the only possible equality fixes both smaller entries for every corresponding triple. Reversing two cuts would produce a forbidden pair size. Together these steps give $p<8/3$.

The [triple tests](opposite/paper.pdf) now leave one symmetric exception at $7/3$. Here the second kind of reply is chosen first. Minimizing overlap with its **actual** trace forces it to fill the target, and a chain of four equal exchanges leads to a sum of intersections $25/3>8$. This proves $y\ge2$, $2p+y\le7$ and $z\le p+y-3$ for a suitable limiting profile. The proof does not assume the size of the ground set is bounded in terms of $k$.

Two adversarial AI reviews examined the limits, cuts and endpoints. The final text specifies the case split at 3 and the order of choice in the overlap argument. The separate integer computation checks linear implications and finite block assignments. Neither review establishes priority.

**Next step.** The profile constraints still admit $(2,2,1)$, $(5/2,2,3/2)$ and $(7/3,7/3,5/3)$ as numerical triples. Their feasibility in the inequalities supplies no corresponding families. To improve the general coefficient one needs further constraints on actual replies.

## Controlling replies to opposite requests, 29 December 2026

[Paper](opposite/paper.pdf) · [Section 4 verification](opposite/check.py) · [Scope](opposite/README.md)

The [sixth note](sixth/pivots.tex) excludes triples with three large intersections of total at most 7 using strict inequalities. In the limiting problem with costs just below 5 we lose strictness. In particular three intersections can all be above 2 with sum exactly 7 in the relaxed tests. Applying the same request to one pair at a time does not close this case.

The new theorem starts with **any** pair of size $2+\delta\le p\le7/3-\delta$, in units of $k/6$. If the required extension is absent near $\tau/k=5/6$, replies to a class of requests have to saturate the allowed traces. Take two nearby choices and make another choice containing both complements on each side. The three-block cover then implies that the directed difference between the two exterior parts has size at most $4(p-2)$ in the limit. This controls the change of an intersection with a fixed fourth edge. The two ranges from the triple inequality have a gap larger by at least $17\delta/10$. The proof uses a finite chain of at most $\lceil4/\delta\rceil$ exchanges, followed by new requests in the opposite order. The estimates are uniform for fixed $\delta$ and do not require a fixed bound on the number of vertices.

Two independent adversarial AI reviews checked the strict inequalities, the table of loads, the endpoint cases of the triple tests, the finite chains and the exact disjointness of triples in the limiting argument. The script tests the four-edge menus and affine bounds only. No human review or claim of priority is implied.

**Next step.** A sequence near the bound may have no pair in the indicated interval, or may realize all required extensions. Analyze the endpoint sizes $2,7/3$ and the smaller intersections supplied by the theorem. A general improvement below $5/6$ would need to handle these cases too.

## A prescribed intersection via shattered traces, 29 December 2026

[Paper](shattering/paper.pdf) · [Reproduction guide](shattering/README.md)

Suppose every $(k+r)$-set in an $n$-point ground set contains a member of a $k$-uniform family. For $m=n-k$, $0\le i<k$ and $d=k-i\le m$, the following condition suffices for two members to have intersection exactly $i$.

$$
\binom{m}{d}>\binom{k+r}{r}\sum_{a=0}^{r-1}\binom{m}{a}.
$$

Fixing an intersection and requesting a reply once can lose up to $r$ points. The remedy is to keep many first members available. Require these members to contain a fixed $i$-set and miss a fixed disjoint $d$-set. Averaging over both yields a link large enough to shatter some $r$-set by the Sauer–Shelah lemma. A member inside the union of the three sets can be chosen first. Its omissions from the fixed $i$-set are made up exactly by a trace. Lemma 3 proves the numerical condition for $i=\lfloor(k-r)/2\rfloor$ when $4m\ge3k+5r+2$ and $110r\le9k$.

For seven local edges this gives $\tau\le\lceil(n+2k+2)/5\rceil$ throughout $n\le163k/88$. Both the integer offset and the real additive error $6/5$ for this slope are optimal by the complete family on nine points with $k=5$. Compare [Srivastava, Theorem 9.6](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex) and his [nested construction](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/notes/NESTED_DUMP.md). A [limitation on short request strategies](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/notes/BARRIER.md) concerns a smaller allowed request size.

Two separate adversarial readings checked both the initial result and the enlarged range. The numerical check now includes the limiting ratio and a theorem instance with $k=1936$. The separate finite search constructs witnesses for all applicable cases in the stated small range and tests a two-point trace on 18 points. The next question is how to control several traces at once to reduce the loss from the third member. This work still leaves both unrestricted questions open.

The [sixth note's verification guide](sixth/README.md) also spells out the two sources of the bounds on $a$, the first block load in the lower gap proof and the distinction between the two orientations in the third note. These details leave the numerical certificates unchanged.

## Block profiles with occupancy at most 7/10, 29 December 2026

[Paper](seven-tenths/paper.pdf) · [Verification guide](seven-tenths/README.md)

For complete block profile families the sharp leading coefficient now holds with a cap of $7/10$ on the fraction in each block and $s=o(k)$ nonlight blocks. The precise hypotheses, including a version for density above $6/7$ in each class, are in Theorem 1. This extends [Osorio Oviedo's seven-edge bound at 67/100 occupancy](https://github.com/osvo/erdos-644-three-blocks/blob/d530ffd12dd67ba0d6aef52f5e0b1e4c458908b2/cap/cap644.tex) and uses the [integer Fano lemma](https://github.com/osvo/erdos-644-three-blocks/blob/af7ad4a9e9bd52f271ec91a11d7d71d00075d742/threeblocks.tex) from his earlier work.

The original attempt to enlarge the class kept the equal split of the last two budgets. A block with high occupancy in just one profile can already impose a large mandatory cost on a specific one of those queries. Charging both queries equally loses the saving from the occupancy cap. A search over intersecting triples of omitted positions suggested retaining six lines and removing the line on the second group of three rows. This produces a test in which interchanging the two profiles matters. The search used floating point and is unnecessary for the proof. Lemma 2 constructs the columns directly with integer counts.

The first query may still be too costly in the middle range. The second branch of Lemma 4 uses that very excess, reversing the input order for the new price. The [exact check](seven-tenths/check.py) computes all six rows of the vertex table. The [column constructor](seven-tenths/columns.py) checks concrete realizations. Two adversarial reviews identified a wrong transversal number in the lower example. Both checked the correction. These were AI reviews.

The next obstruction is that the high entry may exceed $7/10$ in some blocks. Even removing the cap would leave the separate issue of passing from full profile classes to arbitrary families. The [ordered-chain obstruction](chains/paper.pdf) limits one possible reduction. For arbitrary families the [sixth note](sixth/paper.pdf) still gives the best estimate proved in this repository.

## A bounded error for the cycle argument, 28 December 2026

The [addendum](cycle/bounded/paper.pdf) reduces the square-root error below to an absolute constant. In the anchored case without exceptional points, the additive term is at most 5 for $2d\ge10^{26}$. We retain the [finite formula](cycle/README.md) for smaller inputs. Two separate GPT-6 contexts reviewed the argument, including the explicit threshold.

A second moment alone leaves a square-root error. To localize the residual we use a test function with small Fourier support. Pointwise convergence at a fixed real parameter would leave an uncontrolled sum when the parameter depends on both sign vectors. Uniform estimates on a complex disc, followed by Cauchy's estimate and Parseval for each tensor power, give the needed uniformity. Bounding the second factor directly instead of dividing by the first permits a larger Fourier support. The [checks](cycle/bounded/check.py) separate exact arithmetic from sample quadrature.

The term $2d/3$ still requires control of the exterior of an anchor. The next structural question is whether, in a critical family, one can force an appropriate core or use edges far outside every such core to build a different set of seven witnesses.

## Two further results, 28 December 2026

**Three blocks.** Allowing all assignments of points to blocks improves on the single assignment tested below. The [proof](replies/paper.pdf) classifies two replies with prescribed trace sizes, including the boundary $a=3D>0$. At $k=59$, $p=23$ and $T=49$, tests I and II cover 84 and 106 triples with 64 in common, hence 126 in total. The [general solver](replies/four.py) gives minimum load 50 for $(u,v,z)=(0,0,7)$ in that model. A fixed choice of four edges can therefore obstruct this approach even when all fractional assignments are allowed.

For arbitrary replies to disjoint cuts at these parameters, Corollary 2 forces at least seven common points outside the two initial edges if $\tau>49$. A next step is to use this condition for many different choices of the cuts. A single observed overlap does not imply the simultaneous constraints needed to reduce the general bound.

**Almost cores.** The [path argument of F. Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/master/addenda/path.pdf), dated 22 December, already has exterior coefficient $3/4$ in the anchored case without exceptional points. This is stronger asymptotically in $d$ than the earlier comparison in the core section below. In the [cycle argument](cycle/paper.pdf), fixing both partitions without inspecting the replies can leave the two final unions unbalanced. The signed difference of their sizes is an inner product. A second inner product encodes the difference in slot counts. Choosing both partitions jointly gives coefficient $2/3$ for $d\le a/4$ with a square-root error. During review, collecting the terms of a fixed power before applying Parseval reduced the squared error in the sign lemma to $N+6$.

The [finite checks](cycle/check.py) include a pattern where both final unions have size $4d/3$. A better estimate from this scheme needs additional control of the four replies or a different way of excluding common exterior points. It remains to derive suitable cores in general or to use their failure to choose a stronger initial configuration.

Each paper was challenged in separate GPT-6 contexts. The written proofs stand independently of the computations. Neither paper settles the two questions above.

## Testing the 5/6 argument below its threshold, 28 December 2026

Two [reproducible experiments](sixth/README.md#experiments-below-the-56-bound) distinguish the limitations of individual calculations from the open problem. Merely making $K$ a variable in the numerical system gives feasible profiles for every $4\le K<6$. The [checker](sixth/check_rescaling.py) verifies this on two whole intervals by rational interpolation, with separate witnesses allowed at their common endpoint. The manuscript's transfer from families would also need a new argument below 6, as the calculation with test (S) in the linked discussion shows.

For two replies with equal trace sizes on each side, a [fixed three-block assignment](sixth/symmetric_replies.py) covers every hitting pair but stays within the trial load on just 50 of 2,744 overlap triples. For the other triples one can investigate masks chosen after the overlaps are known. Neither experiment gives a lower bound or changes the theorem.

## Accounting for exterior intersections, 28 December 2026

The [almost-core note](cores/paper.pdf) improves the coefficient of uncontrolled exterior points in [the anchored estimate (13)](https://erdosproblems.ai/wiki/research/erdos_644/almost_cores). We first tried to prescribe all seven Fano templates. The cost of the exterior across those templates was too large. Instead a second edge avoids half of the first core trace and a set $Y$ off the first edge. The third edge avoids the other half. It must also avoid the exterior intersection of the first two edges. Each point in that intersection lowers the size of their union, so one fewer point of $Y$ needs to be excluded. Three edges now suffice to fix the sizes of the last four queries.

Independent checks caught a mistake in an intermediate strengthening. The exclusion pair 23 for the third edge misses 14. The final exclusions are 13, 14 and 24. The larger halves of the classes go on the triangle 12, 13 and 23. The [diagnostics](cores/check.py) include a negative control for the failed choice. The [proof](cores/paper.tex) is independent of the finite experiments.

**Remaining obstruction.** In an edge-critical family the union of an edge and a minimum transversal of the other edges has the required size. It remains to control the exterior of such a union. It would suffice to find an edge for which every other edge has only $o(k)$ exterior points of degree above a threshold $D$ with $\log D=o(k)$. A bound on the average number of such points would leave exceptional edges uncontrolled.

## One reply with two forced intersections, 28 December 2026

The [sixth note](sixth/paper.pdf) reaches the left endpoint of the [interval of feasible numerical profiles](balances/BOUNDARY.md) for the fifth note. We found two changes that work together.

* Cutting the whole double $CE$ and parts of $BE$ and $BC$ leaves a reply $H$. Choose the surviving part of $BC$ inside $W$. Two separate applications of the seven-edge hypothesis force $|CH|>T-l$ and $|BH|>Q-r$ for that same $H$. The first bounds the amount of $H$ in $B\cup E\cup W$. The second bounds how much of this trace is outside $B$. The colour test yields condition (C9). For the second contact the initial five edges leave exactly two queries. Mixing the two local contradictions into one would use too many edges.
* In the pair test at index 1, a charge for the earlier edge's trace on the first double cancels against the actual overlap $h_1$. Replacing $h_1$ by zero before using the trace loses this saving. The third cut choice uses the resulting improvement together with the upper gap for intersections.
* The search included a separate comparison (J), two orders of the triple and five cut choices. Only the last cut with earlier edge $C$ occurs in the final derivation. The [short checker](sixth/short_check.py) uses the same [proof](sixth/certificate.txt) with just the needed 61 initial clauses. This is a dependency count for one derivation. Some arithmetic rows can occur as temporary literals without their original requirements being used.
* Separate GPT-6 contexts reconstructed the inequalities and assignments and attacked the rounding, strict endpoints, statement in Lean and proof replay. [Verification instructions](sixth/README.md) distinguish the written reduction, exact integer certificate, numerical Lean proof and diagnostic solver tests. No human review is claimed.

**Next step.** Lowering the coefficient changes the initial profile argument. In the scaling $K=k/N_*$ and $f=1$, the comparison $3Q-T\ge K+f$ used to exclude three large doubles fails for $K<6$. One would need to control those triples and also rederive the later inequalities. In the limit problem, the gap between the ordered-chain counterexamples and the largest possible transversal number still needs to be addressed.

## A two-sided trace estimate, 28 December 2026

The [fifth note](balances/paper.pdf) gives a self-contained derivation. A graph on the points records which pairs hit the chosen edges. If $s$ edges have empty common intersection, covering all such pairs with $7-s$ small blocks would contradict local two-coverability after taking one reply disjoint from each block. This accounting lets a separate argument use a reply without paying for every edge that helped choose it.

* We keep only two initial replies to a carefully chosen triple. Some earlier computations used many more. Reading the dependencies of the final empty clause removed entire queries, including the opposite orientation. The [certificate](balances/certificate.txt) uses 209 arithmetic conflicts and 65 steps of unit propagation.
* The first candidate query forced one of the last two loads below its direct threshold. This lost cases where both slightly exceeded it. For the new choice, an earlier edge bounds their simultaneous excesses, with a shared gain for any extra trace removed. Each remaining cut lies in an interval and the two cuts must sum to a prescribed amount. We test both upper endpoints together. The third choice redistributes some mass into a private part.
* [Crick](https://github.com/Keven-Crick/erdos644-r7-61-73-and-request-barriers) reports a Lean proof of $\lceil61k/73\rceil+1$ building on the [fourth note](cuts/paper.pdf). We adapt his grouped rounding to the new inequalities. Only one private count may be fractional. Rounding two double counts up and reserving the remaining budget for the third controls the sizes of two cuts together. A parity argument converts the three colour balances to an integer assignment even when the target balance is negative.
* The proof is over all positive integer ranks, including infinite families via finite witnesses. The numerical contradiction alone has been compiled in Lean. Three separate AI reviews examined the set-theoretic argument, the exact translation and the numerical Lean proof. One review found that a draft list of required products for C5 and C6 omitted two products already covered by the proposed masks. The [corrected list](balances/responses.tex) is checked against all allowed incidence types.

**Failure of simple parameter tuning.** A solver produced two rational vectors which [certify a whole interval](balances/BOUNDARY.md) of feasible numerical profiles. Each clause has a fixed literal true at the lower endpoint and true at the upper endpoint after closing strict inequalities. This proves feasibility by interpolation up to the open endpoint, even with the auxiliaries for the minima. The profiles are not known to be realizable by families.

**Next step proposed at the fifth note.** In the pair test for the first colour, bound the part of the earlier trace left inside the next reply by its actual contact with the first double. This can save mass after cancellation. A second difficulty occurs when the lower endpoint of the first cut exceeds the cap needed for the intersection gap. A useful test would use another earlier edge just in this regime. For convergence the next question remains whether nearly extremal families admit a replacement by shifted families preserving their rank and transversal number up to sublinear errors.

## Convergence and ordered chains, 28 December 2026

The [chain construction](chains/paper.pdf) addresses a possible approach to the second question. [Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/tree/8fe246f3ae9f563ec87a366e42da72de3b3115da/amplification) proves a conditional amplification result for nearly extremal families shifted within a sublinear number of chains. Can we always order the points and add all missing shifts to a family with linear transversal number, possibly after removing a subfamily with small transversal number?

* This completion is impossible in general, even with relative density $\exp(-o(n))$ in every uniform layer after a small vertex deletion. A single surviving edge can be shifted in $v=q^2+q+1$ ways to produce a violation of $P_v$, yet the initial family has $P_{(q+1)^2}$. Here $q$ is any fixed prime power. The example for $q=2$ applies to seven, eight and nine edges.
* Samples attached to vertices of [a digraph of large girth](https://arxiv.org/abs/1504.03602) allow one edge in every short list to have much greater density on its own sample than is required of the other edges there. This ensures a common point. The small number of samples damaged by a prescribed vertex deletion can all be excluded from a single edge's tests. The order of the digraph is fixed while enlarging the ground set. Only then do the relative sample sizes tend to zero.
* A fresh GPT-6 context reviewed the quantifiers, external graph theorem, sampling estimates and movements. It checked the projective-plane intersection counts independently. The [finite tests](chains/README.md) include all five-block count sequences in the seven-edge example.
* The examples have $\tau\le\lceil k/q\rceil$. They leave the conditional amplification approach open for nearly extremal families. The next question is whether one can force larger transversals by using several blocks with different required densities, and what restrictions a source in the directed graph imposes on these densities.

## Fourth note. Two choices of an earlier edge

The [fourth paper](cuts/paper.pdf) lowers the coefficient by $11/5840$. At $k=730$ the new estimate is 612. The third note remains useful for smaller $k$. The remaining gap between the leading coefficients is $25/292$.

* Restricting the reply on just one pair of the minimizing triple was insufficient. The new choice also spends exactly $r-Q/2$ in a second intersection before rounding. This leaves an upper bound $Q/2$ on the resulting contact. A further query gives a new pair of inequalities in Lemma 11.
* In Lemma 14 the earlier edge can be either $R$ or $C$. Its intersection with the first anchor is small. A later reply must miss that intersection and use part of its size outside the union of the three anchors. A failure of a colour inequality gives a second use of the same contact. Cutting private regions as well as doubles makes both uses possible.
* A preliminary search mistranslated $A\lor(B\land C)$ as $B\lor(A\land C)$. Correcting the translation removed an apparent contradiction. The proof here uses a second choice of the earlier edge and both genuine clauses $A\lor B$ and $A\lor C$, beside the independent first alternative in the lemma. For the last two alternatives take $A$ to mean $e_*\le0$. The check against a direct Boolean expression is repeated locally in all twelve cases.
* Rounding four nonintegral cuts up can overshoot the allowance by one. The correction chooses a double whose index differs from the fractional private region. The [exact check](cuts/rounding.py) includes both choices when the smallest eligible fractional parts agree.
* The [guide](cuts/README.md) records two reconstructions of the integer proof, two additional SAT runs, a direct formulation with 169 real predicates, a local comparison and the Lean verification of the numerical step. A separate GPT-6 context also caught the scope of the product claim in the earlier static test. The [correction](README.md#correction-to-the-first-three-notes-28-december-2026) restricts it to the relevant pairs. No previous numerical bound changes.

**Next step.** Test which further incidence constraints on a triple and two earlier edges can rule out the real profiles surviving near $5/6$. A feasible profile in this relaxation would not give a family. The general limit problem also requires a way to increase uniformity without losing the two-point condition or a positive fraction of the transversal number.

## Third note. Retaining the earlier reply

The [third paper](seven/paper.pdf) proves $\tau\le\lceil 67k/80\rceil+1$ for every $k\ge1$. The argument uses the earlier constant $346/413$ only for comparison. At $k=80$ the bound becomes 68 in place of 69.

* The limiting segment for the second paper showed that further information was needed. Retaining the entire intersection $BR$ in each comparison row gives two independent tests. Section 7 marks the point classes on $R$ to obtain seven price inequalities. It then uses a new query which includes $BR$ and prioritizes $ERW$. The lower bound on $RH$ forces part of the new edge outside the union of the three reference edges.
* Three cuts rounded upward can exceed the budget by one. The first cut absorbs the correction. Its minimum of $k/4$ before rounding gives a linear slack estimate for $k\ge43$. A separate count of the possible initial triples handles all smaller values. Ignoring the constraint involving $z$ would leave an apparent exception at $k=11$.
* In exploratory searches a preliminary routine omitted private point classes from an intersection size. A second accepted a trial point on the wrong side of a strict constraint. Correcting those two routines removed false suggestions. Their output is not an input to either verifier. The published argument specifies the point classes and strict inequalities explicitly.
* An independent GPT-6 context attempted refutation of the four LaTeX files. It checked the assignments and both ten-ray tables, the exceptional rounding and the small cases. Its [independent verifier](seven/independent_check.py) reconstructed the numerical system and replayed the certificate. The 480 primitive rows and 360 clauses agree in order with the main encoding. No unresolved mathematical objection remained in that review.
* An additional direct formulation uses 121 predicates on the 34 geometric coordinates. Their equivalence to the implemented groups is checked locally. A separate GPT-6 context audited the formal translation to 155 Lean fields. Regeneration reproduced the entire 1,627-line certificate byte for byte. The [guide](seven/README.md) distinguishes these tests, the proof by integer combinations and the Lean argument from the written combinatorial deductions.

As of 27 December 2026, [Osorio Oviedo](https://github.com/osvo/erdos-644-three-blocks/tree/main/offsets) reports $57/68$, greater by $1/1360$. [Crick's companion repository](https://github.com/Keven-Crick/erdos-644-two-beyond-three-quarters) flags a gap in the treatment of partial avoidance in the announced $499/595$ derivation. The constructions here arrange disjoint traces before using the two-reply comparisons. No priority claim is made.

The remaining coefficient gap for seven edges is $7/80$. One direction is to work directly with the seven rows of a Fano-plane obstruction and search for exchanges involving more than one row at a time. For the existence of limits the amplification of families with few ordered chains by [Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-ordered-chains-lean) leaves open the treatment of arbitrary families.

## Seven ninths for eight local edges

The [eight-edge note](eight/paper.pdf) proves $f(k,8)\le\lfloor7k/9\rfloor+2$ for all positive integers $k$. With exactly eight distinct edges in the test use the maximum with 7. The result concerns the parameter $r=8$ and leaves the two questions above open.

[Lopez](https://github.com/Javilop/erdos-644-local-transversals) supplies a two-class strategy and the first two mask lists, extending [Crick](https://doi.org/10.5281/zenodo.25379820). The bound $34/43$ from that work is larger by $5/387$. For finite sizes one may also take the minimum with [Moreno Ruiz's](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/f68ffe4219ac92bb4cdc1deabe90e2499305ba25/eight.tex) $\lceil4k/5\rceil$ for $k\ge2$.

Three checks changed the proof during review.

* A previous approach added three ceiling errors to the query costs. Its proposed transitivity query can exceed the budget at $k=6,10$. The new query uses the exact number of remaining slots. The only small cases in its arithmetic proof are $k=3,4,5,6$.
* A first attempt to use triples with a nonempty common intersection could miss a partner outside the union. Putting the common point in every block would still permit all replies to contain an outside point. Lemmas 5 and 6 now construct a fourth edge that misses the common part. Only after this step do we cover pairs, including those with an endpoint on that fourth edge alone.
* In the final class argument, $\tau(\mathcal B)-1$ might exceed the size of the intersection from which a cut is made. For example all 81-subsets of 122 points have transversal number 42, with minimum pair intersection 40. They satisfy $P_8$ since eight complements cannot cover all pairs. The cap $n=\min(\tau(\mathcal B)-1,c)$ loses less than one normalized unit, which the selection of the fifth edge can afford.

The original verifier and an independently written [audit](eight/audit.py) check all 22 vertices, all 95 mask pairs for the three-edge certificates, 66 choices for four edges and 137 for five. The audit includes exact linear elimination of the obstructions to both block orders and 384,857 discrete tests of the subset sizes through $k=500$. The finite tests supplement the proof. Separate GPT-6 contexts reviewed and helped repair the argument. A further context checked the corrected manuscript and its tables from scratch.

The next step for this method is to reduce the number of blocks used after selecting four edges. With $P_7$ only three blocks remain, and the four-block assignments in Lemmas 5 and 6 do not suffice. The proof of the bound for $P_7$ below uses a different reduction.

## The case of eight prescribed edges

The [companion paper](obstruction/paper.pdf) starts from the eight-edge example in [Six row exchanges](https://erdosproblems.ai/wiki/research/erdos_644/six_row_exchanges), equations (8)–(11). These edges illustrate why minimizing the set of endpoints that can occur in two-point covers of six rows is insufficient by itself. A family containing this example, with $P_7$ and rank at most $7a$, satisfies $13\tau\le68a+6$. This improves the preceding $(37a+3)/7$ upper bound by $(5a-3)/91$ before taking floors. The argument keeps a remainder in the estimate for the first new edge. A second edge chosen after excluding just one of the two sets intersects the first in at least $t-2a$ points, where $t=\tau$. Bounding that overlap from above gives the result.

The [diagnostic script](obstruction/check.py) checks all 105 unordered pairs of labels, the two sets of compulsory hits, the level counts and the affine inequalities. The proof in the paper does not need these checks. A separate GPT-6 context checked both proofs and identified equality cases in Lemma 2. [Obstruction.lean](obstruction/Obstruction.lean) proves Theorem 1 of the companion paper from the initial hypotheses. The kernel reported only the three standard axioms. The weighted lemma and its corollary are separate written proofs. A possible next step is to find two small sets whose deletion leaves three-wise intersecting families in a more general obstruction, with the bounds on the second and third levels from Corollary 3. No such extraction for arbitrary $P_7$ families is known to us.

A separate exploration with five blocks gave a proof of $\lceil4k/5\rceil$ for $P_8$ when $k\ge2$. The bound is already in [Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/main/eight.tex) and [Lopez](https://github.com/Javilop/erdos-644-local-transversals) reports a better leading coefficient of $34/43$. We exclude that result from the claims here.

## Second note

The [derivation of the second bound](supplement/paper.pdf) uses additional restrictions on intersection sizes. The [first note](paper.pdf) gives $\lceil31k/37\rceil+1$. The second note improves its leading coefficient by $1/15281$. The first strict improvement of the integer ceiling occurs at $k=413$.

1. Repeating a query with two caps on the same pair of edges, giving priority in the second query to the first reply's points, tightens the lower gap in Lemma 6. The new upper bound on the smaller intersections is $134-(U-M)_+$.
2. In Lemma 10 the cases for a small trace now use row III as well as row II. This permits $c_0=Q-p$. For larger traces the extra assignment IV gives a different capacity bound.
3. An experimental version of the colour test used $S_0+2\epsilon\le y$ in place of $134+2\epsilon\le y$. This only controls the total and need not bound a pair of positive demands. We dropped the experimental claim and kept the stronger hypothesis. The displayed calculation in Section 7 explains the difference.
4. Lemma 13 uses the upper gap on three edges at once. The integer construction first used the largest double for the entire correction, which needed a separate argument at small sizes. During review we replaced it with an allocation of the correction among three doubles and their opposite private parts. This works for every size.
5. The proof generator reproduced all 1,177 lines of the new certificate byte for byte. A separate GPT-6 context attempted refutation and checked the final version. It found no unresolved objection. The [review guide](supplement/README.md) includes the scripts for the separate model, local equivalence comparisons, arithmetic checks, incidence enumeration and replay.

### Kernel verification of the fixed system

The [Lean proof](lean/README.md) establishes the contradiction over real numbers at fixed $K=413$. The [statement](lean/Statement.lean) has 34 free real parameters, 57 minima and 27 disjunctions defined from them. Its 179 fields split the conjunctions in a different way from the 139 direct predicates in the Z3 diagnostic. Lean verifies the transfer to the clause system and both arithmetic and logical parts of the certificate. The final axiom reports use `propext`, `Classical.choice` and `Quot.sound`.

A separate GPT-6 context performed an adversarial review of this addition. Its [independent transcription](lean/audit.py) matches the 179 fields, checks all 604 positive scale factors and replays the certificate. The numerical interval with variable $K$ and the deductions in the paper that lead to the fixed system remain outside the scope of the Lean proof.

### Limitation and next step

With $f=67$ fixed, the [exact limiting segment](supplement/endpoints.json) satisfies the numerical relaxation for every $412.9999\le K<413$. Changing the parameter alone cannot yield a strictly better local slope with these inequalities. This does not construct a family. The missing step is to force further constraints on the same replies. One direction is to choose a new query along a portion common to two comparison replies and bound its intersections with both.

## Starting points

- [Fon-Der-Flaass, Kostochka and Woodall](https://doi.org/10.1016/S0012-365X(99)00114-4) establish the classical seven-edge upper bound with leading coefficient $7/8$.
- [Xiang](https://github.com/xccElephant/erdos-644-transversal-bounds), [Crick](https://github.com/Keven-Crick/erdos-644-property-7-2-upper-bound), [Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/main/refined.tex) and [Lopez](https://github.com/Javilop/erdos-644-local-transversals) develop computational bounds. We use the good-triple method, the minimum-middle argument, sparse rounding, specific earlier covers and the colour criterion, giving proofs with the constants used here.
- The [December 25 manuscript by Crick](https://github.com/Keven-Crick/erdos-644-r7-499-595-upper-bound) reports $499/595$ and gives an upper gap for intersections. The proof here uses that observation and a test for a triple containing a large intersection. It gives an explicit rounding extension of the gap. It never assumes the reported bound.

## First note and how its argument evolved

1. **Fixed blocks alone.** A search among masks for a four-edge configuration suggested the seven classes in Proposition 6. Enumeration of the ten price directions checks the load test. Even after adding the other reductions, retaining just this static test in place of each instance of the disjunction in Section 4 leaves a feasible numerical system. Run `python static_only.py` for the exact point [static_only.json](static_only.json). The original system rejects it at clauses 240 and 489. It is a witness about the power of the inequalities, with no claim of realizability by edges.
2. **Another reply.** In Proposition 7 one of the three blocks obtains a new edge, which dictates the other two blocks. An early total-load estimate omitted the case when the first query runs beyond the common intersection. The maximum in the proof and both final inequalities cover that case.
3. **Coordinated restrictions.** A point shared by the two replies on the first double can complete a pair with any point of the opposite double. We require actual disjointness. On the other double, nesting the allowed traces for two replies gives two different union bounds. A further two-block comparison keeps the common part of an exterior trace fixed and divides its remainder.
4. **Rounding.** Treating the last two pieces of the final query as independent ceilings after a strict cut gives an additive 2. The final proof uses an integer capacity in Lemma 4, extends the gap up to $U^+$ and spends one shared budget. In the case $M>U$ the second test follows from the first without another query. The resulting additive term is 1.

## Evidence for the first note

The independent adversarial reading was done by a separate GPT-6 context. It reconstructed the clauses, checked the certificate with another integer implementation and reviewed the final rounded proof. All objections raised in that review have been addressed. This is an internal AI review. External review of the reduction and its encoding remains important.

The supplied generator reproduced the same 1,408 certificate lines locally. The arithmetic proof is over a continuum of real solutions. As separate diagnostics, `masks.py` checks 400 ordered pair and mask choices across 16 assignments. At the default limit `rounding.py` checks 922,127 integer profiles, 10,451,595 choices for the shift (including the relaxed endpoint) and 4,580,684 budgets. Of the latter, 108,976 would use an extra point under independent ceilings.

## Questions raised by the first note

Test whether the comparison replies for the three rows can be constrained jointly. At present each row introduces its own six variables, and most correlations between distinct rows are discarded. A useful next test would force an intersection between two of those replies, then bound it from above using a query that omits parts of both. The seven-edge count must be checked separately for each proposed contradiction. This would add information beyond changing the numerical threshold of the current relaxation.
