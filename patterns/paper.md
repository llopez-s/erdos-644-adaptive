# Random covers and seven simultaneous edges

Erdős problem 644 · 29 December 2026
Project directed by Lidia López Sanz. Mathematics and code by OpenAI Codex (GPT-6).

The [density paper](../resampling/paper.pdf) builds families that satisfy all its numerical inequalities but violate the seven-edge condition. It adds seven prescribed edges to certify the violation. Here we show what happens **without** those additions. With high probability the random part already contains exponentially many violations, with no edge used twice. We give the exponential threshold for one particular type of violation. This does not resolve either question of Erdős 644.

## The pattern and the threshold

Use seven labels, the nonzero vectors of $\mathbb F_2^3$. A line is a triple summing to zero. A Fano witness is an ordered list of seven distinct $k$-sets, indexed by these labels, in which the indices of sets containing any one ground point contain no line. At each point the omitted indices contain a line. Indeed if neither side of a bipartition contained a line, counting pairs within the two classes would give seven instead of at least nine. Any two lines meet. Hence any two ground points miss some common member of the list.

Let $\mathcal C$ be the line-free subsets of the labels, including the empty set. Their enumerator is

$$
 f(x)=1+7x+21x^2+28x^3+7x^4 .
$$

Indeed each is contained in the complement of a line, every such complement is line-free and there are seven distinct complements. Take $k$ through multiples of four and $7k/4\le n\le2k$, with $n/k\to v$. Write $H$ for entropy with natural logarithms and put

$$
 c(v)=\frac{v}{7}\max\{H(P):P\text{ a law on }\mathcal C,\ \mathbb E_P|C|=7/v\}.
$$

**Theorem.** Select $k$-sets independently with probability $p>0$ among a predetermined collection of eligible sets. Suppose that a fraction at least $6/7+\eta$ of all $k$-sets on $n$ points are eligible for a fixed $\eta>0$. For every fixed $\epsilon>0$ the following statements hold.

* If $-\log p\ge (c(v)+\epsilon)k$, the probability of a Fano witness tends to zero.
* If $-\log p\le (c(v)-\epsilon)k$, the probability of a Fano witness tends to one.

The upper side concerns this pattern only. Other ways of violating the seven-edge condition need not have the same threshold. Eligibility must be fixed before sampling.

### Proof

A list of the indicated form gives a word of length $n$ over $\mathcal C$, recording which of the seven sets contain each point. Its symbol frequencies have mean size $7k/n$. There are at most $(n+1)^{64}$ frequency tables. A table with empirical law $Q$ gives at most $\exp(nH(Q))$ words, by the multinomial theorem. By compactness and continuity, the largest $nH(Q)$ is at most $7kc(v)+o(k)$. Each eligible list with distinct entries occurs with probability $p^7$. This proves the first assertion by a union bound.

For $v>7/4$ take a law with probabilities $x^{|C|}/f(x)$ per symbol, where $x>0$ solves $xf'(x)/f(x)=7/v$. The mean increases from zero to four since its derivative with respect to $\log x$ is the positive variance. This law attains the maximum by nonnegativity of relative entropy. For $v=7/4$ the maximum is attained by the uniform law on the seven symbols of size four.

Use a single frequency table invariant under the invertible linear maps of $\mathbb F_2^3$, with every row of size $k$ and frequencies tending to that maximizing law. For $v>7/4$, round down the expected counts of symbols of sizes two through four, taking the same count for each symbol of a given size. All rows have the same deficit by transitivity. Fill each deficit with singleton symbols and the remaining places with empty symbols. These counts differ from the desired values by $o(n)$ and are nonnegative for large $k$ because the limiting probabilities are positive. At $v=7/4$, use $k/4$ copies of each complement of a line and fill with empty symbols. In both cases the complements distinguish all labels, so the seven sets are distinct.

Write $N$ for the number of words with this table. Stirling's formula gives $\log N=7kc(v)+o(k)$. Under the uniform law on these words each row is uniform on the $k$-sets by symmetry of ground points. Thus at least a fraction $7\eta$ of words have all seven rows eligible, by a union bound.

For any $s$ specified rows the projection of a uniform word is uniform on the words with the projected table. Indeed the action of permuting the $n$ points is transitive on that table. The number of possible projections is at least $N^{s/7}$. To see this, take the orbit of the $s$ labels under invertible linear maps. Every label belongs to the same number of images, and all image projections have the same entropy. The sum of their entropies is at least the number of images containing one label times $\log N$. This follows by the entropy chain rule in a fixed row order since conditioning on only the preceding rows of an image leaves at least as much entropy as conditioning on all preceding rows.

Let $Z$ count present eligible words. Given one word, the number of words sharing exactly $s\ge1$ of its sets is at most

$$
 \binom7s^2 s!\,N^{1-s/7}.
$$

Choose the positions in the two words and a bijection. The projection estimate bounds the number of completions even before imposing eligibility. This counts shared **sets**, with no requirement that their labels agree. Words sharing no set have independent indicators. Since $\mathbb E Z\ge7\eta Np^7$, we obtain

$$
 \frac{\operatorname{Var}Z}{(\mathbb E Z)^2}
 \le (7\eta)^{-2}
 \sum_{s=1}^7\binom7s^2s!\,(N^{1/7}p)^{-s}.
$$

In the second range this tends to zero. Chebyshev's inequality completes the proof.

## Application to the covering construction

**Corollary.** For the parameters of Theorem 5 of the [density paper](../resampling/paper.pdf), keep only the independent random part of its construction. With probability tending to one there are at least $\lfloor\exp(k/10)\rfloor$ Fano witnesses with pairwise disjoint sets of edges. Simultaneously, the transversal number equals the prescribed $b_0$ and all the numerical block and cube bounds of that paper hold.

**Proof.** Write $r=n-b_0$. The ineligible sets are all $k$-subsets of one fixed $r$-set, a fraction at most $(r/n)^k\le(5/7)^k$. The selection probability is $p=4k/\binom rk$. Take any subsequence along which $n/k\to v$ and put $a=v-7/4$. Since $b_0\ge3k/4$, Stirling's formula gives

$$
 \limsup \frac{-\log p}{k}
 \le h(a)=(1+a)\log(1+a)-a\log a
$$

with $0\log0=0$. On $\mathcal C$ distribute mass $(4v-7)/v$ uniformly among the 28 triples and the rest uniformly among the seven quadruples. The mean is $7/v$. Dropping the entropy of the choice of size gives

$$
 c(v)-h(a)\ge
 \frac{v\log7+(4v-7)\log4}{7}-h(a)>0.12.
$$

Indeed the right side before the last inequality decreases on $0\le a\le1/4$, since $h'(a)\ge\log5>(\log7+4\log4)/7$ in the interior. At the endpoint its value is $(2\log7+\log4)/7-h(1/4)>0.12$.

Independently give each selected edge a uniform color among $2\lfloor\exp(k/10)\rfloor$ colors. For each fixed color the sampling is independent across edges and the extra cost in the exponent per $k$ is $1/10+o(1)$. By the theorem the expected fraction of colors without a witness tends to zero. By Markov's inequality at least half the colors have a witness with probability tending to one. The argument works along every convergent subsequence of ratios, hence for the full range. The covering and simultaneous probability estimates in Section 5 of the density paper already hold before adding prescribed edges. Intersect these events of probability tending to one. This proves the corollary.

In particular, even deleting fewer than $\lfloor\exp(k/10)\rfloor$ edges after seeing the random sample cannot produce the seven-edge condition with high probability. The argument makes no assertion about every deterministic covering or about the transversal number after such deletions.
