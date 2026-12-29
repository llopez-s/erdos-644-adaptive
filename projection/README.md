# Projected traces and prescribed intersections

**Partial result for [Erdős problem 644](https://www.erdosproblems.com/644), 29 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact arithmetic](check.py) · [Trace construction](traces.py) · [Research record](../RESEARCH.md)

For a family of $k$-sets on $n\le179k/96$ points in which any seven members can be hit by two points,

$$
\tau\le\left\lceil\frac{n+2k+2}{5}\right\rceil .
$$

This extends the range $n\le163k/88$ of [Shattered traces](../shattering/paper.pdf) at the same slope and sharp additive constant. Both conventions about repeated members are covered. At $k=9600$ and $n=17900$ this gives 7421. It leaves a linear error over $3k/4$ whenever $n/k$ exceeds $7/4$ by a fixed positive quantity.

## Why the projection helps

If every $(k+r)$-set contains a member, fix one such member for each set. For the target intersection $i$, partition the points into parts of sizes $i,k-i,t,M=n-k-t$. We count distinct traces on the last part from members containing the first and avoiding the second.

The third part can absorb all $r$ omissions from a witness. This gains the factor $\binom tr$ in the count while reducing the dimension of the trace problem. If the count exceeds the Sauer–Shelah threshold at $r$, the shattered set allows the intersection with another member to be adjusted exactly. The lemma does not require the seven-member condition.

## Checks

Use Python 3.10 or later with only its standard library in this directory.

~~~sh
python -IB -S check.py
python -IB -S traces.py
~~~

All size parameters are integers. At $r=0$ the lower tail is empty and the shattered set is the empty set. In Lemma 2, once $U$ is fixed, each possible $T\subseteq U$ extends to the same number of outcomes, namely $\binom{k+r-t}{i}\binom{n-k-r}{d}$. The scale of 480 in the entropy calculation clears denominators. It is separate from the finite instances used for the parameter tests.

The first script compares integer powers for the two analytic margins and the rounding error. It checks all 108541 parameter pairs in range up to $k=500$ and the endpoints at $k=960,1920,9600$. At each of the three larger examples the earlier sufficient condition fails while the new one holds.

The second script enumerates all 5040 partition and trace choices for a fixed covering family on eight points. Exactly 2520 absorb every omission, with 3456 projected hits in total. It then tests 5780 choices in a four-point shattering example with $n=41,k=15,i=1,r=4,t=10$. The earlier count is $9657700<11441952$. The projected count is $2702700>2701572$.

The proof of the full range is analytic. These finite computations also test the combinatorial construction and do not replace the proof. To build the PDF use Tectonic.

~~~sh
tectonic paper.tex
~~~
