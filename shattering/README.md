# Shattered traces and transversals of seven sets

**Partial result for [Erdős problem 644](https://www.erdosproblems.com/644), 29 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Integer checks](check.py) · [Finite search](traces.py) · [Research record](../RESEARCH.md)

For a family of $k$-sets on $n\le 163k/88$ points in which any seven members can be met by two points,

$$
\tau\le\left\lceil\frac{n+2k+2}{5}\right\rceil .
$$

This holds for both conventions about repeated members. The 2 is optimal among integer constants in this numerator. All 5-sets on nine points provide the example. With $s=n-7k/4$ this gives $3k/4+s/5+6/5$, with optimal real additive error for that slope. This leaves an error linear in $k$ for fixed $n/k>7/4$.

## How to read the proof

Lemma 2 works without the seven-member condition. If every $(k+r)$-set contains a member, a binomial inequality guarantees a pair of members with exactly the prescribed intersection size $i$. Select a set $I$ of size $i$ to be contained and a disjoint set $Q$ of size $k-i$ to be avoided. After erasing $I$, one such family realizes every trace on some $r$-set $D$. Choose a member inside $I\cup Q\cup D$ first. Its omissions from $I$ can then be compensated exactly by the second member's trace on $D$.

Lemma 3 proves the inequality for $i=\lfloor(k-r)/2\rfloor$ in the range we need. Its estimate uses an integral with a telescoping correction. The last step puts a third member inside the symmetric difference and uses four sets of even parity to cover all transversal pairs. The reduction and earlier results for comparison are due to [Aarush Srivastava](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex). The paper gives the details, including the integer rounding.

## Reproduction

Run in this directory with Python 3.10 or later, standard library only.

~~~sh
python -IB -S check.py
python -IB -S traces.py
~~~

Expected output follows.

~~~text
103/100 < exp(440 F(9/110)) < 104/100
k <= 500, 107000 parameter pairs, 12626 link checks
Boundary checks passed for (k,r) = (110,9) and (1936,158)
u <= 80, 91881 ordered partitions
Sharpness example, incompatible intersection counts 9 > 6
67904 families in range, 11615 applicable instances, 24164 trace choices
Two-point trace on 18 points, 36 choices
No pair cover by seven 4-blocks on nine points, 14158 search nodes
~~~

The first program checks the powers in Lemma 3 exactly. It also checks the parameters and parity partitions within the stated finite ranges, the entropy endpoint $r/k=9/110$ and a theorem instance with $r/k>51/625$. The second program considers each ground set size up to six and positive $k\le n$ with at most fifteen possible $k$-sets. Whenever the numerical criterion and the covering condition hold, it constructs a suitable link, a shattered set and the witnesses of Lemma 2. A separate example on 18 points exercises a two-point shattered set. Finally it checks the sharpness example separately by a branch search over blocks of size four. These finite searches supplement the proof for all $k$.

To typeset the note, run `tectonic paper.tex`.

## Credit and review

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed the mathematical argument, experiments, manuscript and code. Two separate GPT-6 contexts reviewed the proof adversarially. The revisions extend the range from $463/250$ to $163/88$, simplify the parity argument, remove an unnecessary exception for small families and clarify the comparison with request strategies. Independent human review is outstanding.
