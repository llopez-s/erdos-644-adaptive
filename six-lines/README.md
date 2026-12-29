# Six lines in a seven-set obstruction

[Four-page paper](paper.pdf) · [LaTeX](paper.tex) · [Finite checks](check.py) · [Main problem](https://www.erdosproblems.com/644)

A point has an omission set consisting of the indices of the members that miss it. A bad list of seven members is one with no transversal of size at most two. The paper proves two sharp restrictions on the omission sets of a bad list. Sizes of the seven members may differ, with $k$ a lower bound and $n$ the size of their union.

| Range | Necessary conclusion | Example at the boundary |
| --- | --- | --- |
| $n<15k/8$ | At least six lines of one Fano plane occur as exact omission sets. | For $n=15m$, $k=8m$, at most four lines occur in any plane. |
| $n\le11k/6$ | Each omission set contains a line of a single common plane. | For $n=11m+2$, $k=6m+1$, even the excess $6n-11k=1$ permits failure. |

Here $m$ is any positive integer. The examples concern bad seven-tuples. They are outside the local hypothesis of the Erdős problem.

## Comparison

[Srivastava, Theorem 3.1](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/reports/PAPER.tex#L170-L199) gives the Fano conclusion for $n<11k/6$ with a computer-assisted proof and reports $15/8$ as the next value of the linear program. Our proof uses neither enumeration nor a linear programming oracle. We make no priority claim.

On page 3, if $G$ is the number of omission sets of size at least four, counting incidences gives $3n+G\le6D+d_i$. Thus $t_i\ge d_i-G$ and $T=n-G$. With a single full matching, the remaining used edges are drawn from two other matchings, at most one per matching. They can all be named $ac,ad$ after relabelling. The weights on all triples include the triples entirely on the four high labels.

## Reproduce

From this directory, with Python 3.10 or later and the standard library, run

```sh
python -IB -S -X utf8 check.py
```

* The first check builds the two boundary examples and compares their supports with all 30 labelled Fano planes. It also checks the sizes of the second construction for $1\le m\le100$.
* The matching check covers all $18^3=5832$ compatible assignments of subsets of three colours to the six pairs. In 1,996 assignments a colour is missing. In 3,830 a direct weight test excludes the assignment. The six remaining assignments are the six permutations of the three colours on the three perfect matchings. These alternative weights give every allowed omission set at least $7/15$ of the total mass, in contradiction with $(n-k)/n<7/15$ in the excluded cases.
* The last check enumerates all 1,278,686 intersecting systems of triples, including the empty system. Exactly the 30 planes pass all conditions of Lemma 2.

These are checks on the proof. Neither theorem depends on running them.

## Credit

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed and wrote the mathematics, code and article. Two separate GPT-6 contexts attempted to refute the proof, contributed improvements including the first boundary example and checked the revised manuscript. No independent human review is implied.
