# Seven-edge transversals at seven-tenths occupancy

**Partial result for [Erdős problem 644](https://www.erdosproblems.com/644), 29 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Costs](check.py) · [Column construction](columns.py) · [Research record](../RESEARCH.md)

Consider a partition of a finite ground set. A profile specifies how many points an edge uses from each block. Take all sets with any listed profile, or retain more than six sevenths of each class. Suppose each edge has size $k$, any seven or fewer have a two-point transversal and every profile uses at most $7/10$ of each block. Then

$$
\tau\le\lfloor 3k/4\rfloor+2s.
$$

Here $s$ counts all blocks except those in which every profile uses at most half the points and, when there are two points, uses neither. Consequently the leading coefficient is sharp for $s=o(k)$. The theorem extends [Osorio Oviedo's cap of 67/100](https://github.com/osvo/erdos-644-three-blocks/blob/d530ffd12dd67ba0d6aef52f5e0b1e4c458908b2/cap/cap644.tex) at the same additive cost. Both unrestricted questions remain open in this work.

## How the proof works

Use three copies each of two profiles and a seventh row. In a Fano plane on these seven positions, remove one of the forbidden triples. This makes an additional three-row support available. The new construction assigns the other six omitted triples in three groups, with an integer rule for selecting the positions of the seventh row. It gives a cost test that changes when the profiles are exchanged.

Choose the initial profile by a piecewise linear function. The cost of the next query decides which order of the test to use. The resulting inequalities make the final pair of queries affordable. The paper states the two local realization results used from earlier work and links to their proofs.

## Reproduction

Run in this directory with Python 3.10 or later. No outside packages are required.

~~~sh
python -IB -S check.py
python -IB -S columns.py
python -IB -S columns.py 50
~~~

The first command verifies the two continuous inequalities by exact rational arithmetic after the convexity reduction in Section 4. Each line gives the case, the policy row, its number of vertices and the minimum margin away from the origin.

~~~text
I 1 11 47/680
I 2 13 333/400
I 3 11 1/25
II 1 6 11/10
II 2 6 1/10
II 3 4 0
Both cost inequalities passed.
~~~

The other two commands verify the allowed supports and construct actual columns for all the integer inputs covered by Lemma 2 through the stated size. They check the row counts after deleting excess incidences and test the maximum count allowed by the price rule. These are finite tests. The proof of Lemma 2 works for arbitrary block size.

| Maximum block size | Realizations | Ordered input pairs for the price rule |
| ---: | ---: | ---: |
| 28 | 57,911 | 4,071 |
| 50 | 550,571 | 21,931 |

To build the paper, run `tectonic paper.tex` in this directory.

## Credit and review

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed the mathematical argument, experiments, manuscript and code. Two separate GPT-6 contexts reviewed the argument adversarially, recomputed the costs and checked the cited local lemmas. They found an incorrect value in the example of sharpness. The corrected value is $\lceil 7k/4\rceil-k=\lceil 3k/4\rceil$. Both reviewers checked the correction. Independent human review is outstanding.
