# Simultaneous traces and the excess over seven quarters

[Ten-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py)

Let $P_7$ mean that every seven members of a family of $k$-sets admit a transversal of at most two points. Theorem 1 bounds the cost of the excess $n-7k/4$ in an upper bound on the transversal number of the whole family.

| Range | Coefficient of the excess |
| --- | --- |
| $n\le (7/4+\eta)k$, where $\eta>0$ depends on $\varepsilon>0$ | $1/(9+4\sqrt{2})+\varepsilon$ |
| $n\le 7k/4+K$, for each fixed $K>0$ | $1/15$ |

Both assertions are for sufficiently large $k$. The paper gives the precise rounding and the alternative term $\lfloor(3k+5)/4\rfloor$. For $k=4a+3,\ n=7a+16$ the new integer estimate gives $\tau\le 3a+3$ for all large $a$. The previous estimate gave $3a+4$.

## How to read the proof

Start with the restriction on abundant pairs in [Changing the cell counts of covering triples](../triples/paper.pdf), Lemma 6. Sections 3–6 explain how to choose dense subfamilies with specified intersections on a small set. A common request tests many such intersections at once. Section 7 then needs only finite set counting and an estimate for averages on consecutive intervals. Section 9 constructs sequences that reach the limiting constant of that counting argument. It does not construct an extremal hypergraph.

The partition theorem used in Section 5 is [Frankl–Rödl as stated by Keevash and Long, Theorem 6.5](https://people.maths.ox.ac.uk/keevash/papers/fvvi-journal.pdf#page=20). We give both margins explicitly because the labels in the sentence on margins in that source are interchanged relative to the definition by pairs of partitions.

## Reproduction

Run from this directory with Python 3.10 or later. No third-party packages are needed.

```sh
python -IB -S check.py
```

| Finite check | Count |
| --- | ---: |
| Allowed supports and ordered pairs | 55 and 3,025 |
| Margins including unequal row sizes | 78,125 |
| Request budgets including 561 repairs | 23,268 |
| Local comparisons between ordered sets | 332,133 |
| Dyadic comparisons | 5,065 |
| Quadratic identities in $\mathbb Q(\sqrt 2)$ | 5,150 |
| Integer rounding cases | 100,000 |
| Pair obligations in one seeded four-round example | 2,273 |

The finite checks are independent of the limiting argument. The example uses $l=3p$ and illustrates the construction for one choice above the threshold. Rebuild the PDF with `tectonic paper.tex`. Mathematical work and software by OpenAI Codex (GPT-6) under the direction of Lidia López Sanz. The adversarial reviews were conducted by AI. No human peer review or priority determination is claimed.
