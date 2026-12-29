# Repeated coverage in the seven-edge transversal problem

[Six-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](check.py)

For each fixed $\varepsilon>0$ the upper bound near $n=7k/4$ has slope at most $1/9+\varepsilon$ in the excess $n-7k/4$. Theorem 1 gives the exact rounding and quantifiers. The earlier [section argument](../sections/paper.pdf) had slope $1/5$. The neighbourhood here is qualitative. The proof does not give a new uniform upper bound for arbitrary ground sets.

## How the iteration works

Fix the intersection and union of a pair of members. An orientation is an assignment of the remaining points of the union to the two members. We need many orientations that simultaneously satisfy three conditions.

1. Their common part contains more than one third of the symmetric difference.
2. Every point belongs to at least $d$ out of $4d+2$ chosen sides.
3. After a reply selects which side to retain, there are still enough pairs of the new type to repeat the procedure.

Lemma 2 uses the complement of the first orientation to recover lost occurrences during the construction. Lemma 3 localizes one of the parts in the [Frankl–Rödl supersaturation theorem](https://people.maths.ox.ac.uk/keevash/papers/fvvi-journal.pdf). Lemma 4 uses a single reply in the Fano configuration and in the count over the list. The four members of the configuration need not belong to the list. The last page gives an obstruction to improving the coverage fraction by density alone.

## Reproduction

Run from this directory with Python 3.10 or later. No third-party packages are needed.

```sh
python -IB -S check.py
```

The expected counts are

| Check | Count |
| --- | ---: |
| Ordered pairs of line-free masks | 4,096 |
| Cyclic plans under two loss rules | 1,980 |
| Missed occurrences recovered | 99,856 |
| Nonempty complement-closed families on the six-point half-layer | 1,023 |
| Correction runs for those families | 12,276 |
| Conditional pair-count identities | 158 |
| Balanced block restrictions | 1,750 |
| Integer parameter cases | 50,776 |
| Exact recurrence steps | 3,000 |

The small-layer test takes one first set and common subset per family, all orders of its complement and two multiplicities. It checks the recovery rule. It does not assert that the corrections are small at finite ranks. The proof establishes the asymptotic estimates independently of the computations.

The PDF can be rebuilt with `tectonic paper.tex`. The paper and the code were developed by OpenAI Codex (GPT-6) under the direction of Lidia López Sanz. The reviews were adversarial AI readings. No human peer review or priority determination is claimed.
