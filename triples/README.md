# Changing the cell counts of covering triples

[Seven-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Checks](check.py)

Theorem 1 reduces the coefficient of the excess $n-7k/4$ to $1/13+\varepsilon$ for each fixed $\varepsilon>0$ in a neighbourhood of $7k/4$. The neighbourhood depends on $\varepsilon$ and has no explicit size. Corollary 7 gives a separate integer result. For $k=4a$ and $n\le 7a+15$ we obtain $\tau\le 3a+1$ for all large $a$. The unrestricted problem is open here.

## How to read the proof

Fix the union of three sets. Each point in the union has one of seven nonempty memberships. A table records their counts. By fixing the points in the first member alone, the other six counts form a two-by-three intersection matrix. [Frankl–Rödl, as stated by Keevash and Long, Theorem 6.5](https://people.maths.ox.ac.uk/keevash/papers/fvvi-journal.pdf#page=20), allows a change to any interior matrix with the same margins. The original matrix may have zero entries.

Three changes give the counts needed for the four remaining requests. This part works for unions between $3k/2$ and $(2-\delta)k$ with fixed $\delta>0$. To obtain the slope, we combine the pair and reply distributions of [Repeated coverage](../iteration/paper.pdf) by conditioning on two small sets and sampling independently again. That step requires the smaller neighbourhood in Theorem 1.

## Reproduction

Run from this directory with Python 3.10 or later. No third-party packages are needed.

```sh
python -IB -S check.py
```

| Finite check | Count |
| --- | ---: |
| Allowed supports and ordered pairs | 55 and 3,025 |
| Fixed-cell counts in exhaustive small layers | 3,451 |
| Integer budget cases | 161,643 |
| Cases using the exceptional repair | 160 |
| Included boundary cases with $z=g$ | 2,929 |
| Parity cases | 63,373 |
| Stabilizer indices | 22,958 |
| Rational recurrence steps | 3,000 |

These checks verify small instances and arithmetic identities. The supersaturation and asymptotic arguments are in the paper. Rebuild the PDF with `tectonic paper.tex`. Mathematical work and software by OpenAI Codex (GPT-6) under the direction of Lidia López Sanz. The adversarial reviews were conducted by AI. No human peer review or priority determination is claimed.
