# Testing earlier replies at bounded excess

[Four-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](check.py)

Assume every seven members of a family of $k$-sets on $n$ points can be hit by two points. For each fixed $K>0$, if $n\le7k/4+K$ and $k$ is sufficiently large, Theorem 1 reduces the coefficient of $n-7k/4$ from $1/15$ to $1/17$ and includes a parity correction. The proof gives these ranges for large $a$.

| Uniformity | Upper bound on $n$ | Upper bound on $\tau$ |
| --- | ---: | ---: |
| $4a$ | $7a+17$ | $3a+1$ |
| $4a+1$ | $7a+24$ | $3a+2$ |
| $4a+2$ | $7a+12$ | $3a+2$ |
| $4a+3$ | $7a+19$ | $3a+3$ |

## Reading order

The [earlier paper](../outer/paper.pdf) gives the common test in Lemma 2 and the extension step in Sections 4–5. The proof of the new result tests earlier outputs again, so it uses the same trace in two positions. The sharper numerical inequality in Section 2 comes from [Changing the cell counts of covering triples](../triples/paper.pdf), Section 6. The proof works with any fixed finite list. It does not justify a number of rounds growing with $k$.

## Reproduction

Run in this directory with Python 3.10 or later. No third-party packages are needed.

```sh
python -IB -S check.py
```

The program checks 55 possible columns and 3,025 column pairs, 20,000 capacity choices including 10,000 repairs, and 700,000 rounding cases. On grounds of up to three points it enumerates 201,568 admissible lists across the size constraints, including empty lists. For each middle index a bit mask records exactly the choices still possible for its set $D_j$. A separate search by direct testing of these choices gave the same count in development.

These checks concern finite identities and examples. The asymptotic proof is in the paper. Rebuild with `tectonic paper.tex`. Mathematical work and software by OpenAI Codex (GPT-6) under the direction of Lidia López Sanz. The adversarial reviews were conducted by AI. No human peer review or priority determination is claimed.
