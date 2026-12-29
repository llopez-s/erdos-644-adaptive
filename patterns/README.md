# Random covers and seven simultaneous edges

[Proof](paper.md) · [Code](check.py) · [Earlier density result](../resampling/paper.pdf)

This is a probabilistic result about one pattern in Erdős 644. It does not show that every covering family has that pattern. The sample space and the deterministic eligibility requirement are specified in the note.

Run from the root with Python 3.10 or later.

```console
python -IB -S patterns/check.py
```

Expected output

```text
Symbols by size [1, 7, 21, 28, 7] group size 168
Projection inequalities 635
Certified endpoint gap above 0.12
```

The standard-library code enumerates the line-free subsets and the linear group. It verifies incidence regularity of every orbit of row subsets. On five symmetric integer tables it checks the projection inequality using exact multinomial coefficients. The endpoint comparison uses rational enclosures for natural logarithms with a geometric remainder. The asymptotic statements follow from the proof.
