# Moving the intersection in a triple of edges

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Checker](check.py) · [Project](../README.md)

Under $P_7$ and $\tau\ge (5/6-o(1))k$, every triple with empty common intersection has two members meeting in at least $(13/36-o(1))k$ points. The stronger alternative involving the two largest intersections is stated in Theorem 1. This is a necessary condition near $5/6$, not an improvement to the unrestricted upper coefficient.

## Reproduce the local checks

From the repository root with Python 3.10 or later, run

```console
python -IB -S weighted/check.py
python -IB -S moving/check.py
```

The second command reads rows II and III from [the preceding note](../weighted/paper.tex) and row IV from this note. With integer arithmetic and strict Fourier–Motzkin elimination it checks 29, 20 and 22 pairs of allowed options, ten price inequalities per row and 59 additional linear implications. The first command includes the unchanged test (A).

These checks do not formalize the limit argument, the geometric construction of the requests, or the choice of a finite chain. The proof and references give those steps. To rebuild with Tectonic, run `tectonic paper.tex` inside `moving/`.
