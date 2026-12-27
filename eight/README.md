# A seven-ninths bound for eight local edges

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact tables](tables.tex) · [Problem 644](https://erdosproblemaday.com/problem/644)

Every $k$-uniform hypergraph with $P_8$ has $\tau\le\lfloor7k/9\rfloor+2$ for every positive integer $k$. Infinite families are included. For the convention testing only eight distinct edges, take the maximum with 7. The bound gives no new conclusion under $P_7$ alone.

The coefficient drops by $5/387$ relative to the $34/43$ in [Javi Lopez, Section 4](https://github.com/Javilop/erdos-644-local-transversals/blob/main/paper.tex). [Fernando Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/f68ffe4219ac92bb4cdc1deabe90e2499305ba25/eight.tex) gives $\lceil 4k/5\rceil$ for $k\ge2$, which can be stronger for small sizes. We make no claim to priority.

## How to verify

Run in this directory with Python 3.12 and no additional packages.

~~~sh
python -IB check.py
python -IB test_check.py
python -IB audit.py
~~~

* [check.py](check.py) enumerates 22 vertices by Cramer's rule, checks 95 pairs of masks for three edges and verifies all integer loads in [certificate.json](certificate.json). It compares the data with the exact source used in the PDF, then checks 66 combinations for four edges and 137 for five. It also runs [rounding.py](rounding.py).
* [test_check.py](test_check.py) includes eleven tests. They cover corrupt certificates, a partner outside the initial union, a cut larger than its source set, and two integer budget failures from an abandoned approach.
* [audit.py](audit.py) provides an independently written check. It uses exact polytope clipping for the vertices and linear elimination to test the capacities for the final two orders. The bounded integer experiments supplement the proof in the paper.

The calculations check specific steps. The proof of the reduction from the hypergraph, including the existence of the required replies, is in the paper. These files contain no end-to-end formalization of this theorem.

## How the allocations were found

The masks for Regions I and II follow Lopez, in turn adapting [Keven Crick's records](https://github.com/Keven-Crick/erdos-644-property-r2-transversal-bounds/blob/1a6871aa5d39f2e15eac5d19aa6ec25c5fb94c09/repro/lean/Erdos644Restart.lean) (cert_r8_t2 and cert_r8_t0, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The domains, weights and third template are supplied here. At each vertex, the six column sums are fixed and there are five inequalities for the block loads. We minimized total incidence over the allowed masks.

To reproduce that last search with SciPy 1.17.1, run

~~~sh
python -B find_weights.py
~~~

It recovers the weights from the masks and inequalities, converts proposed values to rationals and invokes the exact checks. Different optimizers may return other valid allocations. No solver is used to verify the tables.

Rebuild the PDF with Tectonic by running `tectonic paper.tex`. The six-page article contains all the weights needed to check the proof without software.

Lidia López Sanz directed the project. OpenAI Codex (GPT-6) developed and wrote the mathematics, software and paper. Separate GPT-6 contexts attempted to refute the drafts and supplied the independent checks and corrections discussed in the [research notes](../RESEARCH.md). No independent human review is claimed.
