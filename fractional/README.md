# A stronger fractional obstruction for seven local edges

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Research record](../RESEARCH.md)

For a finite family of $k$-sets, let $\tau$ be its transversal number. Let $\tau^*$ be the least total nonnegative weight on the points that gives every member weight at least one. Assume every subfamily of at most seven edges has a transversal of at most two points.

Consider a sequence with $k\to\infty$ and $\tau/k\to\alpha$ for $3/4<\alpha\le5/6$. Set $x=\alpha-3/4$. We prove

$$
\liminf\tau^*>1+\frac{\alpha}{1-4x/3-x/500}.
$$

[Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/master/fractional/fractional.tex) obtained the lower bound $1+\alpha/(1-4x/3)$. At $\alpha=5/6$ the threshold rises from $31/16$ to $30997/15997$. This result imposes a necessary condition on hypothetical sequences. It gives no construction with $\alpha>3/4$. Both general questions in [Problem 644](https://erdosproblemaday.com/problem/644) remain open here.

## How to check the proof

The proof in the paper is self-contained. In Section 2, the reserve in the last query is allowed to differ from the first two reserves in the [path argument](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/8a769f7b22a9a407a1772ae05d1e70293a575449/addenda/path.pdf). This controls all three exterior traces as well as their common intersection. Section 3 converts those facts into a smaller core by summing the weight missed in three replies. Section 4 bounds exterior overlap for a pair of earlier replies. In Section 5 a point outside the core only has to be kept from occurring on all three positions of any Fano line. This allows a fixed order of seven requests with unequal reserves.

Run from this directory using Python 3.12 and the standard library only.

~~~
python -IB -S -X utf8 check.py
python -IB -S -X utf8 fano.py
~~~

* [check.py](check.py) enumerates 16,009 exterior multiplicity vectors with the bound included and 27,143 integer allocations on a finite parameter grid. It optimizes the loss over the five vertices of a rational polytope, obtaining $24984/25$ in units of $e$. The step $e=x/500$ makes $2x/e=1000$.
* [fano.py](fano.py) checks all 128 incidence masks, the 4,096 ordered pairs of line-free masks and all 5,040 orders of the seven positions. Of these, 1,008 minimize the sum of reserve multipliers for this recurrence. The example uses scale 3,600,000 and leaves 189 unassigned core points.

The checks test individual calculations and examples. The asymptotic and combinatorial arguments are on paper.

## Attribution

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed the mathematical argument, experiments, code and text. Two separate GPT-6 contexts attempted to refute the proof and examined the revised text. Their suggestions include the exact parity allocation and making the integer reserve convention explicit. No independent human review or claim of priority is intended.
