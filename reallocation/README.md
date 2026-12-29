# Reallocating queries in a transversal bound

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Research record](../RESEARCH.md)

For a family of $k$-sets assume every seven or fewer members have a transversal of at most two points. Let $\tau$ be the minimum size of a transversal of the whole family.

Suppose a set of $k+\tau-1$ points contains a member and every member has at most $b$ points outside that set. Then

$$
\tau\le\left\lfloor\frac{3k}4+\frac{2b}3+\frac54\right\rfloor .
$$

This reduces the coefficient of $b$ from $3/4$ in [Moreno Ruiz's path bound](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/8a769f7b22a9a407a1772ae05d1e70293a575449/addenda/path.pdf) to $2/3$. For finite families with $\tau/k\to\alpha\in(3/4,5/6]$ and $k\to\infty$ it gives $\liminf\tau^*\ge1+8\alpha/(17-12\alpha)$, where $\tau^*$ is the fractional transversal number. At $5/6$ this gives $41/21$, superseding the fractional threshold in [the earlier note](../fractional/paper.pdf).

For a finite family with fractional cover of weight $1+u\le2$, no core hypothesis is required. We obtain

$$
\tau\le\frac{(17k+15)u+8}{12u+8}.
$$

The constants $5/4$ and $15$ are best possible in these two formulas, already for two disjoint singletons with $b=0$ and $u=1$. At $\alpha=5/6$ the previous thresholds were $31/16$ in [Moreno Ruiz's paper](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/master/fractional/fractional.tex) and $30997/15997$ in [our earlier note](../fractional/paper.pdf).

## Reading and reproducing the argument

Section 2 describes six rows indexed by edges of the complete graph on four vertices. For a point in the anchor to be part of a two-point transversal, its partner must hit all three rows of a star. The exclusions prevent this. We write $x_+=\max(0,x)$. Section 3 first applies this test to a single existing member. Section 4 chooses two actual members, then assigns them positions in a new arrangement. They only need to miss the sets specified by that arrangement. Section 5 uses the fractional weight to obtain a core. For a member attaining the maximum exterior size, the intermediate estimate is $1\le w(F)\le(k-b)\mu+w(T)-B\mu+w(R)$.

Run from this directory using the Python 3.12 standard library.

~~~
python -IB -S -X utf8 check.py
python -IB -S -X utf8 masks.py
python -IB -S -X utf8 families.py
~~~

* [check.py](check.py) recomputes all 12 entries of the rounding table. Through $k=120$ it tests 28,830 triples of parameters under the contrary hypothesis, 1,427,670 gap splits and 346,080 final allocations. It separately checks 2,241,368 numerical cases of the fractional implication through $k=240$.
* [masks.py](masks.py) tries 4,384 pairs of allowed incidence patterns. A negative control permits the reassigned points to occur in row 01 and then detects a transversal pair. On a universe of six exterior points it checks 782,464 exterior triples including the size bound and 3,142,526 pairs of maximal leftovers over all four rank residues.
* [families.py](families.py) enumerates all 1,116,459 nonempty uniform families of positive rank on up to six labelled points. There are 612,233 satisfying the local condition. Across 7,837,033 choices of family and eligible core, 287 attain the integer bound. This check uses the smallest feasible $b$ for each core. The shortcut for the fractional test uses $u\ge(\tau-1)/k$, from the heaviest points argument in Section 5.

Both proofs are independent of these computations. The unrestricted questions in [Problem 644](https://erdosproblemaday.com/problem/644) remain open here.

## Attribution

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed and wrote the mathematics, experiments, code and manuscript. Separate GPT-6 contexts attempted to refute the argument. One contributed the residue calculation that removes the padding in the initial proof. Two contexts independently examined the resulting integer argument. No independent human verification or claim of priority is intended.
