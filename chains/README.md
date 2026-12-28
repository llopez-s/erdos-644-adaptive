# Completing a family along chains can destroy the two-point property

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](check.py) · [Research record](../RESEARCH.md)

For a family of sets a transversal is a set meeting every member. Write $P_r$ if every subfamily of at most $r$ edges has a transversal of at most two points. Put the ground set into ordered lists called chains. For each edge, keep it and add all the sets obtained by moving any of its elements to unoccupied earlier positions on their chains. We call this the shifted closure.

## A concrete case

Take $k=14n/25$ along the sequence in Theorem 1. There exist $k$-uniform families on $n$ points with the following properties.

* Any three edges intersect. Every nine edges can be covered by at most two points.
* The transversal number exceeds $n/10000$. Even after deleting any set $D$ of at most $n/10000$ vertices, the edges avoiding $D$ form at least an $\exp(-o(n))$ fraction of the $k$-subsets of the **remaining** points.
* Delete any set of at most $n/3510000$ vertices and partition the remaining points into at most $n/3510000$ chains. Some surviving edge can be moved in seven ways giving seven distinct sets with no two-point transversal.

For the last assertion one can instead discard any subfamily with transversal number at most $n/3510000$. A transversal of the discarded subfamily plays the role of the deleted set. The obstruction also holds for completion by all permutations within each of a small number of blocks.

For any prime power $q\ge2$ there is an analogous example for each integer $r$ with $q^2+q+1\le r\le(q+1)^2$. It uses the projective plane over the field of order $q$.

## How the proof works

A directed graph from [Anbalagan et al., Theorem 4.4](https://arxiv.org/pdf/1504.03602#page=6) has no short directed cycles and dominates any sufficiently small collection of vertices by one vertex. Each type in this graph receives many random samples from the ground set. For admissibility an edge has to cover almost all of its own sample and a specified fraction of every sample outside its type's out-neighbourhood. On a short list of edges, a source type gives a sample forcing a common point. When one constructs an edge avoiding a prescribed set, the domination property absorbs exceptional samples. The graph is fixed before the size of the ground set tends to infinity.

For seven edges, use blocks of length 175 in each chain. Leave the first block and any short tail empty. One can choose an edge with 98 to 100 points in each remaining block. To form an image, move the points of each of these blocks into the preceding block. Give each destination position a line of the Fano plane, repeating every line 25 times. An image indexed by a point of the plane uses positions whose lines omit that point. Each image has 100 positions available per block. Two images have only 50 available positions in common there. Every pair of positions misses at least one of the images, since two lines meet.

## What this leaves open

The examples have transversal number at most $\lceil k/q\rceil$. They do not rule out the existence of other, nearly extremal families that are already shifted. That distinction matters in [Moreno Ruiz's conditional amplification theorem](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/tree/8fe246f3ae9f563ec87a366e42da72de3b3115da/amplification). A procedure which replaces edges instead of keeping all the original edges could also behave differently. Both asymptotic questions in [Problem 644](https://www.erdosproblems.com/644) remain open in these notes.

## Reproduce the checks

From this directory run the following with Python 3.12 and its standard library.

~~~
python -IB -S check.py
~~~

The script checks the parameter inequalities, 406,390 bounds for sampling without replacement and 29,853 small acyclic digraphs. It checks projective planes of prime orders 2, 3, 5, 7 and 11. For the Fano plane it runs 841,995 individual moves over all 243 sequences of five block counts in the specified range. It verifies that the seven images are distinct and that no pair of points covers them. The choices of positions for the initial edge use a fixed seed.

These tests illustrate the local steps of the proof. They do not construct the large directed graphs, prove the asymptotic estimates or perform a proof-assistant verification. The probabilistic existence proof and quantifiers are in the paper. To rebuild the PDF use `tectonic paper.tex`.

Lidia López Sanz initiated and directed the project. OpenAI Codex (GPT-6) developed the mathematical argument, manuscript, experiments and code. A separate GPT-6 context performed an adversarial review and supplied the observation quantifying the overlap between two images. No independent human review is claimed.
