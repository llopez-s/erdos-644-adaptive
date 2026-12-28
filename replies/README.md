# Three blocks for four edges

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Specialized enumeration](check.py) · [General solver](four.py) · [Main bound](../sixth/paper.pdf)

Given four finite sets with empty common intersection, what is the least integer $T$ for which three blocks of at most $T$ points each cover every two-point transversal? To cover a pair, one block must contain both points. This measures exactly what three last queries can do once four earlier edges have been fixed.

Theorem 4 gives a finite minimax formula for arbitrary set sizes. Its integer optimum is the ceiling of the fractional optimum. In the fractional problem, pieces of a point can use different subsets of blocks. Every pair of positive pieces of two points forming a transversal must still share a block.

## Two replies avoiding the initial intersection

Take nonnegative integers $a,g,\delta,e$. Put $f=a-g$, $p=a+f+\delta$, $k=p+2a+f$, $T=p+2a+e$, $D=g+\delta+e$. Two $k$-sets $A,B$ meet in $p$ points. Two more $k$-sets $R,S$ avoid that intersection and each omits exactly $a$ points on each side of the symmetric difference. Let $u,v$ be the sizes of the two overlaps of omissions. Let $z$ count points of $R\cap S$ outside $A\cup B$. Put $s=u+v+z$ and $h=\max(0,s-2g-e)$.

For $a>3D$, the cover exists precisely when at least one of the following holds.

* **I.** $s+2h\le 2D$.
* **II.** $h\le\min(u,v)+D-g$ and $2h+z\le u+v+2(D-g)$.

Theorem 3 includes a third case on the boundary $a=3D>0$. Corollary 2 drops the exact trace requirement for a necessary condition in any $k$-uniform family with the seven-edge property and transversal number greater than $T$. When the two prescribed cuts on each side are disjoint, the two replies must have more than $2g+2\delta/3+4e/3$ common exterior points.

With $k=59,p=23,a=13,g=3,\delta=e=0$, the load is $49$. Exactly 126 of the 2,744 triples admit a cover in the exact trace model. The [previous fixed assignment](../sixth/symmetric_replies.py) handles 50. Failure to cover a triple does not construct a family of transversal number greater than 49.

## Reproduction

Run in this directory with standard Python 3.12. To rebuild the PDF, run **tectonic paper.tex**.

~~~
python -IB -S -X utf8 check.py
python -IB -S -X utf8 four.py --test
python -IB -S -X utf8 four.py 0 0 23 6 13 13 0 6 13 13 0 7 10 10
~~~

For the last command, input the counts of membership types 1 through 14. Add the weights 1, 2, 4 and 8 for membership in $A,B,R,S$, respectively. Points of type 0 play no role and type 15 must be absent. The example has $(u,v,z)=(0,0,7)$. The solver returns fractional optimum $199/4$ and integer optimum 50.

The general solver enumerates 6,071 choices for types of size three and 296,951 systems in total. The test compares selected instances with a direct search over subsets. The specialized check uses 40,437 systems and 4,251 distinct price tables. It checks the constructions on small inputs and tests the inequalities on eight polyhedral regions by exact arithmetic. The paper gives a proof independent of the programs.

Lidia López Sanz initiated and directed this project. OpenAI Codex (GPT-6) developed the mathematical argument, software and text. Separate GPT-6 contexts reviewed the proof. External mathematical review is pending.
