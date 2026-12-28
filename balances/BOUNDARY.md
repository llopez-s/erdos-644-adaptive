# A limitation of the numerical argument

Keep the precise list of inequalities in [conditions.py](conditions.py), including its chosen cut formulas, and vary $K$ with $f=127$. The target coefficient $1-f/K$ increases from $5/6$ at $K=762$ to $637/764$ at $K=764$.

**This list admits a real solution for every $762\le K<764$.** The end value $K=764$ is excluded by the main certificate. Consequently changing just this parameter cannot improve the coefficient in the indicated interval.

[The data](endpoints.txt) are two rational vectors in the order of variable creation, beginning with $K$. Write them as $a,b$. Use $v=(1-t)a+tb$ with $0\le t<1$. Then $K=762+2t$. After naming the minima, every clause is a disjunction of signed affine inequalities. For every clause the [checker](boundary.py) finds one fixed literal which holds at $a$ and holds upon replacing strict inequalities by weak ones at $b$. Such a literal holds throughout the stated interval. This also applies to the clauses defining the minima, so no presumption of linearity of minimum is needed. The endpoint $b$ itself need not satisfy the strict inequalities.

The endpoint search was a linear arithmetic feasibility problem with two copies of each column and one common literal required per clause. The checker uses only rational arithmetic. Run `python -B -S boundary.py` from this directory.

The vectors make no claim of realizability by edges. The obstruction concerns exactly these formulas. It imposes no limitation on new cuts, other valid inequalities or the original extremal problem.
