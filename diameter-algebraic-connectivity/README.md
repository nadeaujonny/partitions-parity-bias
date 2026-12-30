# The largest algebraic connectivity of a graph with given diameter

`diameter-algebraic-connectivity.pdf` (5 pages, December 30, 2026; done with Claude; not refereed; not checked in Lean).

μ₂ is the second smallest Laplacian eigenvalue of a connected graph with n vertices and diameter D.

**Theorem.** The largest possible μ₂/n for diameter D is **(4π² + o(1)) / D³**. For every D it is at least 4 sin²(π/(D+2)) / (D+2), by chains of cliques with sizes proportional to sin²(iπ/(D+2)), i = 1, …, D+1.

**Corollary.** A graph without odd cycles shorter than k has smallest signless Laplacian eigenvalue at most (8π² + o(1)) n/k³. (Our earlier note `odd-girth-eigenvalue-sum/` had a much larger constant.)

Before: Wang, Kooij and Van Mieghem (Linear Algebra Appl., 2010) showed that chains of cliques are optimal, solved D ≤ 4 and computed other cases numerically. Chen, Li and Wang (arXiv 2608.30799) proved μ₂ ≤ 3456 n/D³; we use one of their lemmas.

**Idea.** Write the eigenvalue problem in terms of the flow between layers and use the mass as coordinate. One fixed test function, an arc of a cycloid, and Hölder's inequality give the upper bound.

`python3 check.py` (numpy, scipy, networkx) checks the lower bound for D ≤ 200, the lemmas and the corollary on random examples, and computes the optimum for D ≤ 80. We found no earlier sharp constant (search of December 30, 2026).
