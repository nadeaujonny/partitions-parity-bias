# The largest Kirchhoff index for given edge-connectivity

`kirchhoff-edge-connectivity.pdf` (4 pages, December 28, 2026; done with Claude; not refereed).

G has n vertices and positive edge weights (conductances), and every edge cut has weight at least λ. For unit weights: G is a λ-edge-connected multigraph. The Kirchhoff index Kf(G) is the sum of the effective resistances over all pairs of vertices.

**Theorem.** Kf(G) ≤ (n³ − n)/(6λ), with equality only for the path with all weights λ and the cycle with all weights λ/2.

**Why.** For every pair u, v: λ·R(u, v) is at most the mean distance of u and v in a random spanning tree, and the path has the largest Wiener index among trees. A second proof avoids trees and uses only the maximum principle.

**Also:** the sum of the reciprocals of the nonzero Laplacian eigenvalues is at most (n² − 1)/(6λ); the Kemeny constant of a λ-edge-connected multigraph with m edges is at most m(n − 1)/(2λ).

**Known before.** Z. Cinkir (MATCH 75 (2016), 169–198) proved Kf(G) ≤ n²(n − 1)/(4λ). New here, as far as we can find: the best constant, the equality cases, and the comparison with spanning trees.

`check_trees.py` checks the inequalities in exact arithmetic on 383 small random graphs. `search.py` (numpy, scipy) is the search that led to the statement.
