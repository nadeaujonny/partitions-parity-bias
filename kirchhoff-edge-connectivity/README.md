# The largest Kirchhoff index for given edge-connectivity

`kirchhoff-edge-connectivity.pdf` (5 pages, December 28, 2026; done with Claude; not refereed; the bound and the path example are checked in Lean).

G has n vertices and positive edge weights (conductances), and every edge cut has weight at least λ. For unit weights: G is a λ-edge-connected multigraph. The Kirchhoff index Kf(G) is the sum of the effective resistances over all pairs of vertices.

**Theorem.** Kf(G) ≤ (n³ − n)/(6λ), with equality only for the path with all weights λ and the cycle with all weights λ/2.

**Why.** For every pair u, v: λ·R(u, v) is at most the mean distance of u and v in a random spanning tree, and the path has the largest Wiener index among trees. A second proof avoids trees and uses only the maximum principle.

**Also:** the sum of the reciprocals of the nonzero Laplacian eigenvalues is at most (n² − 1)/(6λ); the Kemeny constant of a λ-edge-connected multigraph with m edges is at most m(n − 1)/(2λ).

**Conjecture.** For the sum of the powers μ^(−s) of the nonzero Laplacian eigenvalues the maximum is the cycle for s < 1 and the path for s > 1; the theorem is the tie at s = 1. The limits s → 0 (Ok and Thomassen, number of spanning trees) and s → ∞ (Fiedler) are known. A local search for n = 4, …, 7 (`search_powers.py`) agrees.

**Known before.** Z. Cinkir (MATCH 75 (2016), 169–198) proved Kf(G) ≤ n²(n − 1)/(4λ). New here, as far as we can find: the best constant, the equality cases, and the comparison with spanning trees.

## Lean proof

Folder [`lean`](lean): Lean 4.33.1 with Mathlib v4.33.1. No `sorry`, no `native_decide`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`. Build with `lake exe cache get` and `lake build`.

`KirchhoffIndex.lean`, for symmetric non-negative weights with all cuts at least λ > 0: `resistance_le` (the pointwise bound without trees), `kirchhoffIndex_le` (the theorem), `kirchhoffIndex_path` (equality for the path). `ResistanceBound.lean` is copied from `../resistance-edge-connectivity/lean`; only one lemma of it is used. Not formalized: the comparison with spanning trees, uniqueness of the extremal graphs, the cycle, the Kemeny constant.

`check_trees.py` checks the inequalities in exact arithmetic on 383 small random graphs. `search.py` (numpy, scipy) is the search that led to the statement.
