# The path is the worst network of given edge-connectivity

`kirchhoff-edge-connectivity.pdf` (6 pages, December 28, 2026; done with Claude; not refereed; the bound for the Kirchhoff index is checked in Lean, the rest is not).

G has n vertices and positive edge weights (conductances), and every edge cut has weight at least λ. For unit weights: G is a λ-edge-connected multigraph. L is the Laplacian, L⁺ its pseudoinverse, 0 = μ₁ < μ₂ ≤ … ≤ μₙ are the eigenvalues.

**Theorem.** λ·L⁺ is at most (in the order of positive semidefinite matrices) a convex combination of the matrices L_P⁺, where P runs over the paths on the same vertices with unit weights.

**Consequences.**
- Every partial sum 1/μ₂ + … + 1/μₘ is largest for the path with weights λ. For m = 2 this is Fiedler's bound (1973).
- For every s ≥ 1 the sum of μᵢ^(−s) is largest for the path.
- The Kirchhoff index (the sum of all effective resistances) is at most (n³ − n)/(6λ). Equality only for the path with weights λ **and the cycle with weights λ/2**.
- The Kemeny constant of a λ-edge-connected multigraph with m edges is at most m(n − 1)/(2λ).

**Proof in two steps.** (1) λL⁺ is at most the mean of L_T⁺ for a random spanning tree T: write both as sums over spanning forests with two components. (2) In a tree take a vertex with three branches and hang a random one of them onto the root of another one. On average this increases L_T⁺ by a square. The process ends in a path.

**Update, December 29, 2026.** The conjecture below is now proved, see [`../cycle-laplacian-coefficients`](../cycle-laplacian-coefficients).

**Conjecture.** For 0 < s < 1 the sum of μᵢ^(−s) is largest for the cycle. The limit s → 0 (number of spanning trees) is a theorem of Ok and Thomassen for even λ. A local search for n = 4, …, 7 (`search_powers.py`) agrees.

**Known before.** Z. Cinkir (MATCH 75 (2016), 169–198) proved Kf(G) ≤ n²(n − 1)/(4λ). We found no earlier version of the theorem, not even for trees (search of December 28, 2026).

## Lean proof

Folder [`lean`](lean): Lean 4.33.1 with Mathlib v4.33.1. No `sorry`, no `native_decide`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`. Build with `lake exe cache get` and `lake build`.

`KirchhoffIndex.lean`, for symmetric non-negative weights with all cuts at least λ > 0: `resistance_le` (the pointwise bound without trees), `kirchhoffIndex_le` (the theorem), `kirchhoffIndex_path` (equality for the path). `ResistanceBound.lean` is copied from `../resistance-edge-connectivity/lean`; only one lemma of it is used. Not formalized: the main theorem, the other eigenvalue sums, uniqueness of the extremal graphs, the cycle, the Kemeny constant.

`check_domination.py` checks the two steps of the proof in exact arithmetic on random trees and small random graphs, `check_trees.py` the bound for the Kirchhoff index. `search.py` (numpy, scipy) is the search that led to the statement.
