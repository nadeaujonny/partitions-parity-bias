# The smallest eigenvalue of a sparse graph is close to minus the largest

`near-symmetry.pdf` (4 pages, December 30, 2026; done with Claude; not refereed).

λ₁ ≥ … ≥ λₙ are the adjacency eigenvalues of a graph. Bipartite graphs have λₙ = −λ₁.

**Theorem 1.** If the edges can be directed such that every vertex has at most k outgoing edges, and λ₁ > 1, then **0 ≤ λ₁ + λₙ ≤ π² c_k λ₁ / (log λ₁)²**, with c_k = 4k/e² for k ≤ 7 and c_k = (log k)² for k ≥ 8. Planar graphs have k = 3 and the constant 16.1. So λₙ/λ₁ → −1 for planar graphs with growing maximum degree, and for every class of graphs of bounded arboricity.

**Theorem 2.** The order is best possible, also for planar graphs: for every m ≥ 1 there is one with λ₁ = (1 + √2)2^(m/2) and λ₁ + λₙ > λ₁ / (21 (log λ₁)²).

**Idea.** Let p be the Perron vector. Neighbours satisfy p_v ≤ λ₁ p_u, so φ = log p / log λ₁ changes by at most 1 along an edge. Use the vector p_v exp(iπφ_v): an edge is bad only if its ends have similar entries, and in a sparse graph such edges carry little weight.

**Lean.** `lean/NearSymmetry.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only; `lake build` in `lean/`): `near_symmetry`, Theorem 1 with c_k = 4k/e² for every k. On paper only: the better constant for k ≥ 8, and Theorem 2.

`python3 check.py` (numpy, scipy, networkx) tests the main inequality on random graphs and builds the graphs of Theorem 2 with up to 3071 vertices. We found no earlier version of the theorems (search of December 30, 2026).
