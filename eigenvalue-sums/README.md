# Gershgorin's bound for sums of eigenvalues

`eigenvalue-sums.pdf` (December 30, 2026; done with Claude; not refereed; the theorems are checked in Lean 4 for real symmetric matrices).

Let λ₁ ≥ … ≥ λₙ be the eigenvalues of a Hermitian matrix with zero diagonal, and let ρ be the largest eigenvalue of the matrix of absolute values (so ρ ≤ R, the largest absolute row sum).

**Theorem.** If i₁ + … + i_m ≥ (m − 1)n + 1, then **λ_{i₁} + … + λ_{i_m} ≤ ρ**. If i₁ + … + i_m ≤ n + m − 1, the sum is at least −ρ. The constant and the conditions on the indices are best possible. m = 1 is Gershgorin's bound.

**Graphs.** For every graph and every k: **|λ_k + λ_{n+1−k}| ≤ λ₁** (adjacency matrix), ⌈λ_k⌉ + ⌈λ_{n+1−k}⌉ ≤ Δ, and ⌊μ_k⌋ + ⌊μ_{n+1−k}⌋ ≥ δ (Laplacian).

The bounds with Δ and δ are improved in `../cut-sign-change` (|λ_k + λ_{n+1−k}| ≤ Δ − 1 for odd Δ, μ_k + μ_{n+1−k} ≥ δ + 1 for odd δ).

**Laplacian and adjacency matrix.** **μ_k ≥ ⌈λ_k⌉** for every graph and every k; with weights, λ_k(D − M) ≥ λ_k(M) for every M with zero diagonal and absolute row sums D.

**Markov chains.** For a reversible chain without holding, θ_k + θ_{n+1−k} ≤ 1 for every k.

The proof is short: Lovász's partition argument (1966) with weights, and Cauchy interlacing; for μ_k ≥ ⌈λ_k⌉ Favaron's theorem on dominating sets (1985). Mohar (2014) used partitions with interlacing for median eigenvalues of graphs of maximum degree 3. We found no earlier version of the theorems (search of December 30, 2026); parts may be known to experts.

**Lean.** `lean/EigenvalueSums.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only): `sum_eig_le`, `le_sum_eig` (Theorem 1), `sum_eig_le_radius`, `radius_le_sum_eig` (Theorem 2), `graph_pair`, `graph_sum_le`, `graph_ceil`, `lap_floor` (the forms with integers), `chain_pair_sum` (Markov chains), `lap_ge`, `lap_ge_ceil` (Laplacian and adjacency matrix). Complex matrices are on paper only. It imports `EigenvaluePairs.lean` from `../laplacian-eigenvalue-pairs/lean` (a copy is in `lean/`). Build with `lake build` in `lean/`.

`python3 check.py` (numpy, networkx) tests everything on random matrices, graphs and chains, and the examples for sharpness.
