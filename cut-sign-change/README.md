# Changing signs across a maximum cut: pairs of graph eigenvalues

`cut-sign-change.pdf` (4 pages, December 30, 2026; done with Claude; not refereed).

μ₁ ≥ … ≥ μₙ are the Laplacian and λ₁ ≥ … ≥ λₙ the adjacency eigenvalues of a graph with minimum degree δ and maximum degree Δ.

1. **δ odd: μ_k + μ_{n+1−k} ≥ δ + 1 for every k.** δ even: the same if μ_{n+1−k} < δ/2.
2. **Δ odd: |λ_k + λ_{n+1−k}| ≤ Δ − 1 for every k.** Δ even: λ_k + λ_{n+1−k} ≤ Δ − 1 if λ_k > Δ/2.
3. **All degrees odd: μ_k ≥ λ_k + 1 for every k.**
4. All degrees odd: θ_k + θ_{n+1−k} ≤ 1 − 1/Δ for the simple random walk.
5. m eigenvalues: if i₁ + … + i_m ≥ (m − 1)n + 1, then λ_{i₁} + … + λ_{i_m} ≤ m⌊Δ/m⌋; if the sum of the indices is ≤ n + m − 1, then μ_{i₁} + … + μ_{i_m} ≥ m⌈(m − 1)δ/m⌉.

**The proof of 1 for odd δ.** In a maximum cut every vertex has at least (δ + 1)/2 neighbours on the other side. Let J be the diagonal matrix with 1 on one side and −1 on the other. Then L + JLJ = 2(D − A′), where A′ is A without the edges of the cut, and all its eigenvalues are at least δ + 1. L and JLJ have the same eigenvalues, so Weyl's inequality gives the claim.

With `laplacian-eigenvalue-pairs` the conjecture μ_k + μ_{n+1−k} ≥ δ + 1 (all connected graphs except K₁ and C₅) is open only for δ = 2, 1 ≤ μ_{n+1−k} < 3/2, and δ = 4, 2 ≤ μ_{n+1−k} < 5/2.

**Lean.** `lean/SignFlip.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only; `lake build` in `lean/`): `block_pair` (Lemma 6), `lap_pair_odd`, `lap_pair_low` (1), `adj_pair_odd` (2, odd Δ), `lap_ge_succ` (3), `walk_pair_odd` (4). On paper only: 2 for even Δ and 5 for m ≥ 3.

`python3 check.py` (numpy, networkx) tests all statements. The tools are classical (Lovász's partition theorem, Weyl's inequality, pinching). We found no earlier version of the theorems (search of December 30, 2026); parts may be known to experts.
