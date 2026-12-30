# Pairs of eigenvalues of the random walk on a graph

`random-walk-eigenvalue-pairs.pdf` (4 pages, December 30, 2026; done with Claude; not refereed; all three theorems are checked in Lean 4).

Let 1 = θ₁ ≥ … ≥ θₙ ≥ −1 be the eigenvalues of the simple random walk on a graph with n vertices, minimum degree δ ≥ 1 and maximum degree Δ.

**Theorem 1.** If θ_k > 1 − 1/Δ, then **θ_k + θ_{n+1−k} ≤ 1 − 1/Δ**. So a walk with m eigenvalues above 1 − 1/Δ has at least m negative eigenvalues.

**Theorem 2.** The same for every reversible Markov chain with P(v,v) = 0, with the smallest positive transition probability p₀ in place of 1/Δ.

**Theorem 3.** If δ ≥ 5, then θ_k + θ_{n+1−k} ≤ 1 − 1/Δ for every k.

**Lean.** `../laplacian-eigenvalue-pairs/lean/RandomWalkPairs.lean`: `walk_pair` (Theorem 1), `walk_pair_all` (Theorem 3). `ChainPairs.lean` in the same folder: `chain_pair` (Theorem 2). No `sorry`, standard axioms only.

**Conjecture.** The same for every k and every connected graph except the 5-cycle. Proved if all degrees are odd (`../cut-sign-change`). No other exception among all 273,192 connected graphs with 2 to 9 vertices and all 1,018,417,136 with 10 or 11 vertices (`walk_pairs.c`, for nauty's `geng`).

`python3 check.py 9 geng` (numpy, sympy, `geng` from nauty) repeats the check, checks the identities of the case δ = 5 and tests the construction in the proof of Theorem 1. The version for the Laplacian D − A is in the folder `laplacian-eigenvalue-pairs`. We found no earlier version of these theorems (search of December 30, 2026).
