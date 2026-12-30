# Pairs of Laplacian eigenvalues

`laplacian-eigenvalue-pairs.pdf` (5 pages, December 30, 2026; done with Claude; not refereed).

Let μ₁ ≥ … ≥ μₙ = 0 be the Laplacian eigenvalues of a graph with minimum degree δ ≥ 1.

**Theorem 1.** If μ_{n+1−k} < 1, then **μ_k + μ_{n+1−k} ≥ δ + 1**. So a graph with m Laplacian eigenvalues below 1 has at least m above δ.

**Theorem 2.** In a d-regular graph with d ≥ 5, **μ_k + μ_{n+1−k} ≥ d + 1 for every k**. For adjacency eigenvalues: λ_k + λ_{n+1−k} ≤ d − 1. (For d = 4 if the larger of the two λ is at least 2, for d = 3 if it is larger than 2.)

**Theorem 3.** In a graph with maximum degree Δ, λ_k > Δ − 1 implies **μ_k ≥ λ_k + 1**.

Theorems 2 and 3 prove parts of the conjecture of the folder `second-eigenvalue-gap` (μ_k ≥ λ_k + 1 if λ_k ≥ 1): all of it for regular graphs with d ≥ 5, and the top range for all graphs.

**Conjecture.** μ_k + μ_{n+1−k} ≥ δ + 1 for every k and every connected graph except the 5-cycle.

**Checks.** No other exception among all 273,192 connected graphs with 2 to 9 vertices, the 5,203,110 with 10 vertices and δ ≥ 3, connected cubic graphs up to 16 vertices and connected 4-regular graphs up to 14 vertices. `python3 check.py 9 geng` (numpy, sympy, `geng` from nauty) repeats the first of these, checks the identities of the case d = 5 symbolically, and tests the constructions in the proofs of Theorems 1 and 3.

**Known before.** Hedetniemi–Jacobs–Trevisan (2016) and Cardoso–Jacobs–Trevisan (2016) relate the number of Laplacian eigenvalues below 1 and from 2 on to the domination number; together they give μ_k ≥ 2 in Theorem 1. Median eigenvalues of subcubic graphs: Acharya–Jeter–Jiang (2025). We found no earlier version of the three theorems (search of December 30, 2026).
