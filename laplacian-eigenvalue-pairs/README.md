# Pairs of Laplacian eigenvalues

`laplacian-eigenvalue-pairs.pdf` (7 pages, December 30, 2026; done with Claude; not refereed; Theorems 1, 2, 4 and 5 are checked in Lean 4).

Let μ₁ ≥ … ≥ μₙ = 0 be the Laplacian eigenvalues of a graph with minimum degree δ.

**Theorem 1.** If δ ≥ 1 and μ_{n+1−k} < 1, then **μ_k + μ_{n+1−k} ≥ δ + 1**. So a graph with m Laplacian eigenvalues below 1 has at least m above δ.

**Theorem 2.** If δ ≥ 6, then **μ_k + μ_{n+1−k} ≥ δ + 1 for every k**.

**Theorem 3.** The same holds for 5-regular graphs. For adjacency eigenvalues of a d-regular graph this says λ_k + λ_{n+1−k} ≤ d − 1. (For d = 4 it is proved if the larger of the two λ is at least 2, for d = 3 if it is larger than 2.)

**Theorem 4.** In a graph with maximum degree Δ, λ_k > Δ − 1 implies **μ_k ≥ λ_k + 1**.

**Theorem 5.** If λ_k > 0, then **μ_k ≥ δ(1 − 1/λ_k)**. So μ_k ≥ λ_k + 1 if δ ≥ 6 and 2 ≤ λ_k ≤ δ − 3.

These prove parts of the conjecture of the folder `second-eigenvalue-gap` (μ_k ≥ λ_k + 1 if λ_k ≥ 1): all of it for regular graphs of degree at least 5, and a top and a middle range for all graphs.

**Conjecture.** μ_k + μ_{n+1−k} ≥ δ + 1 for every k and every connected graph except the 5-cycle. **Now proved for every odd δ (and all δ ≥ 6), see `../cut-sign-change`; open only for δ = 2 and δ = 4.**

**Lean.** `lean/EigenvaluePairs.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only; build with `lake build` in `lean/`): `laplacian_pair` (Theorem 1), `laplacian_pair_all` (Theorem 2), `laplacian_ge_adjacency` (Theorem 4), `laplacian_ge_mid` (the bound of Theorem 5). Theorem 3 is on paper only.

**Checks.** No other exception among all 273,192 connected graphs with 2 to 9 vertices, all connected graphs with 10 or 11 vertices and δ ≥ 2 (902,884,343 with 11 vertices), connected cubic graphs up to 22 vertices and connected 4-regular graphs up to 16 vertices. `pairs.c` is the output routine for nauty's `geng` (compile geng with `-DOUTPROC=hookout -DSUMMARY=hooksum`). `python3 check.py 9 geng` (numpy, sympy, `geng` from nauty) repeats the first of these, checks the identities of the case d = 5 symbolically, and tests the constructions in the proofs of Theorems 1 and 4, and Lemma 7 (the main step of Theorem 2) at the vertices of random graphs.

**All δ, slightly weaker.** ⌊μ_k⌋ + ⌊μ_{n+1−k}⌋ ≥ δ holds for every graph and every k, see `../eigenvalue-sums`.

**Known before.** Hedetniemi–Jacobs–Trevisan (2016) and Cardoso–Jacobs–Trevisan (2016) relate the number of Laplacian eigenvalues below 1 and from 2 on to the domination number; together they give μ_k ≥ 2 in Theorem 1. Median eigenvalues of subcubic graphs: Acharya–Jeter–Jiang (2025). We found no earlier version of these theorems (search of December 30, 2026).
