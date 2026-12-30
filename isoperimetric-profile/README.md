# The worst network for a given isoperimetric profile

`isoperimetric-profile.pdf` (6 pages, December 29, 2026; done with Claude; not refereed; two of the bounds are checked in Lean 4).

In a weighted graph on n vertices let every cut that separates s vertices from the other n − s have weight at least c(s). Compare the graph with the path P whose i-th edge has weight c(i).

**Proved.**
- P has the smallest spectral gap μ₂ and the largest effective resistance, for every profile c.
- If s(n − s)/c(s) is non-decreasing for s ≤ n/2, then P also has the largest Kirchhoff index. If it is non-increasing, the star has it.
- Between the two cases lies c(s) = σ·s(n − s)/n, the uniform sparsest cut. There the path has the eigenvalues σ·k(k + 1)/n, and so **μ₂ ≥ 2σ/n**, which is sharp.
- For a reversible Markov chain with n states and conductance h: **ν_{k+1} > k·h/(n − 1)** for all k, for the eigenvalues 0 = ν₁ < ν₂ ≤ … of I − P. This is linear in h, and the constant is best possible for every k. The relaxation time is less than (n − 1)/h; Cheeger's inequality gives 2/h².

**Lean.** `lean/SparsestCut.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only): `spectral_gap` (μ₂ ≥ 2σ/n) and `chain_gap` (a reversible chain with n states and conductance h has spectral gap at least h/(n − 1)), with short proofs that use only sorting and the Cauchy–Schwarz inequality. The other results are not in Lean.

**Conjecture.** In the first case P has the largest partial sums 1/μ₂ + … + 1/μ_m for every m. For constant c this is proved in [`../kirchhoff-edge-connectivity`](../kirchhoff-edge-connectivity). For general c it reduces to trees, and it holds in all 1,079,194 computed cases (all trees with n ≤ 18, some profiles each). It also holds in 6.3 million further cases with n ≤ 15 and profiles with large jumps (`trees_all.cpp`), and in a run of the same program on a home computer on December 30: 136 million cases with all trees with 9 to 16 vertices (600 sets of 7 profiles each) and 24 million cases with all trees with 17 to 21 vertices (7 profiles), no exception. A run for 22 to 25 vertices is under way. **Correction (December 29, evening):** we had written that it would follow if generalized tree shifts never increase a partial sum, and that no exception was known. There are exceptions, the smallest one found has 10 vertices (see the note). The conjecture itself is not affected, but this way to prove it is closed.

**Known before.** Constant c: Fiedler (1973) for μ₂. The comparison with a one-dimensional problem is a classical idea, and the first statement may be known to experts. A bound ν₂ ≥ c·h/n with an unspecified constant c follows from Kwok, Lau, Lee, Oveis Gharan and Trevisan (STOC 2013, arXiv 1301.5584), with k = n in their Theorem 1.2; new here are the best constant and the statement for all k. We found no earlier version of the rest (search of December 29, 2026).

`check.py` (numpy) tests all proved inequalities on random graphs and chains, and the extremal examples. `trees.py N` (numpy, networkx) tests the conjecture for all trees with at most N vertices, with fewer random profiles than in the runs described in the note.
