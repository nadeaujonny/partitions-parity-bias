# Cuts control Laplacians on average

`cuts-average-laplacian.pdf` (4 pages, December 29, 2026; done with Claude; not refereed; not checked in Lean).

G and H are weighted graphs on the same n vertices, ∂(S) is the weight of the cut S, T is a random spanning tree of G, and S_e is one side of T − e.

**Identity.** tr(L_G⁺ L_H) = E Σ_{e ∈ T} ∂_H(S_e)/∂_G(S_e).

**Consequences.**
- If a ≤ ∂_H(S)/∂_G(S) ≤ b for all cuts, then a ≤ harmonic mean ≤ geometric mean ≤ arithmetic mean ≤ b for the n − 1 generalized eigenvalues of (L_H, L_G). Single eigenvalues can be far outside of [a, b]. So a cut sparsifier is a spectral sparsifier in most directions.
- If all cuts of H are at most those of G, then H has at most as many spanning trees, all principal minors of the Laplacian are at most those of G, and Σ μᵢˢ is at most that of G for 0 < s ≤ 1. The Kirchhoff index and the spectral gap are not monotone in this sense (examples in the note).
- For a reversible Markov chain the sparsest cut is at most the harmonic mean of the nontrivial eigenvalues of I − P.
- **Kemeny's constant is less than (n − 1)/h** for every irreducible Markov chain with n states and conductance h. Cheeger's inequality gives 2(n − 1)/h². The constant is best possible: the star has h = 1 and K = n − 3/2.

**Known before.** The formula for Kemeny's constant by forests with two components (Pitman and Tang, Chung and Zeng); Kirchhoff's formula; Foster's theorem. The proofs are short, and parts may be known to experts. We found no earlier version (search of December 29, 2026).

`check.py` (numpy) checks the identities in exact arithmetic with all spanning trees enumerated, and the inequalities on random graphs and chains.
