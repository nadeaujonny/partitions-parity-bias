# Cuts control Laplacians on average

`cuts-average-laplacian.pdf` (7 pages, December 29, 2026; done with Claude; not refereed; the trace inequality and the bound for Kemeny's constant are checked in Lean 4).

G and H are weighted graphs on the same n vertices, ∂(S) is the weight of the cut S, T is a random spanning tree of G, and S_e is one side of T − e.

**Identity.** tr(L_G⁺ L_H) = E Σ_{e ∈ T} ∂_H(S_e)/∂_G(S_e).

**Consequences.**
- If a ≤ ∂_H(S)/∂_G(S) ≤ b for all cuts, then a ≤ harmonic mean ≤ geometric mean ≤ arithmetic mean ≤ b for the n − 1 generalized eigenvalues of (L_H, L_G). Single eigenvalues can be far outside of [a, b]. So a cut sparsifier is a spectral sparsifier in most directions: if the cuts agree within 1 ± ε, most eigenvalues are within 1 ± O(√ε).
- **√ε is the right order, and the constant is best possible.** On three vertices, take the path with the edges 01 (weight 1) and 12 (weight ε), and move the light edge from 12 to 02. All cuts agree up to a factor 1 + ε, but the eigenvalues are 1 + ε/2 ± √(ε + ε²/4). Copies glued at a vertex give this for all eigenvalues at once. If all cut ratios are in [1/α, α], then mean (√λ − 1/√λ)² ≤ 2(α − 1), and a path with weights 1, ε, ε², … shows that the constant 2 is best possible.
- If all cuts of H are at most those of G, then H has at most as many spanning trees, all principal minors of the Laplacian are at most those of G, and Σ μᵢˢ is at most that of G for 0 < s ≤ 1. **These are the only powers:** for every s < 0 (for example the Kirchhoff index, s = −1) and every s > 1 there are counterexamples. The spectral gap is not monotone either.
- More generally Σ f(μᵢ) is monotone if f′ = 1/ψ with a Bernstein function ψ, or if f′ is c plus the Laplace transform of a positive measure of mass c. For the heat trace this gives tr e^(−tL_G) − tr e^(−tL_H) ≤ t (tr L_G − tr L_H). We do not know all such f.
- For a reversible Markov chain the sparsest cut is at most the harmonic mean of the nontrivial eigenvalues of I − P.
- **Kemeny's constant is less than (n − 1)/h** for every irreducible Markov chain with n states and conductance h. Cheeger's inequality gives 2(n − 1)/h². The constant is best possible: the star has h = 1 and K = n − 3/2.

**Lean.** `lean/CutTrace.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only; build with `lake build` in `lean/`):
- `trace_nonneg`: if M is symmetric and invertible with off-diagonal entries ≤ 0 and row sums ≥ 0, and X is symmetric with 1_Sᵀ X 1_S ≥ 0 for all sets S, then tr(M⁻¹X) ≥ 0. The proof is elementary, by elimination of one vertex, without spanning trees.
- `trace_le`: the bound tr(M⁻¹H) ≤ b·n for two Laplacians with one vertex deleted.
- `kemeny_le_conductance`: Σ_v π_v h(u, v) ≤ (n − 1)/c for every finite Markov chain with a positive stationary distribution and conductance at least c > 0, where h(u, v) are the hitting times. Reversibility is not needed.

The identity, the sharpness examples and the results on powers and other functions are not in Lean.

**Known before.** The formula for Kemeny's constant by forests with two components (Pitman and Tang, Chung and Zeng); Kirchhoff's formula; Foster's theorem. The proofs are short, and parts may be known to experts. We found no earlier version (search of December 29, 2026).

`check.py` (numpy) checks the identities in exact arithmetic with all spanning trees enumerated, and the inequalities on random graphs and chains. `check_sharp.py` (numpy, scipy) checks the sharp example exactly, for all cuts and n ≤ 11, and the statements on powers and other functions numerically.
