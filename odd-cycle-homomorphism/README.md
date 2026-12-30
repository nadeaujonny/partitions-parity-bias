# Spectral bipartiteness of graphs that map to an odd cycle

`odd-cycle-homomorphism.pdf` (4 pages, December 30, 2026; done with Claude; not refereed).

**Theorem.** Let k be odd and let G be a graph with n vertices that has a homomorphism to the cycle C_k. Then **λ₁ + λₙ ≤ (4n/k) sin²(π/(2k))** for the largest and smallest adjacency eigenvalue, and the smallest signless Laplacian eigenvalue has the same bound. Equality for balanced blow-ups of C_k.

By a theorem of Messuti and Schacht (2015) this covers all graphs with odd girth at least k = 2l + 1 and minimum degree larger than 3n/(4l). Without such a condition it is false for small k (Higman–Sims graph).

**Proposition (continuous).** On a circle with density σ, ∫σ = 1, the first positive eigenvalue of (σ²f′)′ = −μσf is at most 4π², with equality for σ = 1 − ε cos 2πx. The test functions are Kepler orbits.

**Question.** Does the bound hold for all graphs with circular chromatic number less than 2 + 1/(l − 1), k = 2l + 1? `circular_cliques.py` found no counterexample for small circular cliques.

**Lean.** `lean/OddCycle.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only; `lake build` in `lean/`): `odd_cycle_adjacency` and `odd_cycle_signless`, both inequalities of the theorem, complete. On paper only: equality, the corollary, the proposition.

`python3 check.py` (numpy) tests everything on random examples. We found no earlier version (search of December 30, 2026).
