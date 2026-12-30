# The largest and the smallest eigenvalue of a graph with large odd girth

`odd-girth-eigenvalue-sum.pdf` (5 pages, December 30, 2026; done with Claude; not refereed).

λ₁ ≥ … ≥ λₙ are the adjacency eigenvalues of a graph with n vertices. γₖ is the supremum of (λ₁ + λₙ)/n over all graphs without odd cycles shorter than k.

**Theorem.** If G has no odd cycle of length at most 2r + 1, then **λ₁ + λₙ ≤ 10⁹ n / r³**. So **γₖ = Θ(k⁻³)**.

**Theorem 2.** For the smallest eigenvalue qₙ of the signless Laplacian of such a graph, **qₙ ≤ 10⁶ n / r³**, also the right order. Abiad, Kumar and Pragada (arXiv 2609.00210) suggested to study this quantity. (Added later: the constant 10⁶ can be replaced by π² + o(1), see `diameter-algebraic-connectivity/`.)

The first theorem answers a question of Abiad, Taranchuk and van Veluw (arXiv 2507.17492), who proved O(k⁻¹). Yip (arXiv 2509.06611) proved O(k⁻³ (log k)³). Wang (arXiv 2610.05172) proved O(k⁻³ (log k)²), proved O(k⁻³) for regular graphs, and showed that moments of the spectrum alone cannot remove the logarithms. The lower bound comes from the cycle Cₖ. We made no attempt to find a good constant.

**Idea.** Balls of radius r are bipartite, so the Perron vector can be given alternating signs inside a ball. A cutoff around a set K gives (λ₁ + λₙ) m(K) h³ ≤ 125 |U| m(U), where U is the set of vertices within distance h of K and m is the mass of the Perron vector. Then half of the mass is covered by separated clusters. Clusters of small mass get a small h, and this costs less than the small mass gains.

**Lean.** `lean/OddGirth.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only; `lake build` in `lean/`): `odd_girth_bound` and `odd_girth_signless` are the complete theorems with the constants 10⁹ and 10⁶.

`python3 check.py` (numpy, networkx) tests the inequalities for one cluster on 1,500 random graphs. We found no earlier proof (search of December 30, 2026).
