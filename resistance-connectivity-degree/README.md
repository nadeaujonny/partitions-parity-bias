# Sharp resistance and relaxation time bounds for given minimum degree and edge-connectivity

`resistance-connectivity-degree.pdf` (17 pages, December 28, 2026; done with Claude; not refereed; the main theorem is checked in Lean, see below).

G is a simple graph with h vertices, minimum degree ≥ δ and edge-connectivity ≥ λ (1 ≤ λ ≤ δ). Every edge is a unit resistor.

**Theorem.** As δ → ∞, uniformly in λ, every effective resistance is at most

(1 + o(1)) · (h/δ) · Φ, with Φ = 1/λ + 1/max(λ, δ − λ),

and the constant is best possible. The extremal graphs are chains of cliques with one vertex between consecutive cliques; the structure changes at λ = δ/2.

- **λ-edge-connected simple graphs:** at most (2 + o(1))h/λ² as λ → ∞, best possible.
- **Bounded h/δ:** the largest resistance is a step function, (⌊h/δ⌋ − 1)Φ + 2/δ up to a factor 1 + o(1).
- **d-regular graphs:** Φ is replaced by 1/(d·g(λ/d)), where g(u) = u(1 − u) for u ≤ 1/2 and 2u − u² − 1/2 for u ≥ 1/2. For 1/2 < λ/d < 1 the extremal chains have two vertices between consecutive cliques. Best possible as d → ∞ (if d is even, every cut is even, so round λ up to an even number).
- **Relaxation time of d-regular graphs with n vertices:** at most (1 + o(1))·n²/(8d·g(λ/d)), same sharpness.
- **κ-connected graphs (vertex-connectivity) with minimum degree δ:** at most (1 + o(1))(h/δ + 1)/κ, with no change at δ/2; the relaxation time of a κ-connected d-regular graph is at most (1 + o(1))·n²/(8κ).
- **Hitting times of d-regular graphs:** at most (1 + o(1))·n²/(2d·g(λ/d)) when d → ∞ and n/d → ∞, same sharpness.
- **The next term for λ-edge-connected graphs:** if the best bound is R ≤ h/γ(λ), then **for all sufficiently large λ** γ(λ) = (λ² − λ + 4)/2 if λ is even, and the same minus (m + 1)/(2m² − 1), m = (λ + 1)/2, if λ is odd. Explicit chains show γ(λ) ≤ these values for every λ ≥ 6. The proof of equality is by hand, long, and gives no usable bound for “sufficiently large”.
- **Random walks on λ-edge-connected graphs with n vertices, for every fixed λ:** the largest Kemeny constant and relaxation time are (1 + o(1))·n³/(54γ(λ)), the largest hitting time is (1 + o(1))·4n³/(27γ(λ)). Before, we had this for λ ≤ 6 (`../kemeny-barbell`).
- **Conjecture:** equality already for every λ ≥ 13. A search over periodic chains finds exactly these values for λ = 13, …, 24 and for ten larger λ up to 64, and a second search over the graphs themselves agrees for λ = 13, …, 19. For λ = 7, …, 12 it finds better chains: 20, 27, 36, 46, 56, 67.7947 (the graphs are in `record_chains.jsonl`).

**Known before.** Sauerwald and Zanetti (arXiv:1903.01342) have R = O(h/(δλ) + h·log δ/δ²). H. Zhu (arXiv:2609.06818, Theorem 1.6) has the sharp relaxation time bound for regular graphs of growing degree when the edge-connectivity is *fixed*. New here, as far as we can find: no logarithm, the constants, and connectivity that grows with the degree.

**Limits.** Asymptotic: the error term O(δ^(−1/7)) says nothing useful for small degrees. For λ ≤ 6 the exact constants are in [`../resistance-edge-connectivity`](../resistance-edge-connectivity).

## Lean proof

Folder [`lean`](lean): Lean 4.33.1 with Mathlib v4.33.1. No `sorry`, no `native_decide`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`. Build with `lake exe cache get` and `lake build`.

| file | what is proved |
| --- | --- |
| `DegreeBound.lean` | `effectiveResistance_le_asymptotic`: for every ε > 0 there is D such that for all δ ≥ D and 1 ≤ λ ≤ δ, every effective resistance is at most (1 + ε)(h/δ)(1/λ + 1/max(λ, δ − λ)). `resistance_mul_le_explicit`: the explicit inequality behind it. `effectiveResistance_le_two_div_sq`: at most (1 + ε)·2h/λ² in λ-edge-connected graphs, for large λ. |
| `DegreeSharp.lean` | `exists_large_resistance`: for 1 ≤ λ ≤ δ and every n, a graph with (n + 1)(δ + 1) + n vertices, minimum degree ≥ δ and edge-connectivity ≥ λ that has a resistance of at least n(1/λ + 1/max(λ, δ − λ)). |
| `ResistanceBound.lean` | copied from `../resistance-edge-connectivity/lean`: definitions, and existence of the potential. |

Not formalized: the regular case, the step function, relaxation and hitting times, and the next term γ(λ).

Files: `check.py` (needs numpy, scipy, networkx; a few minutes) tests the main lemma by linear programming, the extremal graphs, and the inequality used for the relaxation time; `check_output.txt`. `chain_search.py` searches for periodic chains with large resistance, `graph_search.cpp` searches over the graphs themselves. `chain_check.py` builds the graphs that the first search finds and checks their edge-connectivity. `odd_chain.py` (needs sympy) is the computation for odd λ. `local_check.py` (sympy) verifies the three extremal cluster types in the proof of equality as identities in λ, and `segment_check.py` (numpy) tests the inequality for the other types numerically.
