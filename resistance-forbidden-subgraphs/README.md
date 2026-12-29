# Effective resistance in graphs with forbidden subgraphs

`resistance-forbidden-subgraphs.pdf` (9 pages, December 28, 2026; done with Claude; not refereed; the main theorem below, bound and sharpness, is checked in Lean; so is the bound for C₄; the rest is not).

G is a simple graph with h vertices, minimum degree ≥ δ and edge-connectivity ≥ λ (1 ≤ λ ≤ δ). Every edge is a unit resistor. Put Φ = 1/λ + 1/max(λ, δ − λ).

**Theorem.** If F has chromatic number r + 1 ≥ 3 and G is F-free, every effective resistance is at most

(1 + o(1)) · ((r − 1)/r) · (h/δ) · Φ as δ → ∞, uniformly in λ, and the constant is best possible.

So, as in the Erdős–Stone theorem, only the chromatic number of F matters. For triangle-free graphs the bound is half of the one for all graphs.

**More generally**, h/δ is replaced by h/M(δ), where M(δ) is the smallest order of an F-free graph of average degree ≥ δ, under a mild regularity condition. This is best possible for

| forbidden | M(δ) ~ |
| --- | --- |
| K_{2,t+1} (C₄ for t = 1) | δ²/t |
| K_{3,3} | δ^{3/2} |
| all cycles shorter than 6, 8 or 12 | 2δ², 2δ³, 2δ⁵ |
| C₄ and all odd cycles | 2δ² |

The smallest positive Laplacian eigenvalue is at least (1 − o(1))·8M(δ)/(Φh²), also best possible.

**Random walks.** If F has chromatic number r + 1 ≥ 3 and n/δ → ∞, all mean hitting times of the simple random walk in F-free graphs with n vertices are at most (1 + o(1))·(4/27)·((r − 1)/r)²·(n³/δ)·Φ, best possible. The relaxation time and the Kemeny constant are at most the same expression with 1/54 in place of 4/27, also best possible. Without a forbidden subgraph the factor ((r − 1)/r)² is 1.

**Proof idea.** A stretch of the potential with too few vertices cannot contain a cluster: a cluster would contain an F-free subgraph of average degree close to δ on fewer than M(δ) vertices. So only a few vertices lie inside, and the optimization problem from [`../resistance-connectivity-degree`](../resistance-connectivity-degree) applies. The extremal graphs are chains of extremal F-free graphs.

**Priority.** A search on December 28, 2026 found no earlier result of this kind. For the diameter the corresponding problem goes back to Erdős, Pach, Pollack and Tuza (1989) and is open for K_r with r ≥ 4 in general.

## Lean proof

Folder [`lean`](lean): Lean 4.33.1 with Mathlib v4.33.1. No `sorry`, no `native_decide`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`. Build with `lake exe cache get` and `lake build`.

| file | what is proved |
| --- | --- |
| `CliqueFree.lean` | `effectiveResistance_le_cliqueFree`: for r ≥ 2 and ε > 0 there is D such that for all δ ≥ D and 1 ≤ λ ≤ δ every effective resistance in a K_{r+1}-free graph is at most (1 + ε)((r − 1)/r)(h/δ)Φ. `effectiveResistance_le_triangleFree`: the case r = 2. `effectiveResistance_le_fourCycleFree`: at most (1 + ε)(h/δ²)Φ without C₄. `resistance_mul_le_of_clusters`: the common step, for any graph in which clusters have more than A vertices. |
| `CliqueFreeSharp.lean` | `exists_large_resistance_cliqueFree`: for δ ≤ (r − 1)q and every n, an r-colourable graph with (n + 1)rq + n vertices, minimum degree ≥ δ and edge-connectivity ≥ λ that has a resistance of at least nΦ. |
| `ErdosStone.lean` | **The main theorem.** `effectiveResistance_le_free`: for r ≥ 2, a finite (r + 1)-colourable graph F and ε > 0 there is D such that for all δ ≥ D and 1 ≤ λ ≤ δ every effective resistance in an F-free graph is at most (1 + ε)((r − 1)/r)(h/δ)Φ. `exists_large_resistance_free`: if F is not r-colourable, there are F-free graphs with (n + 1)rq + n vertices, δ ≤ (r − 1)q, and a resistance of at least nΦ. Uses the Erdős–Stone theorem from Mathlib. |
| the other files | copied from `../resistance-connectivity-degree/lean`. |

Not formalized: families of forbidden graphs, the version with M(δ), the sharpness for C₄, the other rows of the table, the eigenvalue, random walks.

`check_chains.py` (numpy, networkx; seconds) builds the chains for small cases and checks degrees, connectivity, girth, codegrees, resistance and the eigenvalue; `check_output.txt`. `check_hitting.py` computes hitting times in the extremal graphs for δ = 10 and n ≤ 5000, `check_relaxation.py` the relaxation times and Kemeny constants for n ≤ 3000.
