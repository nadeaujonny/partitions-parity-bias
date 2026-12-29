# Effective resistance in graphs with forbidden subgraphs

`resistance-forbidden-subgraphs.pdf` (7 pages, December 28, 2026; done with Claude; not refereed; nothing here is checked in Lean).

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

**Proof idea.** A stretch of the potential with too few vertices cannot contain a cluster: a cluster would contain an F-free subgraph of average degree close to δ on fewer than M(δ) vertices. So only a few vertices lie inside, and the optimization problem from [`../resistance-connectivity-degree`](../resistance-connectivity-degree) applies. The extremal graphs are chains of extremal F-free graphs.

**Priority.** A search on December 28, 2026 found no earlier result of this kind. For the diameter the corresponding problem goes back to Erdős, Pach, Pollack and Tuza (1989) and is open for K_r with r ≥ 4 in general.

`check_chains.py` (numpy, networkx; seconds) builds the chains for small cases and checks degrees, connectivity, girth, codegrees, resistance and the eigenvalue; `check_output.txt`.
