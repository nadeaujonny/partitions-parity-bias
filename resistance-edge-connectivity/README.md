# A sharp bound for effective resistance in terms of edge-connectivity

`resistance-edge-connectivity.pdf` (December 23, 2026, revised December 24 with a shorter proof and December 28 with a corrected credit; done with Claude; not refereed, but the theorem is checked in Lean, see below).

**Theorem.** In a simple λ-edge-connected graph with h vertices, where every edge is a unit resistor, the effective resistance between any two vertices is at most (h − 1)/c_λ. Here c_λ is the sum of the λ smallest terms of 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, …, so c = 1, 3, 5, 8, 11, 14, 18, 22, …

- The constant is best possible for λ ≤ 6 (path, chain of triangles, square of a path, and three more chains). For λ ≥ 7 we do not know. For λ → ∞ the bound is far from the truth: the best bound is (2 + o(1))h/λ², see [`../resistance-connectivity-degree`](../resistance-connectivity-degree).
- Known before: the order of magnitude h·λ^(−3/2) (Aldous and Fill; Ahn, Guha and McGregor 2013). Sauerwald and Zanetti (2019) have the better order h·log λ/λ² for large λ; we had missed that until December 28. We have not found the sharp form elsewhere.
- Proof: order the vertices by potential; linear programming duality; the dual variable is a projection onto the monotone sequences, and its variational inequality is used once. (The first version used isotonic regression and Karamata's inequality.)

## Lean proof

Folder [`lean`](lean): Lean 4.33.1 with Mathlib v4.33.1. No `sorry`, no `native_decide`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`. Build with `lake exe cache get` and `lake build`.

| file | what is proved |
| --- | --- |
| `ResistanceBound.lean` | `effectiveResistance_le`: the theorem above for every λ ≥ 1, with Mathlib's `IsEdgeConnected` and `lapMatrix`. `interval_inequality`: the inequality behind it. Existence and uniqueness of the potential difference. |
| `Sharpness.lean` | `sharp_one`, `sharp_two`: equality for the ends of a path (λ = 1) and of a chain of triangles (λ = 2), for every length. |
| `PalaciosRenom.lean` | `palacios_renom_false_6`, `_9`, `_12`, `_15`, `_18`: the conjecture of Palacios and Renom (2011) on the multiplicative degree-Kirchhoff index fails for these orders (see `../kemeny-barbell`). For n = 9 the conjectured graph has 1412/3 and two K₄ joined by a path with one inner vertex have 588. |

Not formalized: sharpness for λ = 3, …, 6, the consequences for random walks, and the exact maximizers for large n.


Files: `edge_connectivity.py` (tests every step of the proof in rational arithmetic at 3000 random configurations, the theorem on all graphs with at most 7 vertices, and the extremal graphs), `edge_connectivity_output.txt`, `edge_connectivity_search.cpp` (the annealing search that found the chains), `connectivity_lib.py`.

Used in [`../kemeny-barbell`](../kemeny-barbell) for random walks.
