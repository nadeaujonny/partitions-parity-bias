# A sharp bound for effective resistance in terms of edge-connectivity

`resistance-edge-connectivity.pdf` (4 pages, December 23, 2026; done with Claude; not refereed).

**Theorem.** In a simple λ-edge-connected graph with h vertices, where every edge is a unit resistor, the effective resistance between any two vertices is at most (h − 1)/c_λ. Here c_λ is the sum of the λ smallest terms of 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, …, so c = 1, 3, 5, 8, 11, 14, 18, 22, …

- The constant is best possible for λ ≤ 6 (path, chain of triangles, square of a path, and three more chains). For λ ≥ 7 we do not know.
- Known before: the order of magnitude h·λ^(−3/2) (Aldous and Fill; Ahn, Guha and McGregor 2013; Sauerwald and Zanetti 2019). We have not found the sharp form elsewhere.
- Proof: order the vertices by potential; linear programming duality; the dual variable is an isotonic regression; one tangent inequality and Karamata's inequality.

Files: `edge_connectivity.py` (tests every step of the proof in rational arithmetic at 3000 random configurations, the theorem on all graphs with at most 7 vertices, and the extremal graphs), `edge_connectivity_output.txt`, `edge_connectivity_search.cpp` (the annealing search that found the chains), `connectivity_lib.py`.

Used in [`../kemeny-barbell`](../kemeny-barbell) for random walks.
