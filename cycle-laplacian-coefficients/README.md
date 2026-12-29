# The cycle has the smallest Laplacian coefficients for given edge-connectivity

`cycle-laplacian-coefficients.pdf` (6 pages, December 29, 2026; done with Claude; not refereed; not checked in Lean).

G has n vertices and positive edge weights, and every edge cut has weight at least λ (unit weights: a λ-edge-connected multigraph). c_k is the weighted number of rooted spanning forests with k trees, which is up to sign a coefficient of the characteristic polynomial of the Laplacian. μ₂, …, μₙ are the positive eigenvalues.

**Theorem.** λ·c_{k+1} ≤ (n² − k²)/((k+1)(2k+1)) · c_k for 1 ≤ k ≤ n − 1, with equality for the cycle with weights λ/2.

**Consequences**, each with the cycle with weights λ/2 as the extremal graph:
- Every c_k is smallest for the cycle: c_k ≥ (λ/2)^(n−k) · (n/k) · C(n+k−1, 2k−1).
- The sum of 1/(μᵢ + τ) is largest for the cycle, for every τ ≥ 0.
- The sum of μᵢ^(−s) is largest for the cycle, for 0 < s < 1. This was a conjecture in [`../kirchhoff-edge-connectivity`](../kirchhoff-edge-connectivity), where we proved that for s ≥ 1 the path is extremal. At s = 1 the two are tied.
- The sum of μᵢ^s is smallest for the cycle, for 0 < s ≤ 1. For s = 1/2 the bound is √(2λ)·cot(π/(2n)).

**Proof idea.** Count pairs (forest with k + 1 trees, edge that joins two of them) in two ways, with weights that depend only on the orders of the trees. The weights have a closed form that makes the count constant for the cycle.

**Heat kernel.** The note also has a conjecture for the sum of e^(−tμᵢ): for each fixed t the path or the cycle is extremal. Proved for large t (path) and for small t depending on n (cycle), searched for n ≤ 8. The analogous statement for all completely monotone functions is false.

**Known before.** Ok and Thomassen (2017): the case of spanning trees (real weights: Gutekunst and Williamson 2020). Teranishi (2005): the analogous bound for unrooted forests, with the same double counting but without the need for weights. We found no earlier version for rooted forests or for the eigenvalue sums (search of December 29, 2026).

`check.py` (standard library only) checks the weights, the identities and the theorem in exact arithmetic.
