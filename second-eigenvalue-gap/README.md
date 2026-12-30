# The sharp gap between the second largest adjacency and Laplacian eigenvalues

`second-eigenvalue-gap.pdf` (4 pages, December 29, 2026; done with Claude; not refereed; the inequality is checked in Lean 4, the case of equality is not).

Let λ and μ be the second largest eigenvalues of the adjacency matrix and of the Laplacian of a connected graph, and k = ⌈λ⌉.

**Theorem.** If λ > 2, then **μ ≥ λ + 1 + (k + 2 − √(k² + 4k))/2**, with equality only for two complete graphs K_{k+1} joined by one edge.

**Lean.** `lean/SecondGap.lean` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only; build with `lake build` in `lean/`): theorem `second_eigenvalue_gap`, the inequality for all connected simple graphs with λ > 2.

**Consequence.** For every k ≥ 3 the smallest possible μ, given that λ ≥ t, is exactly k + 1 for k − 1 < t ≤ k − g, where g is the last term of the bound, and it jumps by at least g after that.

**Known before.** μ ≥ λ + 1: T. Cazenave (arXiv 2611.03879). μ ≥ λ + 1 + 1/(2k) for λ > 2: N. Gupta (alphaXiv, December 20, 2026), with a method that we follow. The case λ ≤ 2, and the eigenvalues of the extremal graph: Q. Zhu and J. Wang (Hexagon 2611.01220). The constant here is about twice the one of Gupta and cannot be improved for any k. We found no earlier proof of it (search of December 29, 2026).

**Conjecture (all k).** If λ_k ≥ 1, then μ_k ≥ λ_k + 1 for the k-th largest eigenvalues. True for all connected graphs with at most 10 vertices (`allk.py`), for all 1,006,700,565 with 11 vertices (`allk.c`, for nauty's `geng`; December 30) and for all bipartite graphs; equality for the Petersen graph at k = 6. Proved for every graph and every k: μ_k ≥ ⌈λ_k⌉, see `../eigenvalue-sums`. The conjecture is true for every k if all degrees are odd, see `../cut-sign-change` (December 30).

`check.py` (numpy, needs `geng` from nauty) checks all 11,989,733 connected graphs with 6 to 10 vertices. `python3 check.py 9 geng` takes a few seconds.
