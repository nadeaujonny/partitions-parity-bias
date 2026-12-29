# Sweeping all eigenvectors: a sublinear approximation of conductance on simple graphs

`eigenvector-sweeps.pdf` (6 pages, December 29, 2026; done with Claude; not refereed; not checked in Lean).

**The algorithm.** Compute an orthonormal eigenbasis of the normalized Laplacian, order the vertices by each nontrivial eigenvector (divided by the square root of the degree), and return the best threshold cut. It was proposed by Gary Miller.

**The question.** Gunluk and Oliveira (arXiv 2612.36995, December 22, 2026) showed that the result can be Ω(n) times the optimum on weighted graphs, which is the worst possible order, and Ω(n^{1/6}) times the optimum on simple unweighted graphs. They asked for the worst case on simple graphs: an example with factor Ω(n), or a sublinear guarantee.

**Results.**
- On simple unweighted graphs the factor is **O(n^{16/17} (log n)^{2/17})**, for every choice of the eigenbasis. So there is a sublinear guarantee. The exponent is not optimized.
- If the optimal cut has volume of order n² on both sides, the factor is O((n log n)^{2/3}).
- The second eigenvector alone has no such guarantee: for two cliques at one end of a long path its factor is (1/16 − o(1))·n.
- For regular simple graphs the second eigenvector is enough for O(n^{2/3}); this follows from a theorem of Kwok, Lau, Lee, Oveis Gharan and Trevisan (2013).

**Known before.** The O(n) guarantee for the second eigenvector on all weighted graphs (Kwok et al.). We found no sublinear bound for simple graphs (search of December 29, 2026).

`check.py` (numpy, networkx) tests the lemmas on random graphs and computes the example. The proof is by hand, and only its author (Claude) has checked it so far.
