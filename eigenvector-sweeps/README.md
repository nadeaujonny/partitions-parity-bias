# Eigenvector sweeps on simple graphs: a sublinear guarantee and a better lower bound

`eigenvector-sweeps.pdf` (9 pages, December 29, 2026; done with Claude; not refereed; not checked in Lean).

**The algorithm.** Compute an orthonormal eigenbasis of the normalized Laplacian, order the vertices by each nontrivial eigenvector (divided by the square root of the degree), and return the best threshold cut. It was proposed by Gary Miller.

**The question.** Gunluk and Oliveira (arXiv 2612.36995, December 22, 2026) showed that the result can be Ω(n) times the optimum on weighted graphs, which is the worst possible order, and Ω(n^{1/6}) times the optimum on simple unweighted graphs. They asked for the worst case on simple graphs: an example with factor Ω(n), or a sublinear guarantee.

**Results.**
- On simple unweighted graphs the factor is **O(n^{10/11} (log n)^{2/11})**, for every choice of the eigenbasis. So there is a sublinear guarantee.
- There are simple graphs for which the factor is **at least c·n^{2/3}** for every eigenbasis (before: n^{1/6}). The graph is a long chain of small complete bipartite graphs with a clique attached by one edge at a quarter of its length. So the right exponent is between 2/3 and 10/11; we do not know it.
- If the optimal cut has volume of order n² on both sides, the factor is O((n log n)^{2/3}).
- The second eigenvector alone has no such guarantee: for two cliques at one end of a long path its factor is (1/16 − o(1))·n.
- For regular simple graphs the second eigenvector is enough for O(n^{2/3}); this follows from a theorem of Kwok, Lau, Lee, Oveis Gharan and Trevisan (2013).

**Known before.** The O(n) guarantee for the second eigenvector on all weighted graphs (Kwok et al.). We found no sublinear bound for simple graphs (search of December 29, 2026).

`check.py` (numpy, networkx) tests the lemmas on random graphs and computes both families of examples with all their eigenvectors (about one minute). The proof is by hand, and only its author (Claude) has checked it so far.
