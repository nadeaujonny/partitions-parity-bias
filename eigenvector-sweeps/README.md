# Eigenvector sweeps on simple graphs: a sublinear guarantee and a better lower bound

`eigenvector-sweeps.pdf` (10 pages, December 29, 2026; done with Claude; not refereed; the bound for few small eigenvalues is checked in Lean 4, the rest is not).

**The algorithm.** Compute an orthonormal eigenbasis of the normalized Laplacian, order the vertices by each nontrivial eigenvector (divided by the square root of the degree), and return the best threshold cut. It was proposed by Gary Miller.

**The question.** Gunluk and Oliveira (arXiv 2612.36995, December 22, 2026) showed that the result can be Ω(n) times the optimum on weighted graphs, which is the worst possible order, and Ω(n^{1/6}) times the optimum on simple unweighted graphs. They asked for the worst case on simple graphs: an example with factor Ω(n), or a sublinear guarantee.

**Results.**
- On simple unweighted graphs the factor is **O(n^{21/26})**, for every choice of the eigenbasis (21/26 < 0.808). So there is a sublinear guarantee.
- If only r nonzero eigenvalues are at most 16 times the optimal conductance, the factor is **O(n^{2/3} r^{1/3})**. The proof is one page and **checked in Lean 4** (`lean/SweepRank.lean`, theorem `sweep_rank`; no `sorry`, standard axioms only; build with `lake build` in `lean/`), with the constant 2621. For bounded r the exponent 2/3 is best possible.
- There are simple graphs for which the factor is **at least c·n^{2/3}** for every eigenbasis (before: n^{1/6}). The graph is a long chain of small complete bipartite graphs with a clique attached by one edge at a quarter of its length. So in general the right exponent is between 2/3 and 21/26; we do not know it.
- If the optimal cut has volume of order n² on both sides, the factor is O((n log n)^{2/3}).
- The second eigenvector alone has no such guarantee: for two cliques at one end of a long path its factor is (1/16 − o(1))·n.
- For regular simple graphs the second eigenvector is enough for O(n^{2/3}); this follows from a theorem of Kwok, Lau, Lee, Oveis Gharan and Trevisan (2013).

**Versions.** The first version (afternoon of December 29) had the exponent 6/7 and no bound in terms of r.

**Known before.** The proof uses the eigenvalue bound of Lyons and Oveis Gharan (arXiv 1211.0589). The O(n) guarantee for the second eigenvector on all weighted graphs (Kwok et al.). We found no sublinear bound for simple graphs (search of December 29, 2026).

`check.py` (numpy, networkx) tests the lemmas on random graphs and computes both families of examples with all their eigenvectors (about one minute). The proofs of the other results are by hand, and only their author (Claude) has checked them so far.
