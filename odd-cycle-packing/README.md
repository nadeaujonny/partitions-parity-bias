# Packing odd cycles in graphs without triangles and pentagons

`odd-cycle-packing.pdf` (3 pages, December 30, 2026; done with Claude; not refereed; not checked in Lean).

Erdős conjectured that every triangle-free graph with n vertices can be made bipartite by deleting at most n²/25 edges. The analogous bound for graphs without triangles and pentagons is n²/49. **Neither conjecture is proved here.**

**Theorem 1 (fractional version).** If the odd girth is at least K, K = 5 or 7, then edge weights of total size at most **n²/K²** suffice to give every odd cycle weight at least 1.

**Theorem 2.** If G has a homomorphism to a graph H of odd girth at least K (K = 5 or 7) without an odd-K₅ minor, for example to a planar graph, then G can be made bipartite by deleting at most **n²/K²** edges.

For K = 5 both follow from known results (Erdős, Faudree, Pach, Spencer 1988, and Guenin 2001). For K = 7 we found no earlier version (search of December 30, 2026).

**Idea.** Take a fractional packing of odd cycles and count the degrees along the cycles in two ways. A vertex has at most (c − K + 4)/2 neighbours on an odd cycle of length c. Theorem 2 then uses Guenin's theorem.

`python3 check.py` (numpy, scipy, networkx) solves the linear programs for known and random graphs.
