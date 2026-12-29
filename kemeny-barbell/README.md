# The largest Kemeny constant and relaxation time (simple random walk)

`kemeny-barbell.pdf` (19 pages, not refereed; done with Claude).

**Priority.** The first result below (the exact maximizer of the Kemeny constant for all large n) was first announced by [L. Eriksson](https://doi.org/10.5281/zenodo.25440395) on December 19, 2026, together with the graph in second place. We proved it independently on December 23 and found his paper a few hours after posting; we have read only its abstract so far. We have not found the other results elsewhere.

**Result (first by Eriksson).** For all large n exactly one connected graph of order n has the largest Kemeny constant: two cliques of order k = floor((n+1)/3) joined by a path (a barbell). The maximum is n³/54 + n²/18 + O(n), with a closed form. "Large" is not made explicit. For minimum degree δ ≥ 2 the leading constant is 1/(54(δ−1)), using a resistance bound of Abdi and Ghorbani (arXiv:2609.26699).

**Relaxation time.** For all large n exactly one connected graph has the largest relaxation time 1/(1−λ₂): two cliques of order ceil(n/3) joined by a path. For n ≡ 1 (mod 3) this is not the graph with the largest Kemeny constant. The maximum is n³/54 + n²/54 + (38/135 + κ)n + o(n), κ = 0, −1/27, 1/27 for n ≡ 0, 1, 2 (mod 3). The leading term is due to Aksoy, Chung, Tait and Tobin (2018). Exhaustive search: same graph for all 3 ≤ n ≤ 11.

**Degree-Kirchhoff index.** For R*(G) = Σ d_x d_y R_xy (sum over pairs), Palacios and Renom conjectured that the barbell with three equal parts is best. That is false for every n = 3k ≥ 6. The right proportions are 2n/5, n/5, 2n/5 (factor 1.244 better in the limit; the constant 16/3125 follows from known results on the Gutman index), and for all large n the unique maximizer has floor(n/5) vertices inside the path and two cliques whose orders differ by at most one. The failure for n = 6, 9, 12, 15, 18 is checked in Lean (`../resistance-edge-connectivity/lean/PalaciosRenom.lean`).

**Additive degree-Kirchhoff index.** For Σ (d_x + d_y) R_xy, Palacios's conjecture (three equal parts) is true for all large n = 3k; for all large n the unique maximizer has floor((n+1)/3) vertices inside the path and two cliques whose orders differ by at most one. The leading term n⁴/27 was known (degree distance), and T. Newton ([Zenodo, Nov 20, 2026](https://doi.org/10.5281/zenodo.24407496)) has earlier partial results on this conjecture. Exhaustive for n = 9, 10, 11; false for n = 6.

**Connectivity.** For κ-connected graphs the largest Kemeny constant and the largest relaxation time are n³/(54κ²) + O(n^2.5), and the largest mean hitting time is 4n³/(27κ²) + O(n^2.5). For graphs without bridges: n³/162 and 4n³/81. Extremal shapes: two cliques joined by K_κ × path, or by a chain of triangles. Proof: disjoint paths and contraction. Checks: `connectivity.py`, `connectivity_output.txt`.

**Edge-connectivity (new, Dec 23).** Theorem: in a λ-edge-connected simple graph of order h, every effective resistance is at most (h − 1)/c_λ, where c_λ is the sum of the λ smallest terms of 1, 2, 2, 3, 3, 3, … (c = 1, 3, 5, 8, 11, 14, 18, …). The order h·λ^(−3/2) was known (Aldous–Fill; Ahn, Guha and McGregor); Sauerwald and Zanetti have a better order for large λ, and the sharp bound for λ → ∞ is in `../resistance-connectivity-degree`. We have not found the sharp form for small λ elsewhere. It gives n³/(54 c_λ) for the Kemeny constant and the relaxation time and 4n³/(27 c_λ) for the largest hitting time, sharp for λ ≤ 6: the constants for the Kemeny constant are 1/54, 1/162, 1/270, 1/432, 1/594, 1/756. The proof is one page, and the theorem is checked in Lean (`../resistance-edge-connectivity`, which also has a shorter proof than this note). Checks: `edge_connectivity.py`; `edge_connectivity_search.cpp` is the search that found the extremal chains.

**No K_{r+1}.** For all large n every maximizer of the Kemeny constant among connected graphs without K_{r+1} is two Turán graphs joined by a path. For triangle-free graphs it is unique: with n = 6k + j, both ends have order 2k − 1 (j = 0, 1) or 2k (j = 2, ..., 5). Exhaustive for n = 12, 13, 14. The constant (1 − 1/r)/54 is due to Shmalo.

**Known before (Kemeny constant).** The asymptotics n³/54 were conjectured by Aldous and Fill (Open Problem 6.13) and proved by [Y. Shmalo](https://github.com/yspennstate/maximal-kemeny-constant) with error O(n^(5/2)); he left the exact maximizer and the true size of the error open. The best graph among barbells is due to Faught, Kempton and Knudson (arXiv:2108.01061) for n divisible by 3. That barbells are optimal among all graphs was believed from computations.

**Small n.** Exhaustive search over all connected graphs: the same graph is the only maximizer for 3 ≤ n ≤ 12 except n = 7 (there two triangles and a path with one inner vertex win). For n = 11 these are 1,006,700,565 graphs, for n = 12 they are 164,059,830,476 (all four indices, `exhaustive_n12_output.txt`).

| file | what it does |
| --- | --- |
| `barbell.py` | exact formula for barbells, compared with eigenvalues |
| `closed_forms.py` | exact checks of the formulas in the note |
| `best_barbell.py` | best barbell for 6 ≤ n ≤ 400 |
| `exhaustive.cpp` | all connected graphs, callbacks for nauty's `geng` (compile `geng.c` with `-DOUTPROC=myproc -DSUMMARY=mysum -DMAXN=32 -DWORDSIZE=32`) |
| `relaxation.py` | relaxation time of barbells: frequency equation, expansion, best barbell for n ≤ 300 |
| `exhaustive_relaxation.cpp` | exhaustive search for the relaxation time (compiled like `exhaustive.cpp`) |
| `kirchhoff.py`, `exhaustive_rstar.cpp` | the same checks for the multiplicative degree-Kirchhoff index |
| `additive.py`, `exhaustive_additive.cpp` | the same checks for the additive degree-Kirchhoff index |
| `cliquefree.py`, `cliquefree_r2.py` | exact values for complete r-partite ends |
| `exhaustive_all4.cpp` | all four indices in one run (`geng -c`, or `geng -c -t` for triangle-free graphs) |
| `test_bounds.py` | tests the two key estimates of the proof on perturbed barbells, 150 ≤ n ≤ 1200 |
| `attack.py` | simulated annealing, 11 ≤ n ≤ 18 |
| `perturb.py` | random changes of good barbells, 20 ≤ n ≤ 60 |
