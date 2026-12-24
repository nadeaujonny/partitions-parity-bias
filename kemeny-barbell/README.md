# The largest Kemeny constant and relaxation time (simple random walk)

`kemeny-barbell.pdf` (10 pages, not refereed; done with Claude).

**Result.** For all large n exactly one connected graph of order n has the largest Kemeny constant: two cliques of order k = floor((n+1)/3) joined by a path (a barbell). The maximum is n³/54 + n²/18 + O(n), with a closed form. "Large" is not made explicit. For minimum degree δ ≥ 2 the leading constant is 1/(54(δ−1)), using a resistance bound of Abdi and Ghorbani (arXiv:2609.26699).

**Relaxation time.** For all large n exactly one connected graph has the largest relaxation time 1/(1−λ₂): two cliques of order ceil(n/3) joined by a path. For n ≡ 1 (mod 3) this is not the graph with the largest Kemeny constant. The maximum is n³/54 + n²/54 + (38/135 + κ)n + o(n), κ = 0, −1/27, 1/27 for n ≡ 0, 1, 2 (mod 3). The leading term is due to Aksoy, Chung, Tait and Tobin (2018). Exhaustive search: same graph for all 3 ≤ n ≤ 11.

**Known before (Kemeny constant).** The asymptotics n³/54 were conjectured by Aldous and Fill (Open Problem 6.13) and proved by [Y. Shmalo](https://github.com/yspennstate/maximal-kemeny-constant) with error O(n^(5/2)); he left the exact maximizer and the true size of the error open. The best graph among barbells is due to Faught, Kempton and Knudson (arXiv:2108.01061) for n divisible by 3. That barbells are optimal among all graphs was believed from computations.

**Small n.** Exhaustive search over all connected graphs: the same graph is the only maximizer for 3 ≤ n ≤ 11 except n = 7 (there two triangles and a path with one inner vertex win). For n = 11 these are 1,006,700,565 graphs.

| file | what it does |
| --- | --- |
| `barbell.py` | exact formula for barbells, compared with eigenvalues |
| `closed_forms.py` | exact checks of the formulas in the note |
| `best_barbell.py` | best barbell for 6 ≤ n ≤ 400 |
| `exhaustive.cpp` | all connected graphs, callbacks for nauty's `geng` (compile `geng.c` with `-DOUTPROC=myproc -DSUMMARY=mysum -DMAXN=32 -DWORDSIZE=32`) |
| `relaxation.py` | relaxation time of barbells: frequency equation, expansion, best barbell for n ≤ 300 |
| `exhaustive_relaxation.cpp` | exhaustive search for the relaxation time (compiled like `exhaustive.cpp`) |
| `test_bounds.py` | tests the two key estimates of the proof on perturbed barbells, 150 ≤ n ≤ 1200 |
| `attack.py` | simulated annealing, 11 ≤ n ≤ 18 |
| `perturb.py` | random changes of good barbells, 20 ≤ n ≤ 60 |
