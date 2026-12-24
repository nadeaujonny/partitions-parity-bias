# The largest Kemeny constant (simple random walk)

`kemeny-barbell.pdf` (7 pages, not refereed; done with Claude).

**Result.** For all large n exactly one connected graph of order n has the largest Kemeny constant: two cliques of order k = floor((n+1)/3) joined by a path (a barbell). The maximum is n³/54 + n²/18 + O(n), with a closed form. "Large" is not made explicit. For minimum degree δ ≥ 2 the leading constant is 1/(54(δ−1)), using a resistance bound of Abdi and Ghorbani (arXiv:2609.26699).

**Known before.** The asymptotics n³/54 were conjectured by Aldous and Fill (Open Problem 6.13) and proved by [Y. Shmalo](https://github.com/yspennstate/maximal-kemeny-constant) with error O(n^(5/2)); he left the exact maximizer and the true size of the error open. The best graph among barbells is due to Faught, Kempton and Knudson (arXiv:2108.01061) for n divisible by 3. That barbells are optimal among all graphs was believed from computations.

**Small n.** Exhaustive search over all connected graphs: the same graph is the only maximizer for 3 ≤ n ≤ 11 except n = 7 (there two triangles and a path with one inner vertex win). For n = 11 these are 1,006,700,565 graphs.

| file | what it does |
| --- | --- |
| `barbell.py` | exact formula for barbells, compared with eigenvalues |
| `closed_forms.py` | exact checks of the formulas in the note |
| `best_barbell.py` | best barbell for 6 ≤ n ≤ 400 |
| `exhaustive.cpp` | all connected graphs, callbacks for nauty's `geng` (compile `geng.c` with `-DOUTPROC=myproc -DSUMMARY=mysum -DMAXN=32 -DWORDSIZE=32`) |
| `attack.py` | simulated annealing, 11 ≤ n ≤ 18 |
| `perturb.py` | random changes of good barbells, 20 ≤ n ≤ 60 |
