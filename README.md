# Inequalities and asymptotics for partitions with parts separated by parity

Note: `parity-bias.pdf` (18 pages), source `parity-bias.tex`. Responds to Alanazi, Kalita, Mahanta and Saikia, arXiv:2611.38934.

Results
1. Thm 1.1 (Conj. 10.1, first part): in Convention (BW), q^eu_od(n) > q^ou_ed(n) for every even n >= 4 except n = 6. Explicit injection.
2. Thm 1.2 (Conj. 10.3, both parts): q^od_eu(n) > 5 q^eu_od(n) for even n >= 2 (Convention A), and for odd n exactly when n >= 61 (the range AKMS Remark 10.6 observed numerically; odd103.py; also proved earlier, on 12-03, by another method in FlareZ123/sniper); p^ed_ou(n) > 2 p^ou_ed(n) exactly for n = 23 and n >= 25 (BW).
3. Thm 1.3: p^od_eu(n) < p^ou_ed(n) for all n >= 5 (inequality (8) of the BCN chain; Ballantine-Welch asked for a combinatorial proof).
4. Thm 1.4: p^ou_eu(n) < p^ed_ou(n) for all n >= 5 (inequality (9) of the chain).
   (Explicit injections for both 3 and 4 were also posted on 2026-12-03 in FlareZ123/sniper, problems/classical-parity-separated-combinatorial-inequalities; we learned this on 12-09.)
5. Thm 1.5 (Remark 10.6 of the paper): precise asymptotics of the two Convention (A) ratios of their Prop. 10.5:
   p^ed_ou / p^ou_ed ~ (sqrt2 3^(3/4)/pi) n^(3/4);  q^od_eu / q^eu_od ~ (3^(3/4)/(2 sqrt2 pi)) n^(3/4) (n odd), (3^(5/4)/(4 sqrt2 pi^2)) n^(5/4) (n even).
   Proof: Ingham's Tauberian theorem (BCN / Bringmann-Jennings-Shaffer-Mahlburg) + expansions of Ramanujan's sigma(q) at q = +-1.
6. Thm 1.6 (Conj. 10.1, second part; added 2026-12-09): in Convention (A), q^ou,(A)_ed(n) > q^eu_od(n) for every odd n >= 17 (fails at n = 15). Explicit injection extending AKMS's map (Section 8).

Priority: Thms 1.1-1.2, the statement of Thm 1.6, and the second ratio of Thm 1.5 were also obtained (earlier or at about the same time) in public GitHub
AI-pipeline projects; see "Independent work" in the note. Thms 1.3-1.4 not found elsewhere as of 2026-12-04.

Files
- `phi.py`, `orig_check.py`, `verify_m46.txt`: the injection of Thm 1.1 and its checks.
- `c103.py`: exact counts by recurrence (all families), brute-force validation, Thm 1.2 bounds. Log `verify_c103_n10000.txt`.
- `conj.py`: confirms the conjectured statements for n <= 10000.
- `thm8.py`, `thm9.py`: Thms 1.3, 1.4 (logs `verify_thm8_n4000.txt`, `verify_thm9_n4000.txt`); `audit_brute.py`: independent recount.
- `ft_bijection.py`: the Vandervelde / Fu-Tang bijection behind Gauss's identity q(n) = sum_k p((n - T_k)/2) (Lemma 5.2), checked to be a bijection for n <= 60 (log `verify_n60.txt`).
- Thm 1.5: `S_em.py`, `sigma_em.py` (exact Euler-Maclaurin expansions of S and sigma, SymPy; log `verify_asym_expansions.txt`),
  `sig_check.py` (400-digit check of sigma(-e^-z)), `gf_check_qeuA.py` (generating function identity, n <= 120),
  `asym_fit.py`, `fit_ed.py` (fits up to n = 40000), `ratios_check.py` (log `verify_asym_ratios.txt`).

Status (2026-12-05): posted; written and checked by computer (plus one self-audit of Thms 1.3-1.4), not yet refereed. Corrections welcome as issues.
The proofs and code were produced with Claude (Anthropic) at Jonny Nadeau's direction.

Also (2026-12-09): `keith-sagan-9.3/`, which notes that Keith–Sagan's §9.2 question and Theorem 9.3 are answered by composing the Li–Yang bijection (arXiv:1802.00959) with two readings of odd Ferrers graphs. Explicit maps D(n) → DO(n) and D(n) → A(n), checked for n ≤ 70.

Also (2026-12-09): `keith-double-partitions/` answers the open question at the end of Keith, arXiv:2612.09320 (double partitions with rough parts distinct vs odd): the sign change at n = 1126 is the last one (computer-assisted proof).

Also (2026-12-09): `harshad-periodic/` determines the smallest starting value of a periodic (L = 2) Harshad sequence in base 10, left open between 1732 and 6145 digits in arXiv:2612.12178. It has exactly 1867 digits (computer-assisted: an exact digit dynamic program gives the lower bound, and the witness is checked with exact integers). `harshad-periodic/other-bases/` gives the same minimum for bases 12, 15, 21, 24 and 30 (100, 1138, 121, 108 and 451 base-b digits), where the paper had no examples.

Also (2026-12-10): `picf-nondegenerate/` answers the question at the end of Yoshizaki, arXiv:2612.09467 (periodic integer continued fractions of √m): yes, M_{1,ℓ} = M*_{1,ℓ} for every ℓ, so non-degenerate expansions exist whenever any (1, ℓ)-type expansion does. Short Farey-graph proof; the key step uses the involution x ↦ P(−x) of a Pell matrix P. Checked by computer in 20,130 cases.

Also (2026-12-09): `overpartition-2adic/` gives data on Question 1 of arXiv:2612.14686 (overpartition parity bias mod powers of 2): the paper's mod-4 conjecture holds to n = 41, the period-8 pattern mod 32 holds to n = 33 (both since proved for all n ≥ 2 in FlareZ123/sniper, Dec 10), and the proposed period-16 pattern mod 64 keeps failing up to n = 25, the largest we tested (for example M̄(2²⁰) ≡ 6, M̄(2³⁶) ≡ 38 mod 64).

Also (2026-12-09): `missing-integers-k/` is a partial answer to the question in Du–Singh, arXiv:2611.40580, §6 (missing and present integers, k ≥ 2).
- Proved: the generating functions for every k, and the present-part parity alternation for every k ≥ 2 beyond n = 19.
- Conjecture, from exact data to n = 20000 and a saddle-point heuristic:
  - for k = 2 the order of the four classes switches at n = 8321;
  - for k = 3, 4 the order settles;
  - for odd k ≥ 5, Me − Mo keeps changing sign in blocks periodic in √n.
- Overpartition version:
  - proved: the generating functions, and the present-part bias for odd k and for k = 2;
  - computed to n = 16000: the missing-integer pair never settles for any k = 2..6.

Related work in progress (2026-12-09): `keith-sagan-thm8.5/`, partial results toward a bijective proof of Keith–Sagan Thm 8.5 (Hemmer–Straub–Westrem Thm 1.3). It reduces the problem to a bijection on Motzkin paths, gives path bijections for k ≤ 2 and for m ≤ 2 (any k), and shows why k ≥ 3 needs a map that splits Dyck-word classes.

Revision 2026-12-06: Lemma 5.2 (Gauss's identity) now cites the known direct bijection (S. Vandervelde, Ramanujan J. 23 (2010); S. Fu and D. Tang, arXiv:1803.06806), which the first version said we did not know. With it, the proofs of Theorems 1.3 and 1.4 are combinatorial apart from one inequality between four values of p and, for 1.4, a lattice-point count. The map is implemented in `ft_bijection.py`.

Revision 2026-12-09: `four-term/` gives an explicit injection proving Lemma 5.3, p(M)+p(M−6) ≤ p(M−1)+p(M−3) for M ≥ 13 (now Remark 5.4 in the note). With it, the proof of Theorem 1.3 (inequality (1.2) of Fan–Xia) uses only explicit bijections and injections plus a finite check. Theorem 1.4 still uses the lattice count and Lemma 6.3.

Revision 2026-12-09 (afternoon): **Theorem 1.6 (new), the last of the four AKMS statements.** It proves Conjecture 10.1 for odd n in Convention (A), q^ou,(A)_ed(n) > q^eu_od(n) for all odd n ≥ 17, by an explicit injection. AKMS's own map φ fails only on an explicit set B(n). These partitions are sent injectively into partitions that are not images of φ, using a conjugate-partition model (Section 8). The injection is checked for every odd n ≤ 121 (`akms-10.1-odd/check_all.py`). AKMS (Remark 8.1) had noted that they could not do this case combinatorially. A generating-function proof had been announced in a public automated-proving tracker on 2026-12-01.

## cyclic-colors-hanoi/

Exhaustive BFS showing that the recursive algorithms of *Cyclic-Colors Tower of Hanoi* (arXiv:2612.09902) are optimal for every n ≤ 19 and every final colour. This extends the authors' own check (n ≤ 11) in support of their conjecture. It is evidence, not a proof.

## descent-maj-inv-logconcave/

Computer check of Li–Zheng Conjecture 5.1(i) (arXiv:2612.10295): every q-coefficient sequence of the graphical descent–maj–inv polynomials is log-concave, for all n ≤ 20 and all S (about 10.5 million polynomials, no failures). Evidence, not a proof.

## ternary-power-permutations/

Felke's ternary power permutation (Felke 2020; open question in arXiv:2612.14685): differentially 4-uniform for every odd n from 5 to 17, and its differential spectrum matches that of x^((3^n+7)/2) exactly, although the two are inequivalent (conjecture: for all n, which would prove Felke's conjecture). The whole family (3^n−1)/2 + 3^k + 1 is classified for odd n ≤ 17: 4-uniform exactly for k ∈ {0, 1, (n±1)/2, n−1}, 6-uniform otherwise, with a short proof of the bound 6. Computation plus conjectures, not a proof of Felke's conjecture.

## gaussian-family-irreducibility/

Conjecture of arXiv:2612.15256 (x(x^2+1)^m + p^k is irreducible for primes p ≡ 3 mod 4): for each m only finitely many (p, k) are open after the paper's own results, and all 209,972 of them for m ≤ 47 are irreducible. So the conjecture holds for every m ≤ 47, all p and all k (computer-assisted, with irreducibility certificates).

## local-antimagic-total-cycles/

Problem from arXiv:2612.15117: the local antimagic total chromatic number of (disconnected) one-point unions of cycles. Exact CP-SAT computation, with every labeling re-checked, for 242 connected and 88 disconnected cases. In every case χ_lat equals the chromatic number (2 if all cycles are even, 3 otherwise). Conjecture: this holds for all of them, which would answer the problem. Evidence, not a proof.

## nb-kemeny-cyclomatic/

Open problem from arXiv:2612.12817 (Li–Sun–Yang): which graphs with minimum degree ≥ 2 and fixed cyclomatic number c ≥ 3 maximize the nonbacktracking Kemeny constant K_E^nb? Settled for c = 3: for every n ≥ 10 the unique maximizer is the balanced cycle star (three cycles of near-equal length, each joined by one edge to a centre vertex), with K = (55n² + 121n − 5 or −15)/(18(n+2)); exact maximizers for n = 5–9 too. Proof: on each of the 15 tricyclic kernels, 2m·K is an explicit quadratic polynomial in the path lengths; exact rational comparison of these polynomials, plus an exchange argument inside the star kernel. Computer-assisted, exact arithmetic. For c = 4 the complete answer is now proved for every n ≥ 7: cycle star (n = 13–31), graphs with triangle "spacers" (n = 32–521, tie at 33, and 523), H-shaped tree of four long cycles (n = 522 and every n ≥ 524). Also settled: c = 5, c = 6 (every n ≥ 5), c = 7 (every n ≥ 6) and c = 8 (every n ≥ 6), the last three through an effective-resistance form of the problem that makes it concave on each kernel. **For every c ≥ 4 and all large n the maximizers are proved to be the spaced dumbbells D_c, with maximum ((6c + 55)/24 + o(1))n** (`nb-kemeny-note/nb-kemeny-general.pdf`). For c = 5 the complete answer is proved for every n ≥ 5: cycle star (n = 16–19), a chain of three triangles between two long cycles (n = 15 and 20–63), two triangles with three long cycles (n = 64–202), and the "spaced dumbbell" D₅ for every n ≥ 203. For every c ≥ 4, spaced dumbbells (two centres with two long cycles each, joined by a chain of c − 4 short spacers) are proved to have leading constant (6c + 55)/12, which beats every cycle star. A floating-point scan of all kernels up to c = 8 (4,185,406 of them) finds nothing larger; conjecturally they are the large-n maximizers for every c.

## nb-kemeny-cubic/

The other open problem of arXiv:2612.12817: the leading constant of the cubic growth of the nonbacktracking Kemeny constants (known: between 1/648 and 9). **The constant is exactly 1/297. This was first proved by [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/main/problems/nonbacktracking-stationary-hitting/im-results) on Dec 11, 2026**; we found that only after finishing our own proof on Dec 23. Our proof is independent. The error term O(n²) and a description of all graphs near the maximum were first proved by [Octopus Math](https://github.com/octopus-sios/math-killer/tree/main/results/nonbacktracking-kemeny-extrema) and, independently, by [J. Cardi](https://github.com/devvv1337/mathematical-results/tree/main/arxiv/2612.12817/asymptotics), both on Dec 12, 2026; we found their papers on Dec 23, after posting ours. The extremal shape is two cliques of order n/3 joined by a chain of K₄'s. The main step is a sharp resistance bound, 1 + 2N/11 for N vertices between two terminals. Not found elsewhere: the maximum mean hitting time, 8n³/297, and the constants for graphs without K_{r+1}: 1/810 (triangle-free or bipartite), 1/486 (no K₄), (1 − 1/r)/297 for r ≥ 4; the constant for every minimum degree δ ≥ 4, (δ − 2)/(54δ(δ − 1)); and the exact extremal graphs for all large n, with maximum n³/297 + (113/396)n² + O(n). Not refereed. The earlier record 1/324 (a path with a triangle at every vertex) is kept there too; the conjecture that it was best of its kind turned out false.

## resistance-edge-connectivity/

A sharp bound: in a simple λ-edge-connected graph with h vertices every effective resistance is at most (h − 1)/c, where c is the sum of the λ smallest terms of 1, 2, 2, 3, 3, 3, … Best possible for λ ≤ 6. The order h·λ^(−3/2) was known, and for large λ a better one, h·log λ/λ² (Sauerwald and Zanetti 2019). 4-page note, not refereed; the theorem is checked in Lean.

## resistance-connectivity-degree/

The same question for large degrees. In a simple graph with h vertices, minimum degree δ and edge-connectivity λ, every effective resistance is at most (1 + o(1))·(h/δ)·(1/λ + 1/max(λ, δ − λ)) as δ → ∞, for every λ, and this is best possible. So for λ-edge-connected graphs the bound is 2h/λ². Also the sharp constants for regular graphs, for resistance and for the relaxation time of the random walk. Removes the logarithm of Sauerwald and Zanetti (2019) and extends a theorem of H. Zhu (2026) from fixed to growing edge-connectivity. Also the exact constant for λ-edge-connected graphs, (λ² − λ + 4)/2 for all large even λ and a slightly smaller explicit value for odd λ. 17-page note, not refereed; the main theorem and its sharpness are checked in Lean.

## kirchhoff-edge-connectivity/

Among all networks with n vertices in which every cut has weight at least λ, the path with weights λ is the worst one in a strong sense: λ times the pseudoinverse of the Laplacian is at most a convex combination of the same matrix for unit paths. So the path maximizes every partial sum of the reciprocal eigenvalues and every sum of powers μ^(−s), s ≥ 1. For s = 1 (Kirchhoff index, at most (n³ − n)/(6λ)) the cycle with weights λ/2 is extremal too. Best constant in a bound of Cinkir (2016). 6-page note, not refereed; the bound for the Kirchhoff index is checked in Lean.

## cycle-laplacian-coefficients/

Counterpart of the previous folder. Among all networks with n vertices in which every cut has weight at least λ, the cycle with weights λ/2 has the smallest weighted number of rooted spanning forests with k trees, for every k, and also the smallest quotients of consecutive numbers. So the sum of μ^(−s) over the positive Laplacian eigenvalues is largest for the cycle for 0 < s < 1 (a conjecture of the previous folder; for s ≥ 1 it is the path), and the sum of μ^s is smallest for the cycle for 0 < s ≤ 1. 6-page note, not refereed, not checked in Lean; exact checks in `check.py`.

## odd-cycle-packing/

A fractional version of an analogue of Erdős's n²/25 conjecture: in a graph with n vertices and no triangles and pentagons, edge weights of total size at most n²/49 suffice to give every odd cycle weight at least 1. With Guenin's theorem: every graph that maps to a planar graph of odd girth at least 7 can be made bipartite by deleting at most n²/49 edges. The conjectures themselves stay open. 3-page note, not refereed, not checked in Lean; linear programs in `check.py`.

## odd-cycle-homomorphism/

If a graph with n vertices has a homomorphism to the odd cycle C_k, then λ₁ + λₙ ≤ (4n/k) sin²(π/(2k)), and the smallest signless Laplacian eigenvalue has the same bound. Equality for balanced blow-ups of C_k. One-page proof; both inequalities are checked completely in Lean 4 (`lean/`). Also a related extremal problem on a circle whose optimal test functions are Kepler orbits. 4-page note, not refereed.

## diameter-algebraic-connectivity/

The second smallest Laplacian eigenvalue of a connected graph with n vertices and diameter D is at most (4π² + o(1)) n/D³, and this constant is best possible (before: 3456, by Chen, Li and Wang, 2026). The extremal graphs are chains of cliques with sizes proportional to sin²(iπ/(D+2)). Corollary: the smallest signless Laplacian eigenvalue is at most (8π² + o(1)) n/k³ if there are no odd cycles shorter than k. 5-page note, not refereed, not checked in Lean; numerical checks in `check.py`.

## odd-girth-eigenvalue-sum/

The largest and the smallest adjacency eigenvalue of a graph with n vertices whose odd cycles all have length at least k satisfy λ₁ + λₙ ≤ C n / k³, and this is the right order. It answers a question of Abiad, Taranchuk and van Veluw (2025); the best bounds before, by Yip and by Wang, had extra logarithms. The same order is proved for the smallest signless Laplacian eigenvalue. 5-page note, not refereed; both theorems are checked completely in Lean 4 (`lean/`).

## near-symmetry/

The smallest adjacency eigenvalue of a sparse graph is close to minus the largest: if the edges can be directed with at most k outgoing edges at every vertex, then λ₁ + λₙ ≤ C(k) λ₁ / (log λ₁)². For planar graphs C = 16.1, and the order is best possible even for planar graphs. One-page proof with phases on the Perron vector. 4-page note, not refereed; the upper bound is checked in Lean 4 (`lean/`), the examples by `check.py`.

## cut-sign-change/

Pairs of graph eigenvalues, by changing signs across a maximum cut. If the minimum degree δ is odd, the k-th largest and the k-th smallest Laplacian eigenvalue have a sum of at least δ + 1, for every k. If the maximum degree Δ is odd, |λ_k + λ_{n+1−k}| ≤ Δ − 1 for the adjacency eigenvalues. If all degrees are odd, μ_k ≥ λ_k + 1 for every k. Also a version for most even cases and sharp bounds for sums of m eigenvalues. Proofs of a few lines. 4-page note, not refereed; the main theorems are checked in Lean 4 (`lean/`); `check.py` tests everything.

## eigenvalue-sums/

Gershgorin's bound for sums of eigenvalues. For a Hermitian n × n matrix with zero diagonal, m eigenvalues whose numbers i₁, …, i_m (counted from the largest) add up to at least (m − 1)n + 1 have a sum of at most ρ, the largest eigenvalue of the matrix of absolute values. For every graph and every k this gives |λ_k + λ_{n+1−k}| ≤ λ₁, and for the Laplacian ⌊μ_k⌋ + ⌊μ_{n+1−k}⌋ ≥ δ. Also μ_k ≥ ⌈λ_k⌉ for every graph and every k. Short proofs with a partition argument of Lovász, a theorem of Favaron and interlacing. 5-page note, not refereed; the theorems are checked in Lean 4 for real symmetric matrices (`lean/`); `check.py` tests them on random matrices.

## random-walk-eigenvalue-pairs/

The random walk version of the next folder: if θ_k is the k-th largest eigenvalue of the simple random walk on a graph with maximum degree Δ, and θ_k > 1 − 1/Δ, then θ_k + θ_{n+1−k} ≤ 1 − 1/Δ. For minimum degree at least 5 this holds for every k. 4-page note, not refereed; the first one also holds for reversible Markov chains without holding; everything is checked in Lean 4; no exception except the 5-cycle among all connected graphs with at most 11 vertices.

## laplacian-eigenvalue-pairs/

In a graph with minimum degree δ ≥ 6 the k-th largest and the k-th smallest Laplacian eigenvalue have a sum of at least δ + 1, for every k. For δ ≥ 1 the same holds if the smaller one is below 1. Also proved for 5-regular graphs; conjecture: the 5-cycle is the only connected exception. If an adjacency eigenvalue λ_k is larger than the maximum degree minus 1, then the k-th Laplacian eigenvalue is at least λ_k + 1; in general it is at least δ(1 − 1/λ_k). 7-page note, not refereed; everything except the case of 5-regular graphs is checked in Lean 4 (`lean/`); `check.py` tests the statements and the main steps numerically.

## second-eigenvalue-gap/

For a connected graph whose second largest adjacency eigenvalue λ is larger than 2, the second largest Laplacian eigenvalue is at least λ + 1 + (k + 2 − √(k² + 4k))/2 with k = ⌈λ⌉, with equality only for two complete graphs K_{k+1} joined by one edge. This is the sharp form of bounds of Cazenave (λ + 1) and Gupta (λ + 1 + 1/(2k)), both from late 2026. 4-page note, not refereed; the inequality is checked in Lean 4 (`lean/`), the case of equality is not; `check.py` checks all connected graphs with at most 10 vertices.

## eigenvector-sweeps/

Sweep every nontrivial eigenvector of the normalized Laplacian and keep the best threshold cut. Gunluk and Oliveira (arXiv 2612.36995) asked whether the conductance of this cut is within a sublinear factor of the optimum on simple unweighted graphs with n vertices. It is: the factor is O(n^(21/26)), and O(n^(2/3) r^(1/3)) if r nonzero eigenvalues are at most 16 times the optimal conductance. There are simple graphs with bounded r and the factor c·n^(2/3) (the lower bound in that paper is n^(1/6)). The second eigenvector alone can be off by a factor of about n/16. 10-page note, not refereed; the bound with r is checked in Lean 4 (`lean/`); `check.py` tests the lemmas numerically.

## isoperimetric-profile/

If every cut that separates s of the n vertices has weight at least c(s), the path whose i-th edge has weight c(i) has the smallest spectral gap and the largest effective resistance, and, if s(n − s)/c(s) is non-decreasing for s ≤ n/2, the largest Kirchhoff index. Consequences: μ₂ ≥ 2σ/n for the uniform sparsest cut σ, and ν_{k+1} > kh/(n − 1) for reversible Markov chains with n states and conductance h, both sharp. A conjecture on all partial sums of 1/μᵢ, checked for all trees with n ≤ 18 (the tempting proof by tree shifts fails, with a counterexample on 10 vertices). 6-page note, not refereed; the bounds for μ₂ and ν₂ are checked in Lean 4 (`lean/`); checks in `check.py` and `trees.py`.

## cuts-average-laplacian/

If every cut of a weighted graph H is between a and b times the same cut of G, then the harmonic, geometric and arithmetic mean of the generalized eigenvalues of the two Laplacians are between a and b, although single eigenvalues need not be. This follows from an exact formula with the fundamental cuts of a random spanning tree. If the cuts agree within 1 ± ε, most eigenvalues agree within 1 ± O(√ε); this order and the constant are best possible. Smaller cuts mean a smaller Σμˢ exactly for the powers 0 < s ≤ 1. Other consequences: smaller cuts mean fewer spanning trees, and Kemeny's constant of a Markov chain with n states and conductance h is less than (n − 1)/h, with the best possible constant. 7-page note, not refereed; the main inequality and the bound for Kemeny's constant are checked in Lean 4 (`lean/`); exact checks in `check.py` and `check_sharp.py`.

## ok-thomassen-small-cases/

Ok and Thomassen (2017) conjectured which k-edge-connected graph on n vertices has the fewest spanning trees for odd k ≥ 5. There are better graphs for n = 4, 5, 6 and every odd k, and for a few more small cases, for example k = 5 and all n from 4 to 16. For every fixed n ≥ 7 the conjecture is proved for all sufficiently large odd k. The question for n → ∞ is not affected, and a search found no other exceptions. 5-page note, not refereed; `check.py` verifies all graphs exactly.

## resistance-forbidden-subgraphs/

An Erdős–Stone type theorem for resistance. If F has chromatic number r + 1 ≥ 3, the sharp bound for F-free graphs is (r − 1)/r times the bound of the previous folder, so only the chromatic number matters. Sharp constants also for C₄, K_{2,t}, K_{3,3} and girth at least 6, 8, 12, for the smallest positive Laplacian eigenvalue, and for the largest hitting time, relaxation time and Kemeny constant of the random walk. Asymptotic for δ → ∞. 9-page note, not refereed; the main theorem (every F with chromatic number at least 3, bound and sharpness) and the bound for C₄ are checked in Lean.

## kemeny-barbell/

The ordinary (simple) random walk. For all large n the only connected graph of order n with the largest Kemeny constant is a barbell: two cliques of order ⌊(n+1)/3⌋ joined by a path. The maximum is n³/54 + n²/18 + O(n), in closed form. **This was first announced by [L. Eriksson](https://doi.org/10.5281/zenodo.25440395) on Dec 19, 2026**; we found it independently on Dec 23 and saw his paper only after posting. The leading term is due to Y. Shmalo; the best graph among barbells (3 | n) is due to Faught, Kempton and Knudson. Exhaustive check of all connected graphs up to 12 vertices (164 billion for n = 12): same graph, except for n = 7. The same for the largest relaxation time: for all large n the unique graph is the barbell with two cliques of order ⌈n/3⌉ (leading term due to Aksoy, Chung, Tait and Tobin); same graph for all n ≤ 11. Also the constant 1/(54(δ−1)) for minimum degree δ, from a resistance bound of Abdi and Ghorbani. Also a disproof of the Palacios–Renom conjecture on the largest multiplicative degree-Kirchhoff index, with the true maximizer for all large n (cliques of about 2n/5, path of n/5), and a proof for all large n of Palacios's conjecture on the additive index. Without K_{r+1}: two Turán graphs joined by a path. For κ-connected graphs the constant is 1/(54κ²), without bridges 1/162, for λ-edge-connected graphs with λ = 1, …, 6 it is 1/(54c) with c = 1, 3, 5, 8, 11, 14, from a sharp bound R ≤ (h − 1)/c_λ on effective resistance in λ-edge-connected simple graphs. Note: `kemeny-barbell.pdf` (19 pages, not refereed).

## nb-kemeny-note/

`nb-kemeny-general.pdf` (8 pages, Dec 22): the proof for every cyclomatic number c ≥ 4 and large n. **First proved by J. Cardi on Dec 12** ([devvv1337/mathematical-results](https://github.com/devvv1337/mathematical-results)); ours is independent and later. `nb-kemeny-cubic-sharp.pdf` (19 pages, Dec 23): the cubic constant 1/297 (first proved by FlareZ123/sniper, Dec 11) with the error term O(n²) (first proved by [Octopus Math](https://github.com/octopus-sios/math-killer) and by J. Cardi, Dec 12), the exact extremal graphs for large n, hitting times, clique-free graphs, minimum degree. `nb-kemeny-cubic-constant.pdf` (3 pages, Dec 22): the bounds 1/297 and 0.0578 for the cubic constant. Superseded. Also a 7-page note collecting the earlier nonbacktracking Kemeny results (cyclomatic numbers 3, 4 and 5, spacer chains for general c, the cubic constant 1/324): `nb-kemeny.pdf`, LaTeX source `nb-kemeny.tex`.
