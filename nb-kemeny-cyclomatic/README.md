# Nonbacktracking Kemeny constant: the maximizers at every fixed cyclomatic number

**Paper:** Li, Sun and Yang, *Extremal problems for nonbacktracking Kemeny's constant*, arXiv:2612.12817 (Dec 2026). Section 6 asks:

> Determine which connected simple graphs of prescribed order and minimum degree at least two maximize K_E^nb(G) for a fixed cyclomatic number greater than two.

The paper settles cyclomatic number 2: two cycles of balanced lengths joined by one edge. This folder settles **cyclomatic number 3** (every n ≥ 10, plus n = 5–9), **cyclomatic number 4** (every n ≥ 7) **cyclomatic number 5** (every n ≥ 5), **6** (every n ≥ 5) and **7** (every n ≥ 6). For c ≥ 4 the answer changes with n, and short cycles appear as spacers. For every c ≥ 4 it also proves a lower bound for the leading constant, (6c + 55)/12, and a scan of all kernels with c ≤ 8 (4.2 million for c = 8) finds nothing larger.

**Priority: the theorem for every c ≥ 4 was first proved by J. Cardi on Dec 12, 2026** ([proof](https://github.com/devvv1337/mathematical-results/tree/main/arxiv/2612.12817/fixed-cyclomatic)), with an explicit range n + c − 1 ≥ max(5200c, 45c^1.5) and the exact value; he proves the conjecture we posted on Dec 10. We found his paper on Dec 23, after our own proof of Dec 22.

**Main theorem (Dec 22, 2026; first proved by Cardi, Dec 12): every c ≥ 4.** For every fixed c ≥ 4 and all large n, the maximizers are the **spaced dumbbells D_c**: two centres with two long cycles each (the four lengths differ by at most 1), joined by a path whose c − 4 inner vertices each carry a triangle. The maximum is ((6c + 55)/24 + o(1))·n. Proof: [`../nb-kemeny-note/nb-kemeny-general.pdf`](../nb-kemeny-note/nb-kemeny-general.pdf) (8 pages, by hand, not refereed); checks in [`general-c/`](general-c/). For c = 4 to 7 the maximizers are known for every n (below).

**Earlier write-up:** a 7-page note with the results and proofs up to c = 5 is [`../nb-kemeny-note/nb-kemeny.pdf`](../nb-kemeny-note/nb-kemeny.pdf).

## Result

K_E^nb(G) is Kemeny's constant of the nonbacktracking walk on the 2m directed edges (arcs) of G. The *cycle star* S(L₁, L₂, L₃) is a centre vertex joined by one edge each to three vertex-disjoint cycles of lengths L₁, L₂, L₃ ≥ 3. It has n = L₁ + L₂ + L₃ + 1 vertices.

**Theorem.** Let n ≥ 10. Among connected simple graphs with n vertices, minimum degree ≥ 2 and cyclomatic number 3 (so n + 2 edges), K_E^nb is maximized by the cycle star with balanced cycle lengths (any two differ by at most 1), and by no other graph. Its value is

- K = (55n² + 121n − 5) / (18(n + 2)) if n ≡ 1 (mod 3),
- K = (55n² + 121n − 15) / (18(n + 2)) otherwise.

So the maximum grows like (55/18)·n.

For n ≤ 9 there is no cycle star (three triangles need 10 vertices). The exact maximizers, from a complete search, are:

| n | maximum K_E^nb | maximizer |
|---|---|---|
| 5 | 2741/210 | a triangle xyz with an extra 2-path from x to y and another from x to z |
| 6 | 769/48 | a triangle hanging at x, with x adjacent to both ends of an edge yz that also carries a 2-path |
| 7 | 302/15 | a triangle joined by an edge to a theta with paths 1, 2, 2 |
| 8 | 1151/50 | a 4-cycle joined by an edge to the same theta |
| 9 | 611/22 | a triangle through a centre vertex, plus two pendant triangles each joined to it by an edge |

Every number in this README comes from `verify_output.txt`.

**Formula for every c.** The value of any cycle star S(L₁, …, L_c), with c cycles on a common centre, is

m·K_E^nb = (4 − 2/c)s² − (3/2 − 2/c)ΣL_i² + (6c − 13/2 + 4/c)s + 2c² − 7c/2 + 2,

with s = ΣL_i and m = s + c. This comes from a factorisation of the characteristic polynomial (see the project notes); the kernel method below re-derives it independently for c = 3.

## Cyclomatic number 4: complete answer (n ≥ 7)

The same method, pushed further, settles c = 4 for every order. The answer is not one family: **the maximizer changes with n, and short cycles (triangles) appear as "spacers"**.

**Theorem (c = 4).** Among connected simple graphs with n vertices, minimum degree ≥ 2 and n + 3 edges, the maximum of K_E^nb is attained by:

| n | maximizer (connecting paths have length 1 in every case) |
|---|---|
| 13–31 | the **cycle star**: four balanced cycles on a common centre |
| 32, 34 | **two adjacent vertices, each carrying a triangle and one pendant long cycle** (the long cycles balanced) |
| 33 | tie: the cycle star and the graph of the previous row |
| 35–521, and 523 | **a triangle on a vertex v**; v is joined to one pendant long cycle and to a centre carrying two more long cycles (the pendant cycle at v is the longest: e.g. 211 vs 154, 154 at n = 523) |
| 522, and every n ≥ 524 | the **H-tree**: two adjacent centres, each carrying two pendant cycles, all four balanced (for s ≡ 2 mod 4, the two longer cycles sit on different centres) |

The value at each n is exact and printed in `c4_proof_output.txt`. The 4-cycle star gives K = (7s² − 2ΣL_i² + 37s + 40)/(2(n+3)) with s = n − 1. The H-tree gives (20/3·s² − 5/3·ΣL_i² + 4/3·PR + 47s + 191/3)/(2(n+3)) with s = n − 2, where P and R are the cycle-length totals at the two centres.

For n = 7–12, where no four disjoint cycles fit, the exact maximizers are listed in the same file.

**How it is proved** (`nbk_c4.py`, exact rational arithmetic, about 11 minutes):

1. **Leading constants.** The 111 kernels of cyclomatic number 4 are enumerated, each with its quadratic Q_H. The H-tree has the unique largest leading constant (79/12). The cycle star has 13/2.
2. **Exchange identities.** In the star and H kernels, moving one unit of length from any connecting path into a cycle strictly increases K. So connecting paths have length 1, and the cycle lengths are optimized in closed form.
3. **Continuous bounds.** For every other kernel, the exact continuous maximum of Q_H is a piecewise quadratic in n (one piece per face of the length polytope). It lies strictly below the star/H value for every n ≥ 13, except for three kernels on finite windows (n = 32–52, 34–523, 38–268). Beyond n = 600 it is handled by exact quadratic analysis.
4. **Exact integer search on the windows.** For those three kernels, exchange identities again fix the connecting paths. Each kernel is strictly concave in the remaining lengths with an explicit curvature bound λ. So Q(z) ≤ Q(z_c) − λ|z − z_c|² around the constrained real optimum z_c, and the exact integer maximum is found in a provably sufficient box.
5. **Validation.** Box search vs brute force over all compositions (n = 18, 24, 30). The fast simplicity test vs the full graph check. Closed forms vs exact search. Small n by full enumeration over all kernels. The regime boundaries n = 31–35 were rechecked by building the graphs and computing K directly from the transition matrix in exact arithmetic, and n = 521–524 in floating point.

**What this says.** For c = 4 the cycle star is optimal only in the window 13 ≤ n ≤ 33. For large n the c = 4 maximizer is a tree of four long cycles. In between, graphs with a triangle as a "spacer" at a branch vertex win.

## Cyclomatic number 5: complete answer (n ≥ 5), added Dec 14, 2026

**Theorem (c = 5).** Among connected simple graphs with n vertices, minimum degree ≥ 2 and n + 4 edges, K_E^nb is maximized by:

| n | maximizer (for n ≥ 15 all connecting paths have length 1) |
|---|---|
| 5–14 | small special graphs, listed exactly in `c5_proof_output.txt` (for example K = 247/15 at n = 5, 2909/60 at n = 14) |
| 15, and 20–63 | **triangle chain**: a path of three vertices, each carrying a triangle, with one pendant long cycle at each end |
| 16–19 | the **cycle star** with five balanced cycles |
| 64–202 | **two triangles and three long cycles**: a path of two triangle-carrying vertices; one long cycle hangs at the first, and the second is joined to a centre carrying two long cycles |
| every n ≥ 203 | the **spaced dumbbell D₅**: two centres with two long cycles each, joined through one triangle-carrying vertex |

The maximizing graph is unique up to isomorphism for every n ≤ 1200 except n = 73, 75, 112, 114, 151, 153, 190, 192, where two different length patterns of the third shape tie. Example values: K = 11626/51 at n = 64 and K = 893851/1242 at n = 203.

**How it is proved** (`nbk_c5.py`, self-contained, about a minute on 2 cores). The method is the one used for c = 4, with fraction-free integer elimination instead of `Fraction` elimination.

1. All 1,076 kernels, each with an exact piecewise-quadratic upper bound in n (exchange identities first fix the reducible connecting paths at length 1).
2. n ≤ 14: brute force over all kernels and all length vectors. 15 ≤ n ≤ 1200: a lower bound by hill climbing, then only the kernels whose exact bound reaches it are kept. From n = 203 on, only one kernel survives.
3. Exact integer maxima of the surviving kernels: brute force for n ≤ 26; for n ≥ 27 a complete scan of the ball that strong concavity allows.
4. n > 1200: rounding to integers costs D₅ at most an explicit constant, and D₅ minus that constant beats every piece of every other kernel (exact quadratics).
5. Cross-check: at both sides of each change (19/20, 63/64, 202/203) the graphs are built and K is computed from the transition matrix in floating point. All values agree.

## General c: spaced dumbbells beat the cycle star

Define the **spaced dumbbell** D_c: two "cherries" (a centre vertex with two pendant cycles) joined by a path whose c − 4 interior vertices each carry one short cycle (a triangle). Only the four cherry cycles grow with n; the triangles act as spacers. D₄ is the H-tree.

**Spacer chains.** More generally, build the path between the two cherries from c − 4 *spacers*, each of one of two types: **L**, a vertex carrying a cycle, or **T**, two vertices joined by two parallel paths. D_c is the word LL…L.

**Theorem (every c ≥ 4).** Let the four cherry cycles grow at equal rates while everything else stays bounded. Then 2mK/m² → **(6c + 55)/12**, for every word in L and T. This is the best possible split among the four cycles.

*Proof* (`nbk_chain_constant.py`).
- A walk entering a spacer from one side leaves on the far side with probability 2/3. For L: arriving from the left, x = 1/3 + (2/3)y, and arriving from the cycle, y = 1/3 + y/3, so y = 1/2 and x = 2/3. For T: x = 1/2 + y/2 and y = x/2, so x = 2/3.
- For obstacles in series the odds (1 − p)/p add. Each spacer contributes 1/2, so k = c − 4 spacers are crossed with probability 2/(k + 2), whatever the word.
- So the walk, watched only when it enters one of the four long cycles, is an 8-state chain that depends on k alone. By the kernel lemma the part of 2mK quadratic in the four long lengths has diagonal entries 5, entry 20/3 for two cycles at the same centre and k + 22/3 for two at different centres.
- At lengths 1/4 each this is (6k + 79)/12 = (6c + 55)/12. On sum-zero vectors the form has eigenvalues −5/3 and −(2k + 3), both negative, so equal lengths are optimal. ∎

The same matrix comes out of the full kernel computation, exactly, for all 31 words with c = 4..8.

**Consequence.** Every cycle star has leading constant 2(4 − 7/(2c) + 2/c²) < 8. For 4 ≤ c ≤ 10 the comparison with (6c + 55)/12 is checked exactly, and for c ≥ 7 it is immediate because (6c + 55)/12 > 8. So **for every c ≥ 4 the cycle star is not the maximizer for large n.**

**Scan of all kernels** (`alpha-scan/`, floating point):

| c | kernels | largest leading constant | attained by |
|---|---|---|---|
| 5 | 1,076 | 85/12 | 2 kernels |
| 6 | 13,870 | 91/12 | 3 kernels |
| 7 | 220,520 | 97/12 | 6 kernels |
| 8 | 4,185,406 | 103/12 | 10 kernels |

In each case the maximum is (6c + 55)/12 to 10 digits, and the kernels attaining it are exactly the spacer chains (words in L, T up to reversal). Most kernels are rejected by a certificate (threshold·J − A is a positive semidefinite matrix plus an entrywise nonnegative one, up to a small allowed error); the rest are enumerated face by face. The c = 8 scan was run on two machines with the same counts and the same top values. This is strong numerical evidence, not a proof: the arithmetic is double precision, and duplicates are removed by a 128-bit hash.

**Conjecture (Dec 14; proved Dec 22, see the main theorem at the top).** For every c ≥ 4 the largest leading constant is (6c + 55)/12, attained exactly by the spacer chains. Among them D_c (all L) wins at second order, so for all large n the maximizers are the D_c with four balanced long cycles. 

## Cyclomatic numbers 6 and 7, and a resistance form of the problem (added Dec 22, 2026)

**Theorem (resistance form).** Let H be a kernel, ℓ the vector of its path lengths, m = Σℓ_e. Build an electrical network with one node for every vertex and one for every edge of H, and join the node of an edge e = uv to u by a resistor h_u = 1/2 − 1/deg u and to v by a resistor h_v = 1/2 − 1/deg v (a loop gets both resistors to the same vertex). Let R_ef be the effective resistance between the nodes of e and f. Then

2mK + m = 2 Σ_{e,f} ℓ_e ℓ_f R_ef + 2m² + m Σ_e q_e ℓ_e,  q_e = (1 − R(u,v)/r_e)/r_e,  r_e = h_u + h_v (q_e = 1/r_e for a loop, 0 for a bridge).

*Proof sketch.* Let P be the nonbacktracking walk on the arcs of H, Z its fundamental matrix. Reversal symmetry and the first-passage formula give 2mK + m = Σ_e ℓ_e² + Σ_{y,z} ℓ_y ℓ_z (Z_yy − Z_yz), summed over arcs. Solve f − Pf = s. At a vertex v with incoming arcs i, put J_i = f(i) − s(i) − f(reverse of i). Summing the equations at v gives ΣJ_i = 0, and the mean of f over the two arcs of an edge, minus s/2, equals V_v − J_i(1/2 − 1/deg v), where V_v is the mean of f over the arcs leaving v. This is Ohm's law and Kirchhoff's law in the network above. A source equal on both arcs of f injects current 2, so the four entries of Z between e and f add up to 4G_ef + δ_ef (G the Green function). A source +1, −1 on the two arcs of e acts as a unit battery inside e, which gives the term q_e. The δ terms cancel Σℓ_e². ∎

**Consequence: concavity.** If Σz_e = 0, the quadratic part of 2mK at z is −4 × (energy of the current with sources z), and the current z_e has to leave node e through h_u and h_v. So 2mK is strictly concave in the lengths at fixed n, with curvature at least 1/3 in every coordinate. On each kernel a stationary (KKT) point *is* the maximum. One small linear solve replaces the enumeration of up to 2^15 faces, and every near-optimal integer point is found by a short complete search. `nbk_resist.py` redoes c = 4 and c = 5 in seconds with the results above (and adds n = 5, 6 for c = 4, and the fact that in the third c = 4 shape two length patterns tie at 36 orders between n = 50 and n = 511, listed in `resist_output.txt`), and settles two more cases.

**Theorem (c = 6).** Every n ≥ 5, all 13,870 kernels. In the table all connecting paths have length 1, and a "triangle chain" is a path of triangle-carrying vertices.

| n | maximizer for c = 6 |
|---|---|
| 5–17 | small special graphs, listed exactly in `table6.json` |
| 18–94 | chain of four triangles with one pendant long cycle at each end (tie with another graph at n = 19) |
| 95–210 | chain of three triangles, one long cycle at one end, a centre with two long cycles at the other |
| every n ≥ 211 | the spaced dumbbell D₆ |

**Theorem (c = 7).** Every feasible n (n ≥ 6), all 220,520 kernels.

| n | maximizer for c = 7 |
|---|---|
| 6–20 | small special graphs, listed exactly in `table7.json` |
| 21–126 | chain of five triangles with one pendant long cycle at each end |
| 127–235 | chain of four triangles, one long cycle at one end, a centre with two long cycles at the other (two length patterns tie at n = 182 and 184) |
| every n ≥ 236 | the spaced dumbbell D₇ |

Example values: K = 519355/648 at c = 6, n = 211 and K = 2777381/2904 at c = 7, n = 236. For c = 6 two length patterns of the third shape tie at n = 96, 98, 147, 149, 198, 200.

**Theorem (c = 8; added Dec 22–23).** Every feasible n (n ≥ 6), all 4,185,406 kernels, exact arithmetic.

| n | maximizer for c = 8 |
|---|---|
| 6–23 | small special graphs, a unique one at each n, listed exactly in `c8_small.json` |
| 24–159 | chain of six triangles with one pendant long cycle at each end |
| 160–265 | chain of five triangles, one long cycle at one end, a centre with two long cycles at the other (two length patterns tie at 14 orders, listed in `c8_output.txt`) |
| every n ≥ 266 | the spaced dumbbell D₈ |

At n = 266, K = 625561/546. The 1,977 values for 24 ≤ n ≤ 2000 agree between two machines, and 78 graphs were checked against their transition matrices (`check_c8.py`, `c8_output.txt`, `table8.json`). For n = 6 and 7 a direct check of all graphs gives the same maximum; for n = 8–23 annealing directly over graphs never beat the scan and reached the same value at nine orders (`check_c8_small.py`).

**The pattern.** For c = 4, 5, 6, 7 and 8 the last three shapes are the same: c − 2 triangles and 2 long cycles, then c − 3 triangles and 3 long cycles, then D_c with c − 4 triangles and 4 long cycles.

**Leading constants, now exact.** The largest leading constant is exactly 91/12 for c = 6 (3 kernels), 97/12 for c = 7 (6 kernels) and 103/12 for c = 8 (10 kernels), attained only by the spacer chains. A floating-point scan of all 92,235,118 kernels with c = 9 gives 9.0833333333 = 109/12, attained by exactly the 20 predicted spacer chains (`alpha-scan/top_c9.txt`); that is numerical evidence, not a proof.

**General c.** Since r_e ≥ 1/3, we have q_e ≤ 3, so the leading constant of H is at most 5 + 2·S(H), where S(H) = max over probability vectors μ of Σ μ_e μ_f R_ef is the largest mean resistance between two independent random edges. **Theorem:** S(H) ≤ c/4 − 5/24 for every kernel with c ≥ 4, with equality only for the spacer chains. This gives the constant (6c + 55)/12 for every c. A second-order comparison (each spacer T costs 5/4 in K against a spacer L) then singles out D_c for large n.

**How it is computed** (`nbk_resist.py`; kernels from `alpha-scan/kernels.cpp`): exact bounds for every kernel and every n; a double-precision comparison discards a kernel at a given n only if its exact bound, evaluated in floating point, is at least 10⁻⁴ below a known value, and everything else is decided in rational arithmetic; complete integer search on what is left; for large n, D_c minus an explicit rounding loss beats every piece of every other bound. `check_resist.py` compares the resistance form with the first-passage form (exactly, on all kernels with c ≤ 5 and random ones with c = 6, 7) and the winners with the transition matrix of the actual graphs.

**Related work, December 2026.** The trureturing project (issue #45761) has a Lean-verified classification for c = 3. Qian and Yu (OpenRSI physics-commons #4577, Dec 21) give a finite algorithm for every fixed c, the c = 4 table (it agrees with the one above, published here on Dec 10) and the growth rate c/4 for large c. They also use effective resistances with the same 1/2 − 1/deg resistors; we worked out the form above after seeing a summary of their post, so credit for the electrical view is theirs. We did not find c = 5, 6, 7 or the constant (6c + 55)/12 there.

## Proof

**1. Kernels.** Suppress every vertex of degree 2 in G, keeping one edge per maximal path. The result is the *kernel* H: a connected multigraph, possibly with loops, with minimum degree ≥ 3 and the same cyclomatic number. G is a subdivision of H with path lengths ℓ_e ≥ 1 (≥ 3 for loops). For cyclomatic number 3, H has at most 4 vertices. There are exactly **15** such kernels (computer enumeration, `nbk_c3.py`).

**2. Lemma (kernel polynomial).** Fix a kernel H. For every simple subdivision G of H,

2m · K_E^nb(G) = Q_H(ℓ),

where Q_H is a quadratic polynomial in the path lengths with rational coefficients depending only on H.

*Proof.* The walk is stationary-uniform on the 2m arcs, and Kemeny's constant does not depend on the start: K = Σ_b π_b M_{ab} for any arc a, where M_{ab} is the mean first passage time and M_{aa} = 0. Start at the first arc of a path X. Inside a path the walk is deterministic. At a kernel vertex w it picks uniformly one of the d_w − 1 paths other than the one it came in on. Those choices do not depend on the lengths. So the expected number N_Z(X → Y) of times the walk enters directed path Z before it first enters Y depends only on H, and

M(X₁ → Y₁) = Σ_Z N_Z(X → Y) ℓ_Z,  M(X₁ → Y_k) = M(X₁ → Y₁) + k − 1.

Summing over all arcs,

2m·K = Σ_Y ℓ_Y(ℓ_Y − 1)/2 + Σ_{Y ≠ X} ℓ_Y Σ_Z N_Z(X → Y) ℓ_Z.

This is quadratic in ℓ. ∎

`kernel_polynomials.txt` lists all 15 polynomials. They agree exactly (rational arithmetic) with K computed directly as tr((I − P + J/2m)⁻¹) − 1 on 120 random graphs, and with numerical eigenvalues. The matrix code reproduces the paper's values K(K₄ − e) = 301/30 and K(bowtie) = 49/4.

**3. Leading constants.** Let α_H be the maximum of the quadratic part of Q_H over the simplex Σℓ_e = 1, ℓ ≥ 0. It is computed exactly, as the best KKT point over all faces. The cycle-star kernel has α = 55/9, attained with the three loops equal and the three bridges of length 0. Every other kernel has α ≤ 6: two have exactly 6 and the rest less than 5.34.

**4. Other kernels lose for every n ≥ 10.** Write m = n + 2. Let S(m) be the value of 2mK for the balanced cycle star. Then S(m) ≥ (55/9)(m − 3)² + (77/3)(m − 3) + 161/9. For each non-star kernel H:

- Every linear coefficient of Q_H is negative, so Q_H(ℓ) ≤ α_H m² < S(m) for all m ≥ m₀. Here m₀ = 100 for the two kernels with α = 6, and m₀ ≤ 15 for the rest. Beyond m₀ the difference is a quadratic in m that is increasing and positive.
- For 12 ≤ m < m₀, the exact maximum of Q_H over all real ℓ with ℓ ≥ (lower bounds) and Σℓ = m is already strictly below S(m). This is a continuous relaxation, so it bounds every graph of that kernel. It is computed exactly by the same KKT face enumeration.

So no non-star kernel reaches the balanced cycle star at any n ≥ 10. No integer search is needed for this step.

**5. Within the star kernel.** Let the loops have lengths L₁, L₂, L₃ and the paths from the centre have lengths b₁, b₂, b₃. Moving one unit of length from b_i (if b_i ≥ 2) into its own loop L_i changes 2mK by exactly

Δ = 2L_i + 4(L_j + L_k) + 4b_i + 4(b_j + b_k) − 1 > 0.

So every maximizer has all b_i = 1: a cycle star. With b = 1, the coefficient of ΣL_i² at fixed s = ΣL_i is −5/3 < 0. So the lengths must be as equal as possible, which fixes the graph up to isomorphism. ∎

The proof is computer-assisted: steps 1, 3, 4 and the small cases use exact rational arithmetic. Everything is in `nbk_c3.py` (pure Python; numpy only for an optional float cross-check). It runs in about 20 seconds.

## Checks

- **Paper's own values:** K(K₄ − e) = 301/30 and K(bowtie) = 49/4, reproduced.
- **Paper's c = 2 theorem:** the same pipeline reproduces it for n = 6..30 (unique maximizer: two balanced cycles joined by one edge).
- **Independent exhaustive search:** an earlier enumeration over all subdivisions of all kernels, with separate code, found the same maximizers for c = 3 at every n = 5..28. It also found the cycle star for c = 4 at n = 13..16.
- **Star formula:** equals the kernel polynomial for every m = 12..199.
- **c = 4 regime boundaries:** at n = 31–35 the winning graphs of all four competing kernels were built and K computed directly as tr((I − P + J/2m)⁻¹) − 1 in exact arithmetic; all values agree, including the tie at n = 33 (985/9 for both). At n = 521–524 a floating-point computation of the same trace reproduces the exact differences (H − other: −5/2096, +1/3150, −1/6312, +2/1581).

## Files

- `nbk_c3.py`: the full proof computation and all checks.
- `verify_output.txt`: its output.
- `kernel_polynomials.txt`: Q_H and α_H for the 15 kernels.
- `nbk_c4.py` and `c4_proof_output.txt`: the complete c = 4 computation (theorem above).
- `nbk_c5.py` and `c5_proof_output.txt`: the complete c = 5 computation (theorem above).
- `nbk_resist.py`, `run_resist.sh`, `resist_output.txt`, `table6.json`, `table7.json`: the resistance form and the complete c = 6 and c = 7 computations (tables: n → [K, [[shape, lengths, kernel edges], ...]]). `check_resist.py`, `check_resist_output.txt`: independent checks.
- `nbk_chain_constant.py` and `chain_constant_output.txt`: the leading constant (6c + 55)/12 of every spacer chain, for every c.
- `alpha-scan/`: all kernels for c ≤ 8. `run.sh` builds and runs `kernels.cpp` (generator) and `alpha.c` (leading constants); `ties.py` identifies the kernels attaining the maximum; `top_c*.txt` are the top lists.
- `nbk_c5_alpha.py` and `c5_alpha_output.txt`: the earlier c = 5 scan of leading constants (superseded).
- `nbk_general_c.py` and `general_c_output.txt`: spaced dumbbells vs cycle stars for c = 4..10, and the c = 5 second-order comparison.
- `nbk_c4_star_vs_H.py` and `c4_output.txt`: the earlier star-vs-H comparison for n = 13..60 (superseded by `nbk_c4.py`).

## Status and credit

- **Not refereed.** No earlier answer was found: GitHub issue and code search for the arXiv number and for "nonbacktracking Kemeny", the FlareZ123/sniper and trureturing trees, and a web search (Dec 10, 2026); the two trees were checked again on Dec 14, before the c = 5 result was posted, and on Dec 22 before c = 6 and 7 (see "Related work" above). The sniper project is working on related questions from Breen–Kempton–Knudson–Shumway (arXiv:2510.06650) and cites this paper, but has nothing on this question.
- The method (per-kernel polynomials plus a comparison) is the authors' own bicyclic approach, automated.
- Done with Claude (Anthropic): the computation, proof and write-up.
