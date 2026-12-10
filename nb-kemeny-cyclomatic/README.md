# Nonbacktracking Kemeny constant: the maximizers with cyclomatic number 3 and 4

**Paper:** Li, Sun and Yang, *Extremal problems for nonbacktracking Kemeny's constant*, arXiv:2612.12817 (Dec 2026). Section 6 asks:

> Determine which connected simple graphs of prescribed order and minimum degree at least two maximize K_E^nb(G) for a fixed cyclomatic number greater than two.

The paper settles cyclomatic number 2: two cycles of balanced lengths joined by one edge. This folder settles **cyclomatic number 3** (every n ≥ 10, plus n = 5–9) and **cyclomatic number 4** (every n ≥ 7; see below). For c = 4 the answer changes with n, and short cycles appear as spacers. Some data on c = 5 is included.

**Write-up:** a 5-page note with all results and proofs is [`../nb-kemeny-note/nb-kemeny.pdf`](../nb-kemeny-note/nb-kemeny.pdf).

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

**What this says about general c.** The cycle star is optimal only for c = 3 (where it is the only tree of cycles) and, for c = 4, in the window 13 ≤ n ≤ 33. For large n the c = 4 maximizer is a tree of four long cycles. In between, graphs with a triangle as a "spacer" at a branch vertex win.

## General c: spaced dumbbells beat the cycle star

Define the **spaced dumbbell** D_c: two "cherries" (a centre vertex with two pendant cycles) joined by a path whose c − 4 interior vertices each carry one short cycle (a triangle). Only the four cherry cycles grow with n; the triangles act as spacers. D₄ is the H-tree.

- **Leading constants (exact, `nbk_general_c.py`).** For every 4 ≤ c ≤ 10, D_c has leading constant (the limit of 2mK/m²) at least **(6c + 55)/12**, which grows linearly in c. Every cycle star has 2(4 − 7/(2c) + 2/c²) < 8. So for 4 ≤ c ≤ 10 the spaced dumbbells beat every cycle star for all large n, by a margin that grows with c (1.3% at c = 4, 31% at c = 10).
- **c = 5 (`nbk_c5_alpha.py`).** We enumerated all 1,076 kernels, with exact canonical forms; the method reproduces 15 and 111 for c = 3, 4. The largest leading constant is 85/12, tied between D₅ and a variant whose spacer is a short theta instead of a triangle.
  - The tie breaks at second order: the exact constrained continuous maxima differ by m/3 − 63/4 in D₅'s favour. Integer maxima at n = 30 and 50 agree (D₅ ahead by about 1.2 in K).
  - So for large n the c = 5 maximizer is presumably D₅ with balanced long cycles and a triangle spacer. The screening of the other kernels' leading constants is floating-point, with a margin of 0.015, and exact for the top four, so this is strong computer evidence, not yet a full proof.
- **Conjecture.** For every c ≥ 4 and all sufficiently large n, the maximizers are spaced dumbbells D_c with triangle spacers and four balanced long cycles, and the maximum is ((6c + 55)/24 + o(1))·n. For moderate n other configurations win, as the complete c = 4 table shows.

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
- `nbk_c5_alpha.py` and `c5_alpha_output.txt`: all 1,076 kernels with c = 5 and their leading constants.
- `nbk_general_c.py` and `general_c_output.txt`: spaced dumbbells vs cycle stars for c = 4..10, and the c = 5 second-order comparison.
- `nbk_c4_star_vs_H.py` and `c4_output.txt`: the earlier star-vs-H comparison for n = 13..60 (superseded by `nbk_c4.py`).

## Status and credit

- **Not refereed.** No earlier answer was found: GitHub issue and code search for the arXiv number and for "nonbacktracking Kemeny", the FlareZ123/sniper and trureturing trees, and a web search (all Dec 10, 2026). The sniper project is working on related questions from Breen–Kempton–Knudson–Shumway (arXiv:2510.06650), but not this one.
- The method (per-kernel polynomials plus a comparison) is the authors' own bicyclic approach, automated.
- Done with Claude (Anthropic): the computation, proof and write-up.
