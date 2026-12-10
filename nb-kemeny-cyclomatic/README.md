# Nonbacktracking Kemeny constant: the maximizers with cyclomatic number 3

**Paper:** Li, Sun and Yang, *Extremal problems for nonbacktracking Kemeny's constant*, arXiv:2612.12817 (Dec 2026). Section 6 asks:

> Determine which connected simple graphs of prescribed order and minimum degree at least two maximize K_E^nb(G) for a fixed cyclomatic number greater than two.

The paper settles cyclomatic number 2: two cycles of balanced lengths joined by one edge. This folder settles **cyclomatic number 3** for every order n ≥ 10, and gives the small cases n = 5–9.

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

**c = 4 is different: the cycle star is *not* the maximizer for large n.** The same kernel method gives the 111 kernels of cyclomatic number 4. Two of them have a larger leading constant than the 4-cycle star (α = 13/2):

- the **H-shaped cycle tree**, α = 79/12: two adjacent centre vertices of degree 3, each carrying two pendant cycles by single edges;
- two related kernels, α = 533/81.

Comparing best configurations with all connecting paths of length 1:

- **n = 13–16:** the cycle star is the maximizer. This is exhaustive over all graphs, from an earlier independent scan.
- **n = 44–60:** the best H-shaped tree beats the best cycle star (checked for each n).
- **All large n:** the leading constants (79/12 > 13/2) settle it. Every subdivision of the star kernel has 2mK ≤ (13/2)m² − m, while balanced H-trees reach (79/12)m² − O(m).

So for c = 4 the answer depends on n. The H-shaped kernel is the unique kernel with the largest leading constant, so for all sufficiently large n every maximizer is a subdivision of it. The best lengths inside it, the exact crossover, and whether the α = 533/81 kernels win anywhere in between are open.

A natural guess for general c is trees of cycles with all branch vertices of degree 3. For c = 3 the only such tree is the cycle star, which would explain why the star wins there. This guess is untested.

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

## Files

- `nbk_c3.py`: the full proof computation and all checks.
- `verify_output.txt`: its output.
- `kernel_polynomials.txt`: Q_H and α_H for the 15 kernels.
- `nbk_c4_star_vs_H.py` and `c4_output.txt`: the 111 kernels with c = 4, their leading constants, and best cycle star vs best H-shaped tree for n = 13..60.

## Status and credit

- **Not refereed.** No earlier answer was found: GitHub issue and code search for the arXiv number and for "nonbacktracking Kemeny", the FlareZ123/sniper and trureturing trees, and a web search (all Dec 10, 2026). The sniper project is working on related questions from Breen–Kempton–Knudson–Shumway (arXiv:2510.06650), but not this one.
- The method (per-kernel polynomials plus a comparison) is the authors' own bicyclic approach, automated.
- Done with Claude (Anthropic): the computation, proof and write-up.
