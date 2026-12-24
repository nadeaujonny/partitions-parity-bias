# Cubic growth of the nonbacktracking Kemeny constant: the constant is 1/297

## Priority: the constant 1/297 was first proved by FlareZ123/sniper

[FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/main/problems/nonbacktracking-stationary-hitting/im-results) has a complete proof that the constant is 1/297, committed on **December 11, 2026** (`cubic-growth-coefficient-agent11.md`, `resistance-density-sharp-agent11.md`, commits d1d7eb7120 and 033fd0a15c). It includes the K₄ chain and the sharp resistance bound 2/11 per vertex. Our K₄ chain (December 22) and our proof (December 23) were found independently but came later. Earlier versions of this page said that no such result was known; that was wrong, because our search had missed those files.

The error term O(n²) and a description of all graphs near the maximum were first proved by [Octopus Math](https://github.com/octopus-sios/math-killer/tree/main/results/nonbacktracking-kemeny-extrema) and, independently, by [J. Cardi](https://github.com/devvv1337/mathematical-results/tree/main/arxiv/2612.12817/asymptotics), both on Dec 12, 2026; we found their papers on Dec 23, after posting ours. What we have not found elsewhere: the maximum hitting time, the constants for clique-free graphs and for every minimum degree, and the exact maximizers for large n.

## Update, December 23, 2026: an independent proof, with extensions

**Theorem.** M_E(n) and M_V(n) are both n³/297 + O(n²). This answers the question about leading asymptotics in Section 6 of arXiv:2612.12817.

19-page proof: [`../nb-kemeny-note/nb-kemeny-cubic-sharp.pdf`](../nb-kemeny-note/nb-kemeny-cubic-sharp.pdf). Not refereed. Done with Claude (Anthropic).

- **Sharp resistance bound (also in FlareZ123/sniper, December 11).** If N vertices of degree at least two lie between two non-adjacent terminals, the resistance is at most 1 + 2N/11, with equality for chains of K₄'s. Proof: cut the graph at its bridges and cut vertices, and send half of the current along each of two disjoint paths with as few vertices as possible. That costs at most 2/11 per vertex, except in blocks with at most 7 vertices, which are checked one by one in exact arithmetic.
- **From resistance to the constant.** Contract the neighbourhoods of the vertices whose degree is at least a small constant times n. If the contracted sets have A vertices in total, then K_E ≤ (A²/8)·(2/11)(n − A) + O(n²), and the maximum over A is n³/297.
- **Hitting times.** The largest mean hitting time between two arcs is 8n³/297 + O(n²).
- **Graphs without large cliques.** Without K_{r+1} the constant is (1 − 1/r)·ρ/54, where ρ is the best resistance per vertex of the connecting chain:

  | class | constant | best chain | ρ |
  |---|---|---|---|
  | triangle-free, or bipartite | 1/810 | K_{2,3} | 2/15 |
  | no K₄, or 3-colourable | 1/486 | K₄ minus an edge | 1/6 |
  | no K_{r+1}, r ≥ 4 | (1 − 1/r)/297 | K₄ | 2/11 |

  This part uses floating-point enumeration of small blocks (up to 13 vertices for triangle-free graphs), with gaps far above rounding error.
- **Error term (evening of December 23).** M_E(n) = n³/297 + O(n²), and the order n² is right: M_E(n) ≥ n³/297 + (113/396)n² − O(n), from two cliques joined by a K₄ chain (`second_term.py`). The first version of the note had O(n^(5/2)). The new point is that vertices of degree at least 50 cost definitely less than 2/11 each, so high-degree vertices can be cut off at a constant fraction of n (`attack_saving.py` tests this). The same error term holds for hitting times, clique-free classes and minimum degree (`mindeg_strict.py`). The second coefficient 113/396 is exact, see below.
- **Minimum degree at least δ (evening of December 23).** The constant is unchanged for δ = 3, and is **(δ − 2)/(54δ(δ − 1)) for every δ ≥ 4** (chains of K_{δ+1} minus an edge). The first version of the note had this only for δ ≥ 264. The new idea is to order the vertices of a block by potential and to bound each potential gap by the edges crossing it. The prefix sums that come out are the Green function of a path, which gives closed bounds.
  - δ ≥ 11: by hand (`mindeg_large.py` checks the closed formulas).
  - 5 ≤ δ ≤ 10: `mindeg_proof.py`, branch and bound with linear programs. Every one of the roughly 117,000 leaves is re-checked in rational arithmetic, so the LP solver need not be trusted. About 5 minutes; output `mindeg_proof_output.txt`.
  - δ = 4: `mindeg4.py` (exact) and the enumeration of all blocks on at most 9 vertices (floating point).
  - Tests not used in the proof: all connected graphs on up to 11 vertices, every pair of ends, every δ ≥ 4 (14.7 billion cases, no violation, equality only at K_{δ+1} minus an edge and two linked copies of K₅ minus an edge; `mindeg_exhaustive.cpp`, `mindeg_exhaustive_output.txt`); every inequality of the proof on 32,000 random blocks (`attack_mindeg.py`); simulated annealing (`mindeg.cpp`).
- **Exact maximizers for all large n (evening of December 23).** There is an n₀ (not computed) such that for n ≥ n₀ the graphs with the largest K_E are exactly two cliques whose orders differ by at most one, joined by a chain of L copies of K₄, with L the integer nearest to (n − 49)/12. So M_E(n) = n³/297 + (113/396)n² + O(n). Proof: any vertex outside the K₄ chain costs a constant times n², any missing clique edge about n/33, any imbalance of the cliques a constant times n. `family_formula.py` has the exact rational formula for K_E of these graphs, `special_end.py` the finite check used in the proof, `attack_extremal.py` tests with random defects.
- **Small n (conjecture).** The same graphs from n = 202 on, and the complete graph for 4 ≤ n ≤ 201. Checked by enumeration for n ≤ 10 and by annealing up to n = 28; at n = 201 the two shapes differ by only 0.34 in about 40,197.
- **Comparison.** For the simple random walk the constants are 1/54 (Aldous–Fill problem, proved by [Y. Shmalo](https://github.com/yspennstate/maximal-kemeny-constant), who also contracts neighbourhoods of high-degree vertices) and 4/27 (Brightwell–Winkler). The nonbacktracking constants are 2/11 times these.
- **Code used in the proof:** `cubic_sharp.py` (30 s, exact; output `sharp_output.txt`). For the clique-free classes also `clique_free.py`, `clique_free_small.py` (exact), `end_pieces.cpp`, `class_blocks.cpp` (enumeration with nauty's geng; output `clique_free_enumeration.txt`).
- **Tests not used in the proof:** `attack_pieces.py` (356,000 graphs), `block_check.cpp` (all 912,898,348 connected graphs with minimum degree at least 2 on at most 11 vertices, no violation; output `block_check_output.txt`), `commute.py` (hitting-time formula), `attack_clique_free.py` (127,000 graphs), `class_search.cpp` (search), `exhaustive_max.cpp`, `anneal_max.cpp`, `extremal_family.py`, `extremal_local.py` (exact maximizers), `family_values.py` (values of the extremal family; the complete graph is better up to about n = 200).
- **Other earlier work:** the Zenodo record 23002143 mentioned below gives the lower constant 1/540.

---

# December 22: constant between 1/297 and 0.0578 (was 1/648 and 9)

## Update, December 22, 2026

**Theorem.** (1/297 + o(1))·n³ ≤ M_V(n), M_E(n) ≤ (0.0578 + o(1))·n³.

3-page proof: [`../nb-kemeny-note/nb-kemeny-cubic-constant.pdf`](../nb-kemeny-note/nb-kemeny-cubic-constant.pdf).

- **Lower bound.** Join two cliques of n/3 vertices by a chain of n/12 copies of K₄, consecutive ones linked by single edges that end at two different vertices of each K₄. The crossing probability of L blocks is 11/(11 + 8L), and the rest is the paper's Section 3 argument. This beats the triangle path below (1/324).
- **Upper bound.** From the effective-resistance formula in `../nb-kemeny-note/nb-kemeny-general.pdf`, K_E ≤ m·max R + 5m/2. A shortest path with t vertices limits both the resistance (≤ 3t(n − t)/(3n − t)) and the number of edges (≤ (n − t)²/2 + 3n). The best trade-off gives max 3x(1 − x)³/(2(3 − x)) = 0.05771….
- **Correction.** The conjecture further down (e·κ ≥ 6 for every periodic bridge, so 1/324 is best for this shape) is **false**: the K₄ chain has e·κ = 11/2. The earlier search only tried paths, cycles and triangles as building blocks.
- **New conjecture (proved December 23, see the top).** A bridge with N inner vertices has resistance at most 1 + 2N/11 (exact statement in the note), with equality for K₄ chains. Checked for all graphs with N ≤ 7 (`bridge_exhaustive.cpp`); annealing up to N = 28, three seeds each, found no counterexample, and equality exactly at the multiples of 4 (`bridge_anneal.cpp`, `bridge_output.txt`). It would make 1/297 best for two cliques joined by a sparse bridge at one vertex each.
- Checks: `nbk_cubic_k4.py`, `check_upper.py`, output in `k4_output.txt`.
- Earlier work: the same lower bound was already in FlareZ123/sniper (December 11), which our search of December 22 missed. A Zenodo record (23002143, September 2026) has a different cubic family, two cliques joined by a path with pentagons. Its abstract gives the lower constant 1/540.

Everything below is the earlier result (1/324), kept for the record.

---

# Earlier: lower-bound constant 1/324 (was 1/648)

**Paper:** Li, Sun and Yang, *Extremal problems for nonbacktracking Kemeny's constant*, arXiv:2612.12817 (Dec 2026). They prove

(1/648 + o(1))·n³ ≤ M_E(n), M_V(n) ≤ 9n³,

where M_E(n) and M_V(n) are the maxima, over admissible graphs on n vertices, of the directed-edge constant K_E^nb and the vertex first-hitting constant K_V,hit^nb. Admissible means connected, simple, minimum degree ≥ 2, not a cycle. Their Section 6 asks for the leading asymptotics.

**Write-up:** a 5-page note with all results and proofs is [`../nb-kemeny-note/nb-kemeny.pdf`](../nb-kemeny-note/nb-kemeny.pdf).

## Result

**Theorem.** M_V(n) ≥ (1/324 + o(1))·n³ and M_E(n) ≥ (1/324 + o(1))·n³.

This doubles the paper's lower constant.

**Construction T_{s,ℓ}.** Take two cliques K_s, with a vertex x in one and a vertex y in the other. Join x to y by a path x = v₀, v₁, …, v_ℓ = y, and attach a triangle v_i t_i u_i at every interior path vertex. The graph has order n = 2s + 3(ℓ − 1). It is admissible, and it is a member of the "spaced" family that also appears in `../nb-kemeny-cyclomatic/`.

**Proof.** This follows the paper's Section 3 line by line, with two new inputs (both checked in exact arithmetic in `nbk_cubic.py`):

1. **Crossing probability.** An attempt is a traversal of the arc x → v₁. It reaches y before returning to x with probability exactly 2/(ℓ + 1), the same as for the paper's chain of 4-cycles.
   - At v_i the walk either moves on along the path (probability 1/3) or enters the triangle (2/3).
   - Coming out of the triangle it is equally likely to go either way, so arriving from one side it continues with probability 2/3 and reverses with 1/3.
   - That is exactly the paper's recursion (3.1)–(3.2).
2. **Waiting time.** After a failed attempt (arc v₁ → x), the expected time until the next attempt arc x → v₁ is exactly s(s − 1) + 1. By Kac's formula, the clique's s(s − 1) arcs plus the two bridge arcs form a doubly stochastic return chain. The paper's chain has two entry arcs and waits (s² − s + 2)/2; here there is a single entry arc, so the wait doubles.

So E T_{L→R} ≥ F := (ℓ − 1)(s² − s + 1)/2, as in their Lemma 3.4. Their Proposition 3.6 then gives K_V,hit^nb ≥ 2((s − 1)²/(2m))²·F with m = s(s − 1) + 4ℓ − 3. Choosing s ≈ n/3 and ℓ ≈ n/9 makes this (1/324 + o(1))·n³. Their Lemma 3.5 (K_V ≤ 1 + K_E) transfers the bound to K_E^nb. ∎

## Why this bridge

For a clique–bridge–clique graph, K ≈ T/2, where T is the expected crossing time of the bridge.

- T ≈ (number of clique arcs)/(e·p). Here e is the number of arcs from the attachment vertex into the bridge, and p is the crossing probability.
- If the bridge uses B vertices and p·B → κ, the best split (s = B = n/3) gives K ≈ n³/(54·e·κ).

The paper's chain of 4-cycles has e = 2 and κ = 6, so e·κ = 12, which gives 1/648. The triangle-path has e = 1 and κ = 6, so e·κ = 6, which gives 1/324.

A search over periodic bridges ranked them by e·κ (values at ℓ = 400; the limit is 6 for the best). The bridges were parallel bundles of 1–3 paths with lengths up to 4, with decorations at the joints (no cycle, one cycle of length 3, 4 or 5, or two cycles). Results:

| bridge | e·κ |
|---|---|
| path with a triangle at every vertex | ≈ 5.97 → 6 |
| path with two triangles per vertex | 7.47 |
| path with a 4-cycle per vertex | 7.96 |
| chain of triangles glued at vertices (cost 2 per unit, but e = 2) | 7.97 → 8 |
| paper's 4-cycle chain | 11.95 → 12 |
| powers of paths, ladders | ≥ 9.6 |

A second, broader search tried 918 designs: periodic units of one or two joints, with asymmetric bundles of 1–3 paths of lengths 1–3, an optional triangle at each joint, and attachment by the natural edges or by a single pendant edge. Several designs come close to 6 at length 240 (5.92–5.95). At lengths 960 and 3,840 they converge to exactly 6 (Richardson extrapolation 5.99998–6.00000), for example "edge, then edge-plus-2-path, alternating". **Conjecture (now known to be false, see the top):** e·κ ≥ 6 for every periodic bridge, so 1/324 is the best constant obtainable from clique–bridge–clique constructions.

So 1/324 was the best constant among the bridges tried here; the K₄ chain at the top is better.

## Numbers

From `cubic_output.txt`. The bound divided by n³ is 0.003035 at n = 10³ and 0.003086 (= 1/324 to 6 digits) at n = 10⁵.

Exact K_E^nb (trace of the fundamental matrix, floating point) at comparable orders:

| s | new T (n, K) | paper's G (n, K) |
|---|---|---|
| 12 | 33, 461.6 | 35, 380.7 |
| 18 | 51, 1215.4 | 53, 940.5 |
| 24 | 69, 2457.4 | 71, 1816.4 |
| 30 | 87, 4295.5 | 89, 3062.4 |

The new family is larger at every size, even with fewer vertices.

## Status and credit

- Not refereed. No earlier improvement of 1/648 was found: GitHub issue and code search, the FlareZ123/sniper tree, and the web (Dec 10, 2026). Sniper's notes mention cubic growth for clique chains, with no constant.
- The proof is the paper's, with a different bridge.
- Done with Claude (Anthropic).
