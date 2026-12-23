# Non-degenerate periodic integer continued fractions of √m: an answer to Yoshizaki's question

Note (3 pages): [`picf.pdf`](picf.pdf), source `picf.tex`. The proof below is the same in plain text.

Source: *Pre-period independence of periodic integer continued fraction expansions of √m*, arXiv:2612.09467 (December 2026).

Independent work: the paper's author told us on Dec 10–11, 2026 that another reader had independently found a different proof at about the same time.

**Notation from the paper.**
- A PICF expansion √m = [b₁, …, b_N, overline(a₁, …, a_ℓ)] has integer partial quotients, zeros allowed. It is of *(N, ℓ)-type*.
- It is *non-degenerate* if b₂⋯b_N a₁⋯a_ℓ ≠ 0.
- M_{N,ℓ} is the set of non-square m > 0 for which √m has such an expansion; M*_{N,ℓ} is the set for which it has a non-degenerate one.

The paper proves M_{1,ℓ} = M_{N,ℓ} for all N and ℓ (its Theorem 1.2), and M_{N,ℓ} = M*_{1,ℓ} for ℓ ≤ 3 (Theorem 1.4). It ends with (Question 4.1):

> **Question.** Do we have M_{1,ℓ} = M*_{1,ℓ} for every ℓ? An affirmative answer would imply M*_{1,ℓ} = M*_{N,ℓ} for all N and ℓ.

## Answer: yes

**Theorem.** M_{1,ℓ} = M*_{1,ℓ} for every ℓ ≥ 1. Hence, by the paper's Theorem 1.2, M*_{1,ℓ} = M*_{N,ℓ} = M_{N,ℓ} for all N, ℓ ≥ 1.

The proof translates the question into walks in the Farey graph and uses one symmetry of Pell matrices. The paper's Lemma 2.5 (`pell_fICF_lem`) does the work of turning a walk into a convergent PICF.

### Notation

- M(c) = [[c, 1], [1, 0]] acts on ℚ ∪ {∞} by Möbius transformations, M(c)x = c + 1/x.
- The Farey graph F has vertices ℚ ∪ {∞}, with p/q ~ r/s adjacent when |ps − qr| = 1. GL₂(ℤ) acts on F by automorphisms. N(x) is the set of neighbours of x, and N(∞) = ℤ.
- A walk is a sequence of adjacent vertices; d(x, y) is the graph distance; a geodesic is a shortest walk.
- A walk *backtracks* at x_k if x_{k+1} = x_{k−1}.
- For a Pell solution u² − m v² = ±1, write P = [[u, mv], [v, u]] and w = P∞ = u/v.

As in the paper (its Lemma 2.4), u/v = [c₀, …, c_{n−1}] if and only if x_k = M(c₀, …, c_{k−1})∞ (0 ≤ k ≤ n) is a walk from ∞ to u/v.

### Lemma 1 (zero partial quotients are backtracks)

For that walk and 1 ≤ k ≤ n − 1: c_k = 0 if and only if x_{k+1} = x_{k−1}.

*Proof.* Put G = M(c₀, …, c_{k−1}). Then x_{k+1} = G(c_k), and x_{k−1} = M(c₀, …, c_{k−2})∞ = G(0), since M(c)·0 = ∞. G is injective. ∎

### Lemma 2 (reduction to walks), ℓ ≥ 2

(a) If m ∈ M_{1,ℓ}, then there are integers u, v with v ≠ 0, u² − mv² = (−1)^ℓ and d(∞, u/v) ≤ ℓ.

(b) Let (u, v) be such a pair and P = [[u, mv], [v, u]]. Suppose ∞ = x₀, x₁, …, x_ℓ = u/v is a walk that never backtracks and has x_{ℓ−1} ≠ P(x₁). Then m ∈ M*_{1,ℓ}.

*Proof.*

(a) Let √m = [b, overline(a₁, …, a_ℓ)]. By the definition of the PCF variety, E = M(b) M(a₁, …, a_ℓ) M(b)⁻¹ = [[u, mv], [v, u]] with det E = (−1)^ℓ, and v ≠ 0 by Brock–Elkies–Jordan, Cor. 4.4 (both as used in the paper). Since M(b)⁻¹∞ = 0 and M(a_ℓ)·0 = ∞,

u/v = E∞ = M(b, a₁, …, a_ℓ)·0 = M(b, a₁, …, a_{ℓ−1})∞ = [b, a₁, …, a_{ℓ−1}].

This is a walk of length ℓ from ∞ to u/v.

(b) Read the walk as u/v = [c₀, …, c_{ℓ−1}] with c₀ = x₁. By Lemma 1, c₁, …, c_{ℓ−1} ≠ 0. The paper's Lemma 2.5 gives an integer c_ℓ with √m = [c₀, overline(c₁, …, c_ℓ)] (or the same with every c_i negated, which keeps them non-zero). Its proof, after replacing (u, v) by (−u, −v) if necessary, also gives M(c₁, …, c_ℓ) = M(c₀)⁻¹ P M(c₀). So M(c₀, …, c_{ℓ−1}) = P M(c₀) M(c_ℓ)⁻¹. Apply both sides to 0:

- the left side gives x_{ℓ−1};
- the right side gives P(M(c₀)(−1/c_ℓ)) = P(c₀ − c_ℓ), with −1/0 = ∞ when c_ℓ = 0.

So x_{ℓ−1} = P(x₁ − c_ℓ), and c_ℓ = 0 exactly when x_{ℓ−1} = P(x₁). By hypothesis c_ℓ ≠ 0, and the expansion is non-degenerate. ∎

### Lemma 3 (Farey facts)

(i) Consecutive integers are adjacent.

(ii) If x ∉ ℤ, every walk from ∞ to x passes through ⌊x⌋ or ⌈x⌉. (Farey edges do not cross, and the edge between ⌊x⌋ and ⌈x⌉ separates x from ∞.) So every geodesic from ∞ to x starts with g₁ ∈ {⌊x⌋, ⌈x⌉}, because d(∞, ⌊x⌋) = d(∞, ⌈x⌉) = 1.

(iii) Geodesics never backtrack. If g has length d ≥ 3, then g₂ ∉ N(∞) and g_{d−2} ∉ N(g_d); otherwise there would be a shortcut.

(iv) N(P∞) = P(ℤ), and P(n), P(n + 1) are adjacent.

### Lemma 4

If u² − mv² = ±1 with m ≥ 2 non-square and v ≠ 0, then |u| > |v|, unless m = 2 and |u| = |v| = 1.

*Proof.* u² = mv² ± 1 ≥ 2v² − 1 ≥ v², with equality throughout only when m = 2 and v² = 1. ∎

### Lemma 5 (the key step: every geodesic closes without backtracking)

Let w = P∞ and d = d(∞, w) ≥ 2. Then every geodesic g from ∞ to w has g_{d−1} ≠ P(g₁).

*Proof.*

1. Let σ(x) = −x, the matrix diag(1, −1). Since P has equal diagonal entries, σPσ = [[u, −mv], [−v, u]], which is P⁻¹ as a Möbius map.
2. So R = Pσ is an automorphism of F with R(∞) = P∞ = w and R(w) = P(σPσ)(σ∞) = ∞.
3. Hence h_k = R(g_{d−k}) is again a geodesic from ∞ to w.
4. Suppose g_{d−1} = P(g₁). Then h₁ = R(g_{d−1}) = PσP(g₁) = P(σPσ)(σg₁) = −g₁.
5. By Lemma 3(ii), both g₁ and −g₁ lie in {⌊w⌋, ⌈w⌉} (w ∉ ℤ because d ≥ 2). Two consecutive integers are never negatives of each other, so g₁ = 0, and then |w| < 1.
6. But |w| = |u/v| > 1 by Lemma 4. (The exception m = 2, |u| = |v| = 1 gives w ∈ ℤ, so d = 1.) This is a contradiction. ∎

### Lemma 6 (every length works)

Let w = P∞, d = d(∞, w), and ℓ ≥ max(d, 2). Then there is a walk ∞ = x₀, …, x_ℓ = w that never backtracks and has x_{ℓ−1} ≠ P(x₁).

*Proof.* Write s = ℓ − d ≥ 0.

**Case d ≥ 2, s = 0.** Any geodesic works, by Lemma 5.

**Case d ≥ 2, s ≥ 1.**
- Fix a geodesic g, and let π ∈ ℤ with P(π) = g_{d−1} (Lemma 3(iv)).
- For s₁ + s₂ = s (s₁, s₂ ≥ 0), take the walk

  ∞ → g₁ + s₁ → g₁ + s₁ − 1 → ⋯ → g₁ + 1 → g₁ → g₂ → ⋯ → g_{d−1} → P(π + 1) → ⋯ → P(π + s₂) → w.

  Its length is d + s₁ + s₂ = ℓ.
- Consecutive vertices are adjacent by Lemma 3(i) and (iv).
- It does not backtrack: the integer chain is monotone, and g₂ is not an integer (Lemma 3(iii)); the chain P(π + j) is monotone in j, and g_{d−2} ∉ N(w).
- When d = 2 (so g₁ = g_{d−1}), use only s₁ ∈ {0, s}, so that at most one of the two chains is non-empty.
- We have x₁ = g₁ + s₁ and x_{ℓ−1} = P(π + s₂). So the closing condition fails only if g₁ + s₁ = π + s − s₁, which happens for at most one value of s₁.
- Among the allowed values of s₁ (at least two, since s ≥ 1), one works.

**Case d = 1.** Here w ∈ ℤ, v = ±1, m = w² + δ with δ = ±1, and P(x) = (wx + m)/(x + w) as a Möbius map. Since ℓ ≥ 2, s ≥ 1.
- Take ∞ → w + εs → w + ε(s − 1) → ⋯ → w + ε → w, with ε = ±1.
- It does not backtrack. Also x₁ = w + εs and x_{ℓ−1} = w + ε.
- P(w + εs) = w + δ/(2w + εs), so the closing condition fails only if 2w + εs = δε.
- Both signs ε fail only if 2w + s = δ and 2w − s = −δ, that is s = δ − 2w = δ + 2w, which forces w = 0. That is impossible, since m = w² + δ ≥ 2 needs |w| ≥ 1. ∎

### Proof of the theorem

- ℓ = 1 is in the paper (its Theorem 1.4 covers ℓ ≤ 3).
- For ℓ ≥ 2, let m ∈ M_{1,ℓ}. Lemma 2(a) gives a Pell pair (u, v) with d(∞, u/v) ≤ ℓ. Lemma 6 gives the required walk, and Lemma 2(b) gives m ∈ M*_{1,ℓ}.
- The reverse inclusion is trivial. ∎

## Computer checks (not needed for the proof)

| File | What it does | Result |
|---|---|---|
| `construct.py` → `construct_output.txt` | For every non-square m ≤ 1500, every Pell matrix P^{±k} (k ≤ 3) with d ≤ 14, and every ℓ from max(d, 2) to d + 6 of the right parity: builds the walk of Lemma 6, converts it to a word, closes it with the formula of the paper's Lemma 2.5, and checks that all period entries are non-zero, the Brock–Elkies–Jordan conditions hold, and the value is √m. | 20,130 cases, all pass |
| `geo.py` → `geodesic_output.txt` | Lists every geodesic from ∞ to P^k∞ (m ≤ 3000, k ≤ 3) and tests Lemma 5 directly. | 26,102 geodesics, none fail |
| `picf.c` | The first, independent screen. Enumerates every period word with entries in [−A, A] and records which m get a degenerate or a non-degenerate (1, ℓ)-type expansion. | ℓ = 4, A = 160: the two sets agree for all m ≤ 2000. ℓ = 5, A = 50: agree for m ≤ 400. Smaller A leaves spurious gaps: a zero merges two entries into a larger one, which the box doesn't reach. |

Priority check (2026-12-09): GitHub code and issue search on the arXiv id and on the paper's terms, plus arXiv, found no answer.

## Status

Written 2026-12-09 to 12-10; not refereed. The proof and code were produced with Claude (Anthropic) at Jonny Nadeau's direction. Corrections welcome as issues.
