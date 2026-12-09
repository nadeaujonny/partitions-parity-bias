# Missing and present integers for k ≥ 2: the Du–Singh question

*Work done with Claude (Anthropic), 9 December 2026. Partial answer: Theorems 1 and 2 are proved.
Everything about the order of Me and Mo is exact computation up to n = 20000 plus a heuristic
saddle-point analysis. It is labelled as conjecture throughout.*

## The question

J. Q. D. Du and G. Singh, *Parity biases for missing and present integers in partitions*,
arXiv:2611.40580 (30 Nov 2026), §6, ask what the inequalities are for k ≥ 2 in the
following setting.

For a partition λ of n with largest part L:

- M_k(λ) = #{1 ≤ j ≤ L : j occurs fewer than k times in λ};
- P_k(λ) = number of parts of λ different from k, counted with multiplicity.

Me(k,n) and Mo(k,n) count the partitions of n with M_k even and odd; Pe(k,n) and Po(k,n) do the
same for P_k. Then Me + Mo = Pe + Po = p(n). Put

  a_k(n) = Me(k,n) − Mo(k,n),  b_k(n) = Pe(k,n) − Po(k,n).

The order of the four numbers is the order of {a, −a, b, −b}.

**k = 1.** This is Du–Singh Theorems 1.3–1.4. For n > 34:

- even n: Me > Pe > Po > Mo;
- odd n: Me > Po > Pe > Mo.

## Theorem 1 (generating functions; proved)

1. Σ_n b_k(n) qⁿ = (1+qᵏ)/(1−qᵏ) · (q;q²)_∞.

2. Σ_n a_k(n) qⁿ = 2 T_k(−qᵏ) − T_k(−q), where

   T_k(z) = Σ_{L≥0} (2;qᵏ)_L z^L / (q;q)_L,  with (2;qᵏ)_L = ∏_{0≤j<L}(1 − 2q^{jk}).

   For k = 1 the q-binomial theorem gives T_1(−q) = (−2q;q)_∞/(−q;q)_∞. That recovers the formula of
   Bhoria–Eyyunni–Santra.

**Proof of 1.** Weight each part j ≠ k by −1 and the part k by +1. This gives
∏_{j≠k} 1/(1+q^j) · 1/(1−qᵏ) = (q;q²)_∞ (1+qᵏ)/(1−qᵏ).

**Proof of 2.** Fix the largest part L.

- Each j < L contributes F(q^j), where F(x) = Σ_{m≥0} ε(m) x^m with ε(m) = −1 for m < k and +1 for
  m ≥ k. So F(x) = (2xᵏ − 1)/(1 − x).
- The part L itself contributes F(q^L) + 1 = −q^L (1 − 2q^{L(k−1)})/(1 − q^L).
- So the L-term is −(−q)^L (1 − 2q^{L(k−1)}) (2;qᵏ)_L/(q;q)_L, using (2;qᵏ)_L = −(2qᵏ;qᵏ)_{L−1}.
- Sum over L ≥ 1 and add 1 for the empty partition. The factor q^{L(k−1)} turns (−q)^L into (−qᵏ)^L. ∎

Checks (`check_small.py`, output in `verify_small.txt`):

- brute force over all partitions of n ≤ 40 for k ≤ 6;
- the T_k identity as exact power series through q⁶⁰⁰ for k ≤ 8.

## Theorem 2 (present parts; proved)

For every k ≥ 2 and n ≥ 1: **Pe(k,n) > Po(k,n) for even n and Po(k,n) > Pe(k,n) for odd n**, with
these exceptions only.

| k | exceptional n (inequality fails or is an equality) |
|---|---|
| 2 | none |
| even k ≥ 4 | 2 |
| 3 | 2, 3, 4, 8, 9, 10, 11, 15, 19 |
| 5 | 2, 5, 6, 8, 9, 15 |
| 7 | 2, 7, 8, 10, 11 |
| 9 | 2, 9, 10 |
| 11 | 2, 11 |
| odd k ≥ 13 | 2 |

So for k ≥ 2 the present-part bias is never in doubt beyond n = 19. For k = 1 the threshold is 34
(Du–Singh Thm 1.3).

**Proof.** Replace q by −q in Theorem 1.1.

**Even k.** (−1)ⁿ b_k(n) = d(n) + 2 Σ_{j≥1} d(n − jk), where d(n) counts partitions into distinct odd
parts. Since d(n) ≥ 1 for n ≠ 2, the only failure is n = 2 when k ≥ 4.

**Odd k.** The factor 1 + qᵏ cancels, and

  (−1)ⁿ b_k(n) = e_k(n) − e_k(n−k),

where e_k(n) counts partitions of n into distinct odd parts, none equal to k.

*Injection E_k(n−k) → E_k(n) for n ≥ k + 2.* Let λ be a partition counted by e_k(n−k).

- If 1 ∉ λ: add k − 1 to the largest part and append a part 1.
- If 1 ∈ λ (then λ has at least two parts): delete the 1 and add k + 1 to the largest part.

All parts stay odd and distinct, and no part becomes k. The two cases are told apart by whether 1
lies in the image. Every image μ satisfies one of:

- 1 ∈ μ and μ₁ − μ₂ ≥ k + 1;
- 1 ∉ μ and either μ has one part or μ₁ − μ₂ ≥ k + 3.

*Strictness for n ≥ 62.* Any μ counted by e_k(n) with at least two parts and μ₁ − μ₂ = 2 is
missed. Such a μ is built as (2j+1, 2j−1) ∪ S, with S taken from a menu fixed by n mod 4:

| n mod 4 | menu for S |
|---|---|
| 0 | ∅, {1,3}, {5,7}, {9,11} |
| 1 | {1}, {5}, {9}, {13} |
| 2 | {1,5}, {3,7}, {9,13}, {11,15} |
| 3 | {3}, {7}, {11}, {15} |

- For n ≥ 62 all four choices are admissible: they give distinct j, and 2j − 1 > max S.
- A given k blocks at most two of them: at most two top pairs (consecutive j), or the single item
  containing k.

**Remaining cases.**

- n < k: the value is d(n) > 0 for n ≠ 2.
- n = k and n = k + 1: the values are d(k) − 2 and d(k+1) − 2, positive for k ≥ 13.
- Everything below 62 for k ≤ 61 is computed exactly (`p_side.py`, `verify_p_side.txt`). That
  script also re-checks the witness construction for every odd k and 62 ≤ n ≤ 3000. ∎

## What happens to Me versus Mo (exact data to n = 20000, conjectures)

`compute.py` computes a_k(n) and b_k(n) exactly. The output is in `verify_N20000.json`.

| k | order holding for every n from the stated point up to 20000 | from n |
|---|---|---|
| 2 | even: Me > Pe > Po > Mo; odd: Me > Po > Pe > Mo (the k = 1 pattern) | 8321 |
| 2 | (earlier, for 33 ≤ n ≤ 8320) even: Pe > Me > Mo > Po; odd: Po > Me > Mo > Pe | — |
| 3 | even: Pe > Me > Mo > Po; odd: Po > Me > Mo > Pe | 2250 |
| 4 | same as k = 3 | 10673 |
| 5 | even: Pe > Me > Mo > Po; odd: Po > Mo > Me > Pe | 18153 (**not** final, see below) |
| 6 | same as k = 3 at n = 20000, but Me − Mo still changes sign at n = 19984 | — |
| 7 | at n = 20000: even: Pe > Mo > Me > Po; odd: Po > Me > Mo > Pe (one block of the oscillation; see below) | 17396 (not final) |
| 8 | same as k = 3 at n = 20000, but Me − Mo still changes sign at n = 19784 | — |

For every k = 3..8 and 2250 ≤ n ≤ 20000, Pe and Po are the two extreme classes (|b| > |a|). The
exact last failures of |b| > |a| are at n = 2249, 10, 983, 8, 1113 and 10 for k = 3, …, 8.

The k = 2 switch is the surprise. For every 33 ≤ n ≤ 8320 the present-part difference dominates
(|b| > |a|). From n = 8321 on, the missing-integer difference dominates (|a| > |b|). Small-n data
would have suggested the wrong answer.

### Heuristic explanation (`heuristics.py`, output in `heuristics_output.txt`)

If |G(ζe^{−t})| = exp(E/t + o(1/t)) near a root of unity ζ, and that direction dominates, then the
coefficients grow like exp(2√(E n)).

**b_k.** For every k the dominant point is q → −1, with E_b = π²/24 = 0.41123, from (q;q²)_∞.

**a_k, near q → 1.** In T_k(−q) the terms with L ≤ log 2/(kt) all have the same sign. The rest
alternate and cancel. The positive block gives

  E₁(k) = ∫₀^{s*} log((2e^{−ku} − 1)/(1 − e^{−u})) du, where 2e^{−ks*} + e^{−s*} = 2.

For k = 1 this is exactly Du–Singh's A₂ = 0.61428, which is a check. Values:

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| E₁(k) | 0.614 | **0.451** | 0.367 | 0.314 | 0.276 | 0.248 | 0.225 | 0.207 |

**a_k, near q → −1 for odd k.** There is no alternation there, and the tail sums to
(2;qᵏ)_∞/(q;q)_∞ times a nonzero factor. This gives

  E₋₁(k) = π²/24 − (π²/4 + Li₂(−2))/(2k),

which equals 0.239, 0.308 and 0.338 for k = 3, 5, 7. For even k the analogous value is
π²/24 − π²/(4k).

A numerical scan of |A_k(ζe^{−t})| over all ζ of order ≤ 2k finds no other direction that competes.

**Consequences.**

- **k = 2:** E₁ = 0.451 > E_b = 0.411. So a₂ eventually dominates b₂, and the switch at n = 8321
  should be permanent.
- **k ≥ 3:** every exponent of a_k is below 0.411. So Pe and Po are eventually the extreme
  classes, with the parity alternation of Theorem 2.
- **k = 3, 4, 6, 8, 10:** q = 1 wins (E₁ > E₋₁), so Me > Mo eventually.
- **Odd k ≥ 5, and even k ≥ 12:** q = −1 wins.
  - Near q = −1 the factor (2;q^{2k})_∞ behaves like the theta series Σ(−1)ⁿ w^{n(n−1)/2} 2ⁿ.
  - Its two Poisson terms have equal size and phases ±π log 2/(2kτ).
  - In effect the exponent becomes complex: E₋₁ ± iγ with γ = π log 2/(2k).
  - The saddle point then gives (−1)ⁿ a_k(n) ≈ C e^{2√(E₋₁n)} cos(2 Im√(E₋₁ + iγ) · √n + φ).
  - So (−1)ⁿ a_k(n) should change sign forever, periodically in √n with period

    Δ√n = π / (2 Im √(E₋₁(k) + iπ log 2/(2k))),

    which is **8.446** for k = 5 and **12.029** for k = 7.
  - **Check on the data** (`oscillation_k5_k7.txt`; sign of (−1)ⁿ a_k(n), majority over windows of
    101):

    | k | flips observed at √n | mean spacing | predicted |
    |---|---|---|---|
    | 5 | 33.6, 41.8, 50.3, 58.7, 67.2, 75.7, 84.1, 92.6, 101.0, 109.4, 117.9, 126.3, 134.7 | 8.43 | 8.446 |
    | 7 | 35.6, 47.9, 59.8, 71.8, 83.9, 95.9, 107.8, 119.9, 132.0 | 12.03 | 12.029 |

    This agreement is strong evidence for the mechanism. The next flip for k = 5 should come near
    √n ≈ 143.2 (n ≈ 20500).

## Conjectured answer to the Du–Singh question

1. Present parts (Theorem 2, proved): for k ≥ 2 and n > 19, Pe > Po for even n and Po > Pe for
   odd n.
2. **k = 2:** for n ≥ 8321, Me > Pe > Po > Mo (n even) and Me > Po > Pe > Mo (n odd), the same as
   k = 1.
3. **k = 3 (n ≥ 2250) and k = 4 (n ≥ 10673):** Pe > Me > Mo > Po (n even) and Po > Me > Mo > Pe
   (n odd). The same pattern should hold eventually for k = 6, 8, 10.
4. **Odd k ≥ 5 and even k ≥ 12:** no eventual order. Pe and Po are the extremes, but Me − Mo
   changes sign infinitely often, in blocks of roughly constant length in √n.

Rigorous versions of 2–4 would need explicit circle-method bounds for the non-product series
2T_k(−qᵏ) − T_k(−q). For k = 1 the corresponding bounds are those of Du–Singh, arXiv:2611.07908.

## Overpartitions (the second question in Du–Singh §6)

**Setting.**

- An overpartition may overline the first occurrence of each part size. m_j is the *total*
  multiplicity of the size j.
- M̄_k counts the j ≤ L with m_j < k.
- ψ_k counts the non-overlined parts with size in S_k, plus all overlined parts when k is even. Here
  S_k = {j < k : j ≡ k mod 2} ∪ {j > k : j ≢ k mod 2}, as in Du–Singh (1.1).
- ā_k(n) = M̄e − M̄o and b̄_k(n) = P̄e − P̄o.

**Theorem 3 (generating functions; proved).**

1. Σ ā_k qⁿ = 1 + Σ_{L≥1} ∏_{j<L} F̄(q^j) · (F̄(q^L) + 1), with F̄(x) = (4xᵏ − 1 − x)/(1 − x). The proof
   is the same as for Theorem 1. A size j with total multiplicity m ≥ 1 has 2 overline choices.
2. Σ b̄_k qⁿ = ∏_j (1 + w q^j)/(1 − z_j q^j), with w = (−1)^{k+1}, z_j = −1 for j ∈ S_k and z_j = +1
   otherwise. Simplified:
   - **k odd:** B̄_k = ∏_{even j<k} (1+q^j)/(1−q^j) · ∏_{odd j≥k} (1+q^j)/(1−q^j);
   - **k even:** B̄_k(−q) = ∏_{even j<k} (1−q^j)/(1+q^j) · ∏_{odd j>k} (1+q^j)/(1−q^j).

For k = 1 these are (−3q;q)_∞/(−q;q)_∞ (Bhoria–Eyyunni–Santra) and (−q;q²)_∞/(q;q²)_∞ (Du–Singh
Theorem 1.6). Checks are in `check_over_small.py` and `verify_over_small.txt`: brute force over all
overpartitions of n ≤ 22 for k ≤ 4, and the k = 1 products through q²⁰⁰.

**Corollary (proved).**

- **Odd k ≥ 3:** every factor (1+x)/(1−x) has positive coefficients. So **P̄e(k,n) > P̄o(k,n) for
  every n ≥ 1, except odd n < k**, where the two are equal. Those are exactly the n that cannot be
  written with parts 2, 4, …, k−1 and odd parts ≥ k.
- **k = 2:** B̄₂(−q) = ∏_{odd j≥3} (1+q^j)/(1−q^j). So (−1)ⁿ b̄₂(n) > 0 for every n except 1, 2
  and 4, where it is 0.

**Even k ≥ 4 (computed, not proved):** (−1)ⁿ b̄_k(n) > 0 for 23 ≤ n ≤ 16000 (k = 4) and
36 ≤ n ≤ 16000 (k = 6).

**Exact data to n = 16000** (`compute_over.py`, `verify_over_N16000.json`):

- k = 1 reproduces Du–Singh Theorem 1.7: P̄e > M̄e > M̄o > P̄o for n > 27.
- For k = 2, …, 6, |b̄| > |ā| for every n beyond 87, 11, 271, 9 and 481 respectively. So P̄e and P̄o
  are the extreme classes, with the parity pattern above.
- **The middle pair never settles.** For every k = 2, …, 6 the sign of ā_k(n) is still changing near
  n = 16000.
  - In [14000, 16000], ā_k(n) > 0 for about half the n of each parity: 512/489, 498/497, 493/494 and
    545/547 (even/odd) for k = 2, …, 5.
  - The sign blocks are short, about 0.7–1.3 in √n. That points to complex dominant singularities
    of Ā_k near q = 1, unlike the slow, parity-locked oscillation of the ordinary k = 5, 7 cases.
  - Conjecture: for overpartitions and every k ≥ 2, M̄e − M̄o changes sign infinitely often. The
    four classes then have no eventual order, though P̄e and P̄o are eventually extreme.

## Files

- `compute.py`: exact a_k(n), b_k(n), and the ordering summary.
- `verify_N20000.json`: its output for N = 20000 and k = 2..8.
- `check_small.py`, `verify_small.txt`: brute force, the T_k identity, and the injection.
- `p_side.py`, `verify_p_side.txt`: the finite part of Theorem 2.
- `heuristics.py`, `heuristics_output.txt`: exponents and the root-of-unity scan.
- `oscillation_k5_k7.txt`: the sign-flip positions for k = 5 and 7.
- `explore.py`: the first brute-force look (n ≤ 40).
- `compute_over.py`, `verify_over_N16000.json`, `check_over_small.py`, `verify_over_small.txt`:
  the overpartition case.
