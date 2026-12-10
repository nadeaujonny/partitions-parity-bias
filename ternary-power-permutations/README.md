# Felke's ternary power permutation and the family (3ⁿ−1)/2 + 3ᵏ + 1

**Context.** For odd n, Felke (*Cryptography and Communications* 12 (2020), 841–857) showed that

x^{d_F}, d_F = (3ⁿ−1)/2 + 3^{(n+1)/2} + 1,

is a permutation of GF(3ⁿ) with differential uniformity 3 or 4. He conjectured the value is 4, reducing the question to the non-vanishing of a character sum. That paper reports no computations for p = 3.

The December 2026 paper *A Family of Differentially 4-Uniform Ternary Power Permutations* (arXiv:2612.14685) proves the full differential spectrum of x^{(3ⁿ+7)/2}. In its concluding remarks it asks:

- whether its method also gives the spectrum of Felke's exponent;
- more generally, what happens for the exponents (3ⁿ−1)/2 + 3ᵏ + 1 with other k.

Write d_k = (3ⁿ−1)/2 + 3ᵏ + 1. Then d_1 = (3ⁿ+7)/2 is the paper's exponent, d_0 = (3ⁿ+3)/2 is a known 4-uniform family, and d_{(n+1)/2} is Felke's.

## What was found

All of this is computed exactly for every odd n ≤ 17 and every 0 ≤ k < n. For n = 17, k = 8 and k = 10…16 come from k ↔ n−k equivalence rather than a separate run.

**Computational result 1: Felke's conjecture holds for 5 ≤ n ≤ 17.** In this range x^{d_F} is differentially 4-uniform (n = 3 gives 3).

**Conjecture A, observed for every odd n from 5 to 17.** Felke's exponent has *exactly* the same differential spectrum as x^{(3ⁿ+7)/2}:

- ω₀ = (3ⁿ⁺² + 2Γ + 1)/16
- ω₁ = 0
- ω₂ = (3ⁿ⁺¹ − 2Γ − 5)/8
- ω₃ = 1
- ω₄ = (3ⁿ + 2Γ − 7)/16

Here Γ = Γ₃,ₙ = −(−1+√−2)ⁿ − (−1−√−2)ⁿ. This is the paper's Theorem for d_1, and the computed d_1 spectra match it for every n tested, which serves as a check on the code.

This is not explained by equivalence. For n ≥ 5, d_F and d_1 are not cyclotomic equivalent: the paper proves this (Prop. on CCZ classes), and we confirmed it by direct computation for n ≤ 17. Two CCZ-inequivalent power permutations nevertheless share the same spectrum.

If Conjecture A holds for all n, it gives Felke's spectrum in closed form. It also proves his conjecture, because Hasse's bound |Γ| ≤ 2·3^{n/2} makes ω₄ > 0 for n ≥ 5.

**Conjecture B (classification of the family), observed for all odd n ≤ 17.** For odd n ≥ 5:

- x^{d_k} is differentially 4-uniform exactly when k ∈ {0, 1, (n−1)/2, (n+1)/2, n−1};
- for every other k it is differentially 6-uniform;
- in all cases ω₁ = 0 and ω₃ = 1.

Equivalently, apart from k = 0, the 4-uniform exponents are those with k ≡ ±1 or 2k ≡ ±1 (mod n).

The only cyclotomic equivalences inside the family are k ↔ n − k, because 3^{n−k}·d_k ≡ d_{n−k} (mod 3ⁿ−1). So the 4-uniform set consists of three classes: {0}, {1, n−1} and {(n−1)/2, (n+1)/2}. The last two share one spectrum. The 6-uniform classes all have different spectra from each other (`spectra_*.txt`).

**Elementary facts, proved here. These are short arguments and may well be known.** For odd n and every k:

1. **x^{d_k} is a permutation.** d_k is odd, and d_k ≡ 3ᵏ + 1 (mod (3ⁿ−1)/2). Since gcd(3ᵏ+1, 3ⁿ−1) = 2 when n/gcd(n,k) is odd, d_k is coprime to (3ⁿ−1)/2, which is odd. So gcd(d_k, 3ⁿ−1) = 1.
2. **The differential uniformity is at most 6.** Write x^{d_k} = χ(x)·x^{3ᵏ+1}, where χ is the quadratic character, and fix b. Split the solutions x ∉ {0, −1} of (x+1)^{d_k} − x^{d_k} = b by the signs (χ(x), χ(x+1)):
   - **Equal signs ε:** the equation becomes x^{3ᵏ} + x = εb − 1. The map x ↦ x^{3ᵏ} + x is injective, because x^{3ᵏ−1} = −1 has no solution when n is odd ((3ⁿ−1)/(3^g−1) is odd, g = gcd(n,k)). So each ε gives at most one solution.
   - **Opposite signs (χ(x+1) = ε = −χ(x)):** the equation becomes (x−1)^{3ᵏ+1} = −1 − εb. Since gcd(3ᵏ+1, 3ⁿ−1) = 2, each ε gives at most two solutions.
   - x = 0 and x = −1 both give b = 1, and δ(1,1) = 3 is in the data.

   Altogether δ(1,b) ≤ 1 + 1 + 2 + 2 = 6. Conjecture B says the bound 6 is reached exactly when k is not one of the five special values.

## Structure: what Conjecture A reduces to

The proof of fact 2 gives more than a bound. Fix b ≠ 1 and split the solutions x ∉ {0, −1} by the signs (χ(x), χ(x+1)).

**The pairing.** The involution x ↦ −1−x fixes the value b and swaps the two equal-sign classes (+,+) and (−,−). So

δ(1,b) = 2·S(b) + M₊(b) + M₋(b), with S(b) ∈ {0,1} and M±(b) ∈ {0,2}.

**What depends on k.**

- Let B_S, B₊ and B₋ be the sets of b where S, M₊ and M₋ are nonzero. Their sizes do not depend on k: each counts x with prescribed quadratic characters, pushed through a bijection or a 2-to-1 map that does not change the count.
- So the whole spectrum is determined by the overlaps |B_S ∩ B₊|, |B_S ∩ B₋|, |B₊ ∩ B₋| and the triple overlap (`overlap.c`, data in `overlaps.txt`, n ≤ 13).

**What the data show.**

- For the 4-uniform exponents (k = 1, (n±1)/2, n−1), **B₊ ∩ B₋ = ∅**, which is exactly what keeps them 4-uniform. For every other k ≥ 2, both B₊ ∩ B₋ and the triple overlap are nonempty.
- For k = 0 the pattern is reversed: B_S meets neither B₊ nor B₋.
- For k = 1 and Felke's k = (n+1)/2, the individual overlaps |B_S ∩ B₊| and |B_S ∩ B₋| **differ**, but their **sums agree**. At n = 9: 594 + 612 = 630 + 576 = 1206 = ω₄. So Conjecture A is equivalent to the single counting identity

  |B_S ∩ (B₊ ∪ B₋)| for k = 1  =  |B_S ∩ (B₊ ∪ B₋)| for k = (n+1)/2,

  together with Felke's theorem that his exponent is at most 4-uniform. The identity does not hold term by term, so it is not a direct bijection between the two cases. Each side is a point count on a curve built from x^{3ᵏ} + x and y^{3ᵏ+1}, which is where a character-sum proof would have to start.

## Walsh spectra (the paper also asks for these)

`walsh.c` computes the Walsh spectrum W(a, b) = Σ_x ω^{Tr(b x^d − a x)} exactly, with ω = e^{2πi/3}.

- It works in Z[ω] and uses a ternary Hadamard transform. For a power permutation, the row b = 1 gives every row, via the substitution x → c x with b c^d = 1.
- Every table satisfies Parseval (Σ|W|² = 3²ⁿ).
- `walsh_spectra.txt` lists the full multisets of |W(a,1)|² for x^{(3ⁿ+7)/2} and for Felke's exponent, odd n = 3…13.

Findings:

- **The Walsh spectrum of x^{(3ⁿ+7)/2} is not few-valued.** The number of distinct |W| values grows with n: 4, 6, 14, 15, 47, 48 for n = 3…13. So a closed form like the one for the differential spectrum seems unlikely. max|W|² / 3ⁿ for n = 5…13 is 8.33, 6.26, 7.26, 9.88, 9.09.
- **Felke's exponent has a different Walsh spectrum from x^{(3ⁿ+7)/2} for every n from 7 to 13.** They agree at n = 5. The extended Walsh spectrum is a CCZ invariant, so this independently confirms that the two maps are inequivalent. The exact match of their *differential* spectra (Conjecture A) is therefore not explained by a hidden equivalence.

## Method and checks

`dspec.c` computes the full row δ(1,·) of x^d over GF(3ⁿ) for each requested k, using Zech logarithms over a primitive polynomial (`prim.txt`, found and certified by `prim.py`: x has order 3ⁿ−1). For a power map, the row a = 1 gives the whole spectrum. n = 17 takes about 70 s per exponent.
- A class-by-class recount (`brute.py`-style field arithmetic) for n = 5, 7 and every k confirms the per-sign-class maxima 1, 2, 2, 1 used in fact 2. The gcd facts used in facts 1–2 were checked for all odd n < 40.

Checks:
- `brute.py` is an independent implementation (plain polynomial arithmetic, direct exponentiation, no logarithms). It agrees with `dspec.c` for n = 3, 5 (all k) and n = 7 (k = 1, 2, 4).
- The d_1 spectra match the paper's closed form above for every n from 3 to 17.
- The cyclotomic-equivalence classes were computed directly.

Data: `spectra_n3_7.txt`, `spectra_n9_13.txt`, `spectra_n15.txt`, `spectra_n17.txt`.

## Credit and how this was done

Felke's conjecture and the question about other k are from the papers above. The computations, the two conjectures as stated here, the elementary proofs and this write-up were done with Claude (Anthropic's AI model) at Jonny Nadeau's request. Jonny has not independently re-run the code. Conjectures A and B are supported by computation only.
