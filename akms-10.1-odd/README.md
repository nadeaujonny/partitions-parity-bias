# Work in progress: toward a combinatorial proof of AKMS Conjecture 10.1 (odd case)

**Status (2026-12-09, 12:00 PT): DONE.** The injection below is complete. It is written up as Theorem 1.6 and Section 8 of the note `parity-bias.tex`. `check_all.py` checks the combined injection, and the partitions exhibited for strictness, for every odd 17 ≤ n ≤ 121; the log is `verify_all.txt`. The sections below record how the proof was found. Where an earlier section says "open", the later sections supersede it. Rule 1c of `general.py` is rule (R3) in the note.

## The statement

Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934), Conjecture 10.1, second sentence: in Convention (A), q<sup>ou</sup><sub>ed</sub>(n) > q<sup>eu</sup><sub>od</sub>(n) for every odd n > 15.

- Convention (A) excludes partitions into odd parts from Q<sup>ou</sup><sub>ed</sub>.
- A generating-function proof has been announced elsewhere (the-omega-institute/trureturing#38035).
- AKMS (Remark 8.1) say they could not find a combinatorial proof. That is what we are after.

## Reduction to an injection Bad → Spare

AKMS prove the Convention (BW) version with an injection ϕ: Q<sup>eu</sup><sub>od</sub>(n) → Q<sup>ou</sup><sub>ed</sub>(n) (their Section 8). `akms.py` implements ϕ and checks that it is injective. Its image consists of odd parts only exactly for the partitions in

**Bad** = {(n)} ∪ {λ with an even number ℓ ≥ 2 of even parts, all above a single odd part}.

So the conjecture is equivalent to an injection from Bad into

**Spare** = Q<sup>ou,(A)</sup><sub>ed</sub>(n) ∖ ϕ(Q<sup>eu</sup><sub>od</sub>(n)).

Margins |Spare| − |Bad| for odd n = 13, 15, …, 45:

1, −1, 2, 1, 3, 2, 6, 5, 12, 11, 20, 22, 35, 37, 59, 66, 93.

**Generating function.** Σ<sub>n</sub> |Bad(n)| q<sup>n</sup> = Σ<sub>ℓ even ≥ 0</sub> q<sup>4ℓ+3</sup> / (q²;q²)<sub>ℓ+1</sub>.

## Classification of Spare (by inverting ϕ)

Write s and t for the numbers of odd and even parts, u<sub>1</sub> ≥ … ≥ u<sub>s</sub> for the odd parts and v<sub>1</sub> > … > v<sub>t</sub> for the even parts. Spare is the union of:

- **F1:** s = t, and u<sub>s</sub> = v<sub>1</sub> + 1.
- **F2:** s = 1, t even, and u ≤ v<sub>1</sub> + t + 1.
- **F3:** s > t, t odd, and u<sub>s−c</sub> = u<sub>s−c+1</sub>, where c = (s−t)/2. This is the largest family.
- **F4:** s < t, t odd, and v<sub>c</sub> = v<sub>c+1</sub> + 2, where c = (t−s)/2.
- The non-images of ϕ's case (c), which have t even and s ≥ 3.

`spare.py` checks this classification for n ≤ 45.

## Pieces that work so far

**(n) goes into F1 or F2:**

- n ≡ 1 (mod 4): (n) ↦ ((n+1)/2, (n−1)/2);
- n ≡ 3 (mod 4): (n) ↦ ((n−1)/2, (n−3)/2, 2).

**Partial rule for two even parts.** (e<sub>1</sub>, e<sub>2</sub>, o) ↦ (e<sub>1</sub>+1, e<sub>2</sub>, o−1) lands in F2 when e<sub>1</sub> − e<sub>2</sub> ∈ {0, 2}. It collides with the image of (n) when o = 3 and e<sub>1</sub> = e<sub>2</sub>.

**Counting gap.** The two-even-part class needs more than F3 with (s,t) = (3,1) and F2 can give. Its generating function exceeds that of F3(3,1) by q<sup>15</sup> / ((1−q²)(1−q⁶)(1−q⁸)).

## Equivalent form in the note's model

`odd_model.py` uses the model of Section 2 of the note. There n = 2m+1, Q<sup>ou,(A)</sup><sub>ed</sub> ↔ S′(m) and Q<sup>eu</sup><sub>od</sub> ↔ T′(m). It gives

|S′| − |T′| = Σ<sub>j</sub> (P<sub>j</sub> − N1<sub>j</sub> − N2<sub>j</sub>).

For a partition μ, let τ be the length of the strict tail and h = ℓ(μ) − τ. Level j counts partitions of size m − j:

- **P<sub>j</sub>:** μ not strict, h ≤ 2j+1, τ ≤ 2j+1, and h + τ ≥ 2j+2;
- **N1<sub>j</sub>:** μ not strict, h ≥ 2j+2 and τ ≥ 2j+2;
- **N2<sub>j</sub>:** μ strict with 2j+1 parts.

## Finding: the difference splits by number of parts, in pairs (2i+1, 2i+2)

Group the classes P_j, N1_j and N2_j by the number of parts ℓ of μ, summing over the levels j. The contribution of each length is negative for odd ℓ and positive for even ℓ.

`pairgf.py` uses the closed form G(h,τ) = q^(T_τ + hτ)(1 − q^h)/(q)_(h+τ), which agrees with brute force. It shows that for every i ≥ 1, the combined contribution of the lengths 2i+1 and 2i+2 has nonnegative coefficients. This was checked for m ≤ 160 and ℓ ≤ 18.

The lengths 1 and 2 contribute exactly −1 for odd m, coming from (m) against (m/2, m/2).

The pair (3,4) is explicit (`pairsym.py`):

  q^5 / ((1−q)^2 (1+q^2)(1+q+q^2)) = q^5(1+q) / ((1−q^3)(1−q^4)).

Its coefficient vanishes at m = 7, which is exactly why the inequality fails at n = 15. In this pair the negative classes are:

- the strict 3-part partitions of m−1;
- the partitions (a, b, b, c) of m with a ≥ b > c.

The positive class is the non-strict 4-part partitions of m−1.

So a combinatorial proof would follow from two things: an injection for each pair (number of parts changes by at most one), and a surplus of 1 to cover the partition (m). For i ≥ 2, the non-strict partitions with exactly 2i+2 parts do not suffice alone (`qcheck.py`). The other positive classes P_j at lengths 2i+1 and 2i+2 are needed as well.

## Explicit injection for Bad elements with at most 3 parts (`pair1.py`)

Here Bad₂ consists of the partitions (e₁, e₂, o) with e₁ ≥ e₂ > o and o odd. Put y = (e₂ − o − 1)/2 and x = (e₁ − e₂)/2. The map ψ is as follows.

- **(n) with n ≡ 1 (mod 4):** ψ(n) = ((n+1)/2, (n−1)/2). This lies in F1.
- **(n) with n ≡ 3 (mod 8):** ψ(n) = ((n−1)/2, (n−3)/2, 2).
- **(n) with n ≡ 7 (mod 8) and n ≥ 23:** ψ(n) = ((n−5)/2, (n−7)/2, 6).
- **(e₁, e₂, o) with y even:** let w = (e₂ + o − 1)/2 and v = y + 2. Then ψ = (w + 2x, w, w, v), which lies in F3 with (s, t) = (3, 1).
- **(e₁, e₂, o) with y odd and x ≥ 2:** ψ = (y + o + 2x − 1; y + o + 2, y + o, y + 1), which lies in F4 with (s, t) = (1, 3).
- **(e₁, e₂, o) with y odd and x ≤ 1:** ψ = (e₁ + 1, e₂, o − 1), which lies in F2 with (s, t) = (1, 2).

The images of (n) use the F2 elements with an even "b′" parameter. The third type of (e₁, e₂, o) uses those with an odd one, so the two never collide.

These rules came from the generating functions: Bad₂ = q¹¹/((1−q²)(1−q⁴)(1−q⁶)). The y even part equals F3(3,1) exactly, and the y odd, x ≥ 2 part equals F4(1,3) exactly.

**Checked:** ψ maps into Spare injectively for every odd n ≤ 91, except at n = 15, where the conjecture fails. The log is `verify_pair1.txt`.

**Still open:** Bad_ℓ for ℓ ≥ 4 (ℓ even parts above one odd part), into Spare of length ℓ+1 or ℓ+2. Its generating function satisfies Bad₄ = q²(1+q⁶)·F3(5,1). Spare of length 5 or 6 consists mostly of F3(5,1) and the case-(c) family (3,2), whose non-image condition is u₂ = u₃ or u₃ = v₁ + 1. The peeling idea (apply ψ to (e_{ℓ−1}, e_ℓ, o) and convert the top evens to odd parts) puts the repeated odd part at the wrong position for F3 when ℓ ≥ 4.

## General ℓ = 2c ≥ 4: conjugate-partition model and partial injection (`general.py`)

**The model.** Write o = 2d + 1 and e_i = o + 1 + 2x_i for a Bad element (e₁, …, e_ℓ; o). Then

  π = (x₁ + d − 1, …, x_ℓ + d − 1, d − 1)

is a partition with at most ℓ + 1 entries, and n = 4ℓ + 3 + 2|π|. Let σ be the conjugate of π. So σ is any partition with parts ≤ 2c + 1.

**Every Spare family of length ℓ + 2 is a shifted copy of one set.** Every mixed partition with s odd and t even parts (evens distinct and below the odds) corresponds to a partition ρ with s + t entries, as follows:

- odd parts u_i = v₁ + 1 + 2(ρ_i − ρ_{s+1});
- even parts v_j = 2(t − j + 1) + 2ρ_{s+j}.

At length ℓ + 2, each of the families F3 (s > t), F1 (s = t) and F4 (s < t) is exactly the condition ρ_{c+1} = ρ_{c+2}. In conjugate form, ρ′ has parts ≤ 2c + 2 and no part c + 1. Call this set Y; its generating function is (1 − Q^{c+1})/(Q)_{2c+2}, where Q = q².

So the Spare elements of length ℓ + 2 are the copies Q^{δ_r}·Y for r = 0, …, c, one for each t = 2r + 1. The shifts are

  δ_r = −2r² + 2r + 4rc − c + 1.

On the other side, Bad_ℓ = (1 − Q^{2c+2})/(Q)_{2c+2} = Y·(1 + Q^{c+1}).

**Rules.** First turn σ into a pair (τ, f): replace each pair of parts c + 1 in σ by one part 2c + 2. If one part c + 1 is left over, set f = 1 and drop it; otherwise f = 0. Then τ ∈ Y, and |τ| = |σ| − f(c+1).

- **Rule 0 (f = 0):** τ ∪ {c − 1} goes to copy r = 0, which is F3(ℓ+1, 1).
- **Rule 1a (f = 1, τ has a part 2c):** τ minus one part 2c goes to copy r = 1.
- **Rule 1b (f = 1, τ has no part 2c and no part c − 1):** τ ∪ {2c} goes to copy r = 0.
- **Rule 1c (f = 1, τ has no part 2c but has a part c − 1):** OPEN. This is about 20% of Bad_ℓ.

Rules 0, 1a and 1b map into Spare injectively for ℓ = 4 (n ≤ 61), ℓ = 6 (n ≤ 63) and ℓ = 8 (n ≤ 61).

**Room left for rule 1c:**

- the copies r ≥ 2;
- the free part of copy 0: no part c − 1, and m_{2c} ≠ 1;
- the length-(ℓ+1) families. Their shifts are δ = −2r² + 4rc + 2r − 3c − 1 for t = 2r, and their conditions in conjugate form are "no part c", "no part s", "no part c + 1", "no part s − 1", or, for s = 1, m₁ ≤ t/2.

## Self-audit (2026-12-09, 11:50 PT; not an independent review)

- **Claim:** for every odd n ≥ 17, q^{ou,(A)}_{ed}(n) > q^{eu}_{od}(n), where q^{ou,(A)}_{ed} counts the partitions in Q^{ou}_{ed}(n) with at least one even part.
- **External input:** the map φ of AKMS §8 is an injection Q^eu_od(n) → Q^ou_ed(n) (Convention BW). The proof also uses two facts about it: the case (a), (b) or (c) is determined by (s, t), and in case (c) the kept odd part o₁ is the smallest odd part of the image. All three were read in AKMS §8. Our description of φ in the note was compared with that text.
- **Internal steps, each checked separately:**
  - Lemma 8.1 (all-odd images exactly on B(n)), by enumeration within check_all.py.
  - Lemma 8.2 (non-image conditions), checked directly against the image of φ for every odd n ≤ 61: 5,657 partitions meeting a condition, no violations.
  - Size bookkeeping in each rule.
  - Recovery of λ within each rule, with images of different rules disjoint.
  - Strictness witnesses (parities and inequalities checked by hand).
- **Implementation vs text:** Ψ was re-implemented directly from the LaTeX text, without reusing `general.py` or `pair1.py`. It agrees with the repo implementation on all 12,996 B(n) elements for odd 17 ≤ n ≤ 75.
- **Exhaustive check:** the combined injection, on every element, for odd 17 ≤ n ≤ 121.
- **Verdict:** proved as written, given the AKMS input. An independent review by someone else has not been done.

Work done with Claude (Anthropic), 2026-12-09.
