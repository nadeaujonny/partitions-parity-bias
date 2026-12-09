# Work in progress: toward a combinatorial proof of AKMS Conjecture 10.1 (odd case)

**Status: open.** This folder records a reduction and the scripts behind it. It is not a proof.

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

Work done with Claude (Anthropic), 2026-12-09.
