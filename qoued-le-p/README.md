# Two numerical observations of AKMS Remark 10.2 (work in progress, parked)

AKMS (arXiv:2611.38934, Remark 10.2) observe for even n ≤ 400:

1. q^{ou,(BW)}_{ed}(2m) ≤ p(m) for m ≥ 4.
2. In Convention (A) there is no parity bias: q^{ou,(A)}_{ed}(n) > q^{eu,(A)}_{od}(n) for every even n.

**Both were already proved on 2026-12-03 in FlareZ123/sniper** (`problems/nonunitary-partition-parity-bias/`: `even-bw-marker-injection-agent49.md` proves (1) by marker injections with a finite repair; `short-all-order-review-agent7.md` §3 proves (2)). Our first search of GitHub issues missed them, because sniper keeps results as files, not issues. These notes are kept only as a record; nothing here is new. An injective proof of (1) would also give a one-line proof of Theorem 1.1 of our note, since q^{eu}_{od}(2m) ≥ p(m)+1.

## Status

- (1) holds for m ≤ 100, with equality only at m = 1, 3. The ratio q^{ou}_{ed}(2m)/p(m) decreases, from 0.57 at m = 30 to 0.36 at m = 100.
- (2) holds for all even n ≤ 4000. Write d = p(m) − p(m−1).
  - q^{ou,(A)}_{ed}(2m)/d grows slowly: 1.9 at n = 200, 2.8 at n = 4000.
  - q^{eu,(A)}_{od}(2m)/d decreases: 0.33 at n = 200, 0.06 at n = 4000.

## Conjugate model (`conj.py`)

Conjugating λ ∈ Q^{ou,(BW)}_{ed}(2m) gives the following bijection.

- The source is the set of pairs (ρ, r) with r ≥ 0 and ρ ⊢ m − r such that:
  - r = 0: the parts of ρ form a complete set {1, …, max ρ} (conjugates of strict partitions);
  - r ≥ 1: max ρ ≥ 2r, and every value in (2r, max ρ] is a part of ρ.
- Equivalently, g(ρ) ≤ 2r ≤ max ρ, where g(ρ) is the largest value in [1, max ρ] missing from ρ (g = 0 if there is none).
- Convention (A) removes exactly the pairs with max ρ = 2r.

Checked against the direct count for m ≤ 15.

## Attempts at an injection for (1)

Tried in `cand.py`, `pairs.py`, `blocks.py`, `exp3.py`, `maxadd.py`, `test2.py`.

- In the conjugate model, "add r to the largest part" is injective on the pairs with r ≥ 1 for m ≤ 12. The first collision is at m = 13: ((5,4,3),1) and ((4,4,3),2) both give (6,4,3).
  - With M = max ρ, the cases are A (M = 2r, image's largest part L = 3r), B (M = 2r+1, L = 3r+1) and C (M ≥ 2r+2).
  - In case C, L − ν₂ ∈ {r, r+1}.
  - The A–C and B–C conflicts happen only when the maximum is repeated, with r′ = r − 1. C–C conflicts also occur, for example at m = 26: (8,6,5,4,3).
- "Add r to a part equal to 2r or 2r+1" is injective on r ≥ 1 for m ≤ 25. The first collision is at m = 26.
- Per-gap and per-tail generating-function matchings fail: coefficientwise, q^r/(q)_{2r} is not ≤ 1/(q)_{2r−1}.

So any injection has to trade between gap classes.

## Plan for (2) (effective, in the style of Theorem 1.2)

- Upper bound: the last three parts of κ strictly decrease, and for t ≥ 2 the last four do. This gives
  q^{eu,(A)}_{od}(2m) ≤ Σ_{s=0}^{3} P₃(m−1−s) + ⌊(m−2)/2⌋ + 8(p(m−2) − p(m−4) − p(m−5) + p(m−7)),
  where P₃ counts partitions into parts ≥ 3. This is of order ε²p(m), with ε = π/√(6m), which is small compared with d.
- Lower bound: one even part 2 plus odd parts ≥ 3 gives q^{ou,(A)}_{ed}(2m) ≥ q(2m−2) − q(2m−3), which is of order m^{1/4}·d.
- Checked for n ≤ 4000: the upper bound is valid, and the lower bound exceeds it for every even n ≥ 1612. The ratios to d are 2.47 and 1.82 at n = 1000, and 1.40 and 2.59 at n = 4000.
- What is missing is an effective comparison of q-values (distinct partitions) with p-values for n > 4000, or a lower bound written purely in p-values.

## Note on (2): the identity map

In the μ/κ models, sending (κ, t) ↦ (μ, r) = (κ, t) maps most of Q^{eu,(A)}_{od}(2m) into Q^{ou,(A)}_{ed}(2m). It fails in two cases:

- (a) κ is strict with exactly 2t parts. These can go to strict μ by adding t to the largest part.
- (b) κ repeats a part beyond position 2t. The counts are 0, 1, 12 and 73 at m = 10, 16, 22, 28, against 4, 24, 95 and 293 elements where the identity works (`idmap.py`).

Case (b) still needs a destination outside the identity's image.
