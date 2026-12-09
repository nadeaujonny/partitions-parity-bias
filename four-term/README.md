# An injective proof of p(M) + p(M−6) ≤ p(M−1) + p(M−3), M ≥ 13

This inequality is Lemma 5.3 of the note `parity-bias.tex`. It is the one step in the proof of
p<sup>od</sup><sub>eu</sub>(n) < p<sup>ou</sup><sub>ed</sub>(n) (Theorem 1.3, inequality (1.2) of Fan–Xia,
arXiv:2511.22808) that the note proved analytically, from the log-concavity of p(n). The
injection below replaces that step. **With it, the proof of Theorem 1.3 consists entirely of explicit
bijections and injections, apart from a finite computation for even n ≤ 28.** The note now gives the
map as Remark 5.4.

## Reformulation

- Partitions of M with no part 1 are counted by p(M) − p(M−1).
- Partitions of N with no part 3 are counted by p(N) − p(N−3).

So the inequality says |A(M)| ≤ |B(M−3)|, where A(M) is the set of partitions of M with no part 1 and
B(N) is the set of partitions of N with no part 3.

## The map Φ : A(M) → B(M−3), M ≥ 13

**Notation for λ.** c and e are the multiplicities of 3 and 2 in λ, β is the set of parts ≥ 4, and
L = max β.

**Notation for the output.** Φ(λ) = γ ∪ 2<sup>f</sup> ∪ 1<sup>g</sup>, where γ is the set of parts ≥ 4.

| rule | when | γ | f | g |
|---|---|---|---|---|
| 1 | c ≥ 1 | β | e | 3c − 3 |
| 2 | c = 0, e ≥ 2 | β | e − 2 | 1 |
| 3a | c = 0, e ≤ 1, L ≥ 5, 3 ∤ L | β minus L | e | L − 3 |
| 3b | c = 0, e ≤ 1, L ≥ 9, 3 ∣ L | β minus L | e + 2 | L − 7 |
| 3c | c = 0, e ≤ 1, L = 6, 5 ∈ β | β minus 5 | e | 2 |
| 3d | parts in {2,4,6}, e ≤ 1, m<sub>4</sub> ≥ 4 − e | β minus 4<sup>4−e</sup> | 3 − e | 7 |
| 3e | parts in {2,4,6}, e ≤ 1, m<sub>4</sub> ≤ 3 − e, m<sub>6</sub> ≥ 3 | β minus 6<sup>3</sup> | 4 + e | 7 |
| 3f | the 9 remaining λ (14 ≤ M ≤ 24) | (M − 5 − 2e) | e | 2 |

**Injectivity.** The rule can be read off from Φ(λ):

- 3 ∣ g: rule 1.
- g = 1: rule 2.
- Otherwise g ≥ 2 and 3 ∤ g, and:
  - 3a: f ≤ 1 and max γ ≤ g + 3;
  - 3c: f ≤ 1, g = 2 and max γ = 6;
  - 3f: f ≤ 1, g = 2 and max γ ≥ 7;
  - 3b: f ∈ {2,3} and g ≡ 2 (mod 3);
  - 3d: f ∈ {2,3} and g = 7;
  - 3e: f ∈ {4,5} and g = 7.

Within each rule, λ is recovered from (γ, f, g) and M. The idea is that rules 1–2 work inside a fixed
β, which leaves the targets with g ≥ 2 and 3 ∤ g unused. Those absorb the partitions made only of
parts ≥ 4 plus at most one 2.

## Files

- `inj_L1.py` checks that Φ maps A(M) into B(M−3) injectively for every 13 ≤ M ≤ 60 (966,390
  partitions). It also prints how often each rule is used and lists the nine rule-3f cases.
- `verify_L1.txt` is the output of `python3 inj_L1.py 60`.

## Still open

The companion inequality p(M) + p(M−6) ≤ p(M−1) + p(M−4) for M ≥ 52 (Lemma 6.3, used for
Theorem 1.4) is the same as an injection from {partitions of M with no part 1} into {partitions of
M−4 with no part 2}. That injection is not done here. The inequality fails for every M ≤ 51,
so the slack is much tighter.

Work done with Claude (Anthropic), 2026-12-09.
