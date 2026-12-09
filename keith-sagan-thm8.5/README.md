# Toward a bijective proof of Keith–Sagan Theorem 8.5 (work in progress)

Status 2026-12-09: **partial results (reduction; k ≤ 2; m ≤ 2 for every k; an obstruction for k ≥ 3). The full bijection is still open.** Everything below is checked by `check_thm85.py` (log: `verify_thm85.txt`).

## The problem

Keith and Sagan (arXiv:2607.03293, §8) ask for a bijective proof of their Theorem 8.5, which is Theorem 1.3 of Hemmer, Straub and Westrem (HSW, arXiv:2510.00301). HSW ask for one too. Write n = 2k + m. The sum of f^λ over λ = (λ1, k, λ3) ⊢ n with λ3 ≡ k (mod 2) equals

    A = f^(k,k,1^m) + f^(k+1,k+1,1^(m-2)),

and the other parity class sums to B = f^(k+1,k,1^(m-1)). The two roles swap when k > ⌈n/3⌉ and k ≢ n.

Known so far: Amaral, Gil and Weiner (arXiv:2609.27096) give a bijection whose closing remark settles the case k ≡ n of the first identity (equal-parity tableaux with λ2 = k correspond to Riordan paths with k or k + 1 down-steps). We found no bijective proof of the remaining cases.

## Results

**1. Case-free statement.** Since λ3 ≤ min(k, m), the theorem reads: the λ3 ≡ min(k, m) (mod 2) class sums to A and the other class to B, with no case split. At k = m + 1, the one place where this differs from HSW's wording, A = B by HSW Prop. 2.4. Checked with the hook-length formula for n ≤ 40 here, and n ≤ 60 separately.

**2. Third row as a prefix statistic.** Let KS be the Keith–Sagan map from Motzkin paths to standard Young tableaux with at most 3 rows. Write the up-steps' labels in row 1 and the down-steps' labels in row 2, then row-insert the labels of the flat (H) steps in increasing order. For a path w with k U-steps and m H-steps,

    shape KS(w) = (m + μ, k, k − μ),   μ(w) = max over prefixes of (#U − #H).

*Proof.* KS(w) is the insertion tableau of the word D-labels · U-labels · H-labels. By Schensted's theorem, λ1 is its longest increasing subsequence. Each block is increasing, so λ1 = max over p ≤ q of #D[1..p] + #U(p..q] + #H(q..n]. Here #D[1..p] + #U(p..q] = #U[1..q] − height(p), and heights are ≥ 0, so p = 0 is optimal. That gives λ1 = max_q (#U[1..q] + m − #H[1..q]) = m + μ. Keith–Sagan show λ2 = k. ∎

So Theorem 8.5 says: among Motzkin paths of length n with k up-steps, A of them have μ ≡ max(0, k − m) (mod 2).

**3. Reverse insertion and path tails.** Let KS′ be the same map with the H labels inserted in decreasing order. KS′(w) has one of the three shapes of the theorem, decided by the tail of w (the steps after its last U):

- (k, k, 1^m) if the tail has no H;
- (k+1, k+1, 1^(m−2)) if the tail has at least two H's and w ends with H;
- (k+1, k, 1^(m−1)) otherwise.

*Proof sketch.* By Greene's theorem, as in 2: an increasing subsequence uses at most one H label. λ1 = k + 1 exactly when some H follows the last U. λ1 + λ2 = 2k + 2 needs two disjoint increasing subsequences that together use every U and D label and two H labels; that forces one H after the last D and another after the last U. KS′ is injective: its recording tableau depends only on the final shape. By the Pieri rule for vertical strips, Σ f over the three shapes equals C(n, 2k)·C_k, the number of Motzkin paths with k up-steps. So KS′ is a bijection.

**4. Reduction.** By 2 and 3, a bijective proof of Theorem 8.5 is the same as a bijection Θ on Motzkin paths with k up-steps that sends

    {μ ≡ max(0, k − m) mod 2}  →  {tail of type A: no H after the last U, or ≥ 2 H's after it and w ends with H}.

Then KS′ ∘ Θ ∘ KS⁻¹ is the bijection Keith and Sagan ask for. Checked: both sets have the same size for every n ≤ 13 and k.

**5. Small k.** Keith and Sagan note that k = 1, 2 are not hard via conjugation of tableaux. In this path model they look like this. Write a path as its Dyck word δ plus its gap vector g = (g0, …, g_2k), where g_i is the number of H's after the i-th U/D step (g0 = before the first).
- k = 1: paths are H^a U H^b D H^c. The μ-class is a ≥ 1, and (a, b, c) ↦ (b, c, a), with the single exception (1, m−1, 0) ↦ (m, 0, 0), is a bijection onto the tail-type-A paths (checked for m ≤ 15).
- k = 2, m ≥ 2: Θ(δ, g) = (δ̄, reverse of g), where δ̄ is the other Dyck word (UUDD ↔ UDUD). *Proof:* here μ = max(0, 1 − g0, 2 − c), with c the number of H's before the second U, so μ is even iff c = 0, or (g0 ≥ 1 and c ≥ 2). For δ = UUDD, c = g0 + g1; for δ = UDUD, c = g0 + g1 + g2. The tail of δ̄ is gaps 3–4 (for UDUD) or 2–4 (for UUDD). After reversal these are exactly the gaps that make up c, and the tail-type-A condition (tail H-sum 0, or last gap ≥ 1 and tail sum ≥ 2) becomes the condition above. Θ is an involution on all paths, so it is a bijection. For m = 0, 1 the two sets are equal. (Checked for m ≤ 12.)

**5b. Few flat steps (any k).** For m = 0, 1 the two sets are equal. For m = 1 both say that the single H comes before the last U. For m = 2 and k ≥ 2: Θ is the identity on the overlap, and on the rest it swaps the last U with the last H. *Proof:* here μ_min = k − 2, and μ = k − 1 exactly when k − 1 U's come before the first H. A short case check gives: the source minus the target is the set of paths whose U/H word is U^k HH and that end in D; the target minus the source is the set of paths whose U/H word is U^(k−1) HH U. Swapping the last U with the second H maps the first set into the second. The U moves right over a stretch where the height is ≥ 1, because at least one D follows the second H, so the result is a Motzkin path. The inverse swaps the first H with the last U. (Checked for k ≤ 8.) For m = 3, the same swap pairs up most of the two difference sets exactly (e.g. U/H words UUHUUHH ↔ UUHUHHU, 70 = 70 at k = 4); the leftovers have equal sizes but need a second rule. This suggests a bijection built from transpositions, a lead for the general case.

**5c. Peeling off flat steps (k ≤ m − 1).** Let L(k,m) be the μ-class and R(k,m) the tail-type-A class.
- Appending H does not change μ, and μ_min = 0 for both m − 1 and m, so w ↦ wH is a bijection L(k,m−1) → L(k,m) ∩ {ends in H}.
- Prepending H changes neither the tail nor the last letter, so w ↦ Hw is a bijection R(k,m−1) → R(k,m) ∩ {starts with H}.

So a bijection Θ for (k, m−1) extends to (k, m) via Θ(wH) = H·Θ(w), and what remains is a bijection

    L(k,m) ∩ {ends in D}  →  R(k,m) ∩ {starts with U}

(the sizes agree automatically). For k = 1, path reversal (read backwards, swap U and D) does this. For k ≥ 2 it covers 65–85% of the paths (checked for n ≤ 15), so the reduced problem is still open.

**5d. A path model for the near-hook shapes.** Read an SYT of shape (a, b, 1^t) as a word: row 1 → U, row 2 → D, column-1 cells below row 2 → H. This is a bijection onto words with a U's, b D's and t H's in which U's never fall behind D's and no H comes before the first D (the cell (3,1) must exceed (2,1)). Checked for a ≤ 7, t ≤ 6. So the target of Theorem 8.5 is {Motzkin paths with k U-steps and no H before the first D} ⊔ {the same with k+1 U-steps and m−2 H's}, and the source is {μ ≡ μ_min}. Both are conditions on prefixes, which may be a better setting for the missing bijection than tails. (The two sets overlap in only about half their elements, so the identity map doesn't come close.)

**6. Obstruction for k ≥ 3.** The target set depends on δ only through the length of its last descent, but the source set doesn't. For k = 3 no assignment of Dyck words to last-descent classes makes the sizes match (exhaustive check, m = 3..6); for example, every source class already has more elements than the target class for UUUDDD. So for k ≥ 3, Θ must split the paths with a given Dyck word across several target Dyck words. Nor can Θ keep the gap vector up to reversal, as it does for k = 2: for k = 3, 4, 5 the number of Dyck words δ with (δ, g) in the source differs from the number of δ′ with (δ′, reverse of g) in the target for many g. The same holds with the U/H word of the reversed path fixed.

## What did not work (so it isn't tried again)

- The identity does not hold for each underlying Dyck word separately (U/D word with the H's removed), nor for groupings by peaks, returns, or first and last runs.
- Maps of the form (permute the Dyck words) × (rotate the H-gap vector) reach at most about 60–80% of the target for k = 2, 3.
- Composing the Amaral–Gil–Weiner map with "delete the largest entry" does not help: where n+1 lands matches no simple feature of the path.

## Credits

Keith–Sagan (2607.03293), Hemmer–Straub–Westrem (2510.00301), Amaral–Gil–Weiner (2609.27096). The analysis and code were produced with Claude (Anthropic) at Jonny Nadeau's direction. Corrections and ideas are welcome as issues.
