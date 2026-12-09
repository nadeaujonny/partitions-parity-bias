# Keith–Sagan §9.2 and Theorem 9.3: answered by the Li–Yang bijection

Status 2026-12-09: **a literature connection, made explicit and checked by computer.** The bijection is Li and Yang's; what's added here is the observation that it settles both questions, explicit formulas for the two composed maps, and an exhaustive check (`check_93.py`, log `verify_93.txt`).

## The questions

Keith and Sagan, *Partitions with parity restrictions: a bijective approach* (arXiv:2607.03293v1, July 2026), §9.2. Let D(n) be the partitions λ1 > … > λl ≥ 0 of n (one part may be 0) in which every odd part is less than 2λl (Andrews–Dixit–Yee). They ask:

1. for a combinatorial proof of p_ν(n) = #D(n) via a bijection between D(n) and A(n), B(n) or C(n) of their §5, ideally one matching the refinement of Andrews–Yee (their Theorem 9.2):

       Σ_k x^k q^(k²+k) / (q; q²)_(k+1)  =  Σ_j q^j (−x q^(j+1); q)_j (−x q^(2j+2); q²)_∞ ,

   where x^k counts, on the left, type-A partitions with even parts exactly 2, 4, …, 2k, and on the right D-partitions with k+1 parts;

2. for a direct bijective proof of their Theorem 9.3,

       Σ_j q^j (−x q; q²)_j  =  Σ_j q^j (−x q^(j+1); q)_j (−x q^(2j+2); q²)_∞ ,

   "perhaps by finding a map between D(n) and DO(n)". Here DO(n) is the set of pairs (j, S) with S a set of distinct odd numbers less than 2j and j + ΣS = n, with x counting |S|.

## The answer is already in Li–Yang (2018)

F. Z. K. Li and J. Y. X. Yang, *Combinatorial proofs for identities related to generalizations of the mock theta functions ω(q) and ν(q)*, arXiv:1802.00959 (published; indexed in zbMATH). The arXiv version of Keith–Sagan does not cite it.

- Li–Yang's identity (1.8) **is** Keith–Sagan's Theorem 9.2 (both are Andrews–Yee, Theorem 1, eq. (7)). Their §3.2 gives a bijection P_ν(m, n) → B¹_ν(m, n). Here P_ν = D, refined by number of parts, and B¹_ν is the set of *distinct* odd Ferrers graphs with m+1 rows.
- Their identity (2.3) shows that distinct odd Ferrers graphs with m+1 rows are counted by the coefficient of z^m in Σ_j q^j (−zq; q²)_j. That is the left side of Keith–Sagan's Theorem 9.3.

So composing Li–Yang's bijection with two simple readings of a distinct odd Ferrers graph gives both maps Keith and Sagan ask for.

## The maps, explicitly

Li–Yang's destructive operator ρ⁻ (their Lemma 3.3), for λ ∈ D of length l:

- (i) if λl = 0: delete the 0 and subtract 2 from every part;
- (ii) if λ(l−1) = λl + 1: merge the two smallest parts into one, then subtract 2 from every part;
- (iii) otherwise: subtract 2 from every part except the last and 1 from the last.

Cases (i) and (ii) shorten λ by one (call that an **E** step; the size drops by 2l − 2). Case (iii) keeps the length (an **O** step; the size drops by 2l − 1). Repeat until one part a remains, giving steps 1, …, t. The distinct odd Ferrers graph is then η = (a + t + 1, i_1, i_2, …), where the i's are the positions of the E steps in decreasing order.

- **D(n) → DO(n)** (Theorem 9.3): λ ↦ (j, S) with **j = a + t** and **S = {2i − 1 : step i is E}**. Here |S| = (number of parts of λ) − 1.
- **D(n) → A(n)** (§9.2, refined as in Theorem 9.2): subtract the staircase (k+1, k, …, 1) from η, where k = l − 1. The type-A partition has the even parts 2, 4, …, 2k and one odd part 2h − 1 for each column of height h of the remainder.

Composing further with Keith–Sagan's own bijection f: B(n) → A(n) (their Thm 5.2) gives B(n) and C(n) as well.

Example (Li–Yang Fig. 3.2): λ = (10, 8, 5, 4, 3) ∈ D(30) has steps E O E E E and a = 3. That gives η = (9, 5, 4, 3, 1), the DO pair (8, {1, 5, 7, 9}), and the type-A partition (8, 7, 6, 4, 2, 1, 1, 1).

## Checks (`python3 check_93.py 70`)

1. ρ⁻ maps D into D, and each step lowers the size by 2l − 2 or 2l − 1 (26,863 partitions, n ≤ 70).
2. D(n) → DO(n) is a bijection preserving (number of parts − 1) = |S|, for every n ≤ 70. Counts are compared with an independent count of DO(n, k).
3. D(n) → A(n) is a bijection preserving (number of parts − 1) = k, for every n ≤ 70.
4. The implementation reproduces every entry of Li–Yang's Table 3.4 (all 10 elements of P_ν(4, 30)).

## Not settled here

Keith and Sagan also hope for "an additional parameter". Li–Yang's trivariate ν(y, z; q) tracks the number of columns of the odd Ferrers graph. Pulled back to D, that is the statistic j = a + t above, and Li and Yang note that it is hard to tell which statistic on P_ν it corresponds to. A search over small integer and half-integer combinations of λ1, the smallest part, the number of parts, the numbers of odd and even parts, λ2 and the largest odd part found no closed form for j (n ≤ 30). For example, (6, 2) and (6, 4, 1) both have j = 3.

The analysis and code were produced with Claude (Anthropic) at Jonny Nadeau's direction. Corrections are welcome as issues.
