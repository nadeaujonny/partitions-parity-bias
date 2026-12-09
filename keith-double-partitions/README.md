# Double partitions: rough parts distinct vs rough parts odd (Keith, arXiv:2612.09320, §5)

**Question.** W. J. Keith, *Multisets of partitions, or, double partitions* (arXiv:2612.09320, 6 Dec 2026), compares two families in his last section:

- double partitions of n whose rough parts are **distinct**, counted by D(n) = [qⁿ] ∏_{k≥1} (1 + p(k) qᵏ). This is pdp′(n) = pdp(n)/2 in his Theorem 17, OEIS A271619.
- double partitions of n whose rough parts are **odd**, counted by O(n) = [qⁿ] ∏_{k odd} (1 − qᵏ)^(−p(k)). This is ppo(n) in his Theorem 18.

He observes that D(n) > O(n) up to n = 1126, where the sign changes. He writes: "Whether it does so again for much larger value(s) of n, we do not venture to conjecture, and we leave this as an open problem."

**Answer: the sign never changes again.**

> **Theorem.** D(0) = O(0) and D(1) = O(1). D(n) > O(n) for 2 ≤ n ≤ 1125, and O(n) > D(n) for every n ≥ 1126.
> With Keith's normalization pdp(n) = 2D(n) (the empty partition allowed as a component), pdp(n) > ppo(n) for 1 ≤ n ≤ 1180 and ppo(n) > pdp(n) for every n ≥ 1181.
> Moreover log(O(n)/D(n)) → ∞. More precisely, log D(n) ≤ 2.876 n^{3/4} + 3.55 n^{1/4} + 2, while log O(n) ≥ log 2 · (n/((log₂ n + 5)² + 1) − 1).

The proof is computer-assisted.

## Proof

**1. Exact range, n ≤ 12000.**
- D and O are computed in exact integer arithmetic (`exact.py`, about 1 minute): D through the product, O through the Euler transform.
- This gives the sign pattern above for n ≤ 12000 (`verify_exact.txt`).

**2. Monotonicity.** Both D and O are nondecreasing.
- *O:* add one more component (1). This is injective.
- *D:* add 1 to the largest part of the component with the largest rough part. The sizes stay distinct, and the map is undone by subtracting 1 from that part again.

**3. Upper bound for D.** For every t > 0, D(n) ≤ e^{nt} ∏_k (1 + p(k) e^{−kt}).
- For k ≤ 3000 we use exact p(k).
- For k > 3000 we use p(k) < e^{c√k} with c = π√(2/3) (classical; e.g. Apostol, *Introduction to Analytic Number Theory*, Thm 14.5). It is also checked directly for k ≤ 3000.
- Then we bound log(1 + e^{f}) ≤ f⁺ + e^{−|f|} with f(x) = c√x − tx.
- f is concave and vanishes at 0 and X = (c/t)². This gives Σ f⁺ ≤ ∫f + max f and Σ e^{−|f|} ≤ 6/t + 2.
- With t = (c⁴/(2n))^{1/4} we get the closed form log D(n) ≤ α n^{3/4} + β n^{1/4} + 2, where α = (4/3)(c⁴/2)^{1/4} = 2.876 and β = (c²/4 + 6)(2/c⁴)^{1/4} = 3.544.

**4. Lower bound for O.**
- Take m_s components of each odd size s ≥ 3, chosen with repetition from the p(s) partitions of s, with Σ s·m_s ≤ n. Fill the rest with copies of (1).
- This gives O(n) ≥ ∏_s C(m_s + p(s) − 1, m_s), together with explicit lower bounds for log C.
- The m_s are taken from the Bose–Einstein occupancy at a parameter t, adjusted so that Σ s·m_s ≤ n.

**5. Blocks, n from 12000 to 2.2·10¹⁷ (`verify.py`).** For n in [a, b], monotonicity gives D(n) ≤ D(b) and O(n) ≥ O(a). So it suffices that upper(D(b)) < lower(O(a)), with a safety margin of 1 nat plus 10⁻⁹ relative. Twenty-six blocks cover the range. The smallest margin is 1.00 nat, which also exceeds log 2, so the statement for pdp = 2D follows too.

**6. Closed form for n ≥ 10¹⁷.**
- Use one odd size s with ⌊√s⌋ = ⌈log₂ n⌉ + 4.
- Then p(s) ≥ 2^{⌊√s⌋−1} ≥ 8n. (Proof: subsets of {2, …, ⌊√s⌋} plus ones give that many partitions.)
- So O(n) ≥ 2^{⌊n/s⌋}. Comparing with the closed form in step 3 gives O(n) > D(n) at n = 10¹⁷, and the difference of the two normalized bounds increases from there on (since log n > 8).

**Rigor.**
- Steps 1–2 are exact integer computations.
- `certify.py` checks every block inequality of step 5, and the closed-form inequality of step 6 at n = 10¹⁷, in interval arithmetic (mpmath `iv`, 40 digits). It uses exact integers for p(k), the occupancies and n.
- All 26 block inequalities hold with a certified gap of at least 1.000 nat. That is more than log 2, so the statement for pdp = 2D also follows.
- `verify.py` is the faster floating-point version that chooses the blocks.

## Files

- `exact.py N`: exact D, O for n ≤ N, sign pattern, monotonicity (output: `verify_exact.txt`).
- `verify.py 12000 1e17`: block verification and the closed-form check (output: `verify_bounds.txt`).
- `certify.py`: interval-arithmetic certification of the blocks and of the closed form (output: `verify_certify.txt`; needs `mpmath`).
- `dp.py N`: quick version of the exact computation.

Status: written 2026-12-09.
- Priority check: GitHub code and issue search for 2612.09320 and the key terms, plus the FlareZ123/sniper and trureturing problem folders. Nothing found.
- Done with Claude (Anthropic) at Jonny Nadeau's direction.
