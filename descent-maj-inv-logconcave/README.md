# Li–Zheng Conjecture 5.1(i): log-concavity checked for every n ≤ 20

**Paper:** Teresa Xueshan Li and Yong Zheng, *Graphical Descent–Maj–Inv Distributions: Classification and q-Hit Polynomials*, arXiv:2612.10295 (Dec 2026).

For S = {s_1 < … < s_k} ⊆ {2,…,n}, let V_{n,S} be the threshold relation with x V y exactly when y ≤ k and x ≥ s_y. Define

A^n_{V_{n,S}}(t,q) = Σ_{π ∈ S_n} t^{des_V(π)} q^{maj_V(π) + inv_{>∖V}(π)},

and write A^n_{v_n(S),d}(q) for its t^d coefficient. The paper proves that these q-coefficient sequences are symmetric and unimodal (Theorem on q-shape). Its **Conjecture 5.1(i)** says that each one is also **log-concave**.

## Result

For **every n ≤ 20, every S ⊆ {2,…,n} and every d**, the coefficient sequence of A^n_{v_n(S),d}(q) is log-concave (c_i² ≥ c_{i−1}c_{i+1}) and has no internal zeros. That is 2^{n−1} sets S per n and 10,485,760 nonzero polynomials in total, with no failures (`lc_output_n20.txt`).

- The smallest ratio c_i²/(c_{i−1}c_{i+1}) for each n is at S = ∅, d = 0, in the middle of the sequence (`argmin_n20.txt`). That polynomial is [1]_q[2]_q⋯[n]_q (the inversion distribution), which is log-concave for a known reason: it is a product of log-concave q-integers. Every other polynomial clears the bar by more. The minimum ratio falls from 2 (n = 3) to 1.00399 (n = 20).
- This is evidence for part (i), **not a proof**. Part (ii) of the conjecture (interlacing in t) is not treated here; it is being worked on publicly in the-omega-institute/trureturing#41936.

## Method

The coefficient recurrence below is taken from trureturing#41936 (credit there). We check it against the definitions rather than assume it. With e = e_j(S) = j − |S ∩ [2, j]|,

A_{j,d} = [d+e]_q A_{j−1,d} + q^{d+e−1} [j−d−e+1]_q A_{j−1,d−1},  A_{1,0} = 1.

- `brute.py` computes A^n_{V_{n,S}}(t,q) directly from the paper's definitions (all permutations). It agrees with the recurrence for **every S and every n ≤ 8** (255 pairs (n, S)).
- `lc.c` runs the recurrence depth-first over S, so each pair (j, S∩[2,j]) is handled once and all n ≤ N are covered in one pass.
  - It checks that each node's coefficients sum to j!.
  - It tests log-concavity with exact 128-bit integer products. 20! < 2^64, so n = 20 is the limit for this arithmetic.
  - n = 20 takes about 19 s on one core.
- A separate Python implementation of the recurrence gives identical failure counts and minimum ratios for n ≤ 9.
- `lc2.c` is the same program, extended to report where the minimum ratio is attained.

```
gcc -O2 -o lc lc.c && ./lc 20
python3 brute.py          # recurrence vs. definitions, n <= 7 (n = 8 checked the same way)
```

## Credit and how this was done

The conjecture is Li and Zheng's. The recurrence form is from trureturing#41936, and we re-verified it against the definitions. The computation and this write-up were done with Claude (Anthropic's AI model) at Jonny Nadeau's request. Jonny has not independently re-run the code.
