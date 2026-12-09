# Smallest period-2 Harshad sequences in other bases

*Work done with Claude (Anthropic), 9 December 2026. The results are computer-assisted. Each
lower bound comes from an exact digit dynamic program, and each witness is checked with exact
integers.*

Setting as in the parent folder (Peet–Peña–Rivera–Rivera–Wegeleben, arXiv:2612.12178, §5). A
period-2 sequence with digit sums (A, B, A, B, …) is the same as a start x with

  σ_b(x) = A,  σ_b(B·x) = B,  A·B = b^k,

and the sequence is x, Bx, b^k x, b^k Bx, …. The paper builds examples in bases 6 and 10 only. It
also shows that prime-power bases have none (Cor. 5.11), and that A, B ≡ 1 (mod b−1) (Thm 5.9),
B ≤ A·σ_b(B) and A ≤ B·σ_b(A) (Thm 5.10).

## Result

Least starting value of a period-2 sequence, counted in base-b digits:

| b | digit sums (A, B) | least start | other orientation (B, A) | next admissible pair needs |
|---|---|---|---|---|
| 6 | (16, 81) | **19** (= 119037716653231, the paper's value) | 21 | (81,96): least start also 19 digits but larger (`perb`) |
| 10 | (6400, 15625) | **1867** (parent folder) | 1871 | ≥ 7107 |
| 12 | (243, 1024) | **100** | 102 | ≥ 262 |
| 15 | (10935, 15625) | **1138** | 1140 | (729,15625): none below 1253 digits; next ≥ 11712 |
| 21 | (1701, 2401) | **121** | 122 | ≥ 1783 |
| 24 | (162, 2048) | **108** | 110 | ≥ 167 |
| 30 | (1944, 12500) | **451** | 453 | ≥ 2008 |

So bases 12, 15, 21, 24 and 30 all have periodic sequences with L = 2. In decimal, the base-12
minimum has 107 digits; in base 12 it reads

```
1303114011401140114011401140114011401142072072072072072072072072072072072072072072072072072072072072
```

(100 base-12 digits, all below 8),

with σ₁₂ = 243 = 3⁵ and σ₁₂(1024·x) = 1024 = 2¹⁰, and 243·1024 = 12⁵.

For the remaining composite bases up to 36 (14, 18, 20, 22, 26, 28, 33, 34, 35, 36), the smallest
admissible pair already forces a start of 15 000 to 10²¹ digits. Those were not computed.

## Method

The same reduction and program as in the parent folder, for a general base (`minperb.c`). Take
the orientation whose B has the smaller cofactor: b^K = c·B with K least. Write x = c·N₁ + j with
0 ≤ j < c. Then B·x = b^K·N₁ + B·j, so σ(Bx) = σ(N₁) + σ(Bj). A digit DP over N₁ from the least
significant digit tracks the carry of c·N₁ + j, the deficit (fixing σ(N₁)), and the [min, max] of the
digit sum of c·N₁ + j.

- **Lower bound.** The [min, max] test is a necessary condition, so a length where it fails for
  every final state has no solution.
- **Witness.** Backtracking picks the smallest digit that passes the test at each position. No run
  hit a dead end, and the result is checked exactly. So it is the least N₁ of that length, and the
  least x.
- **Other orientation.** The j = 0 solutions (`ONLYJ0=1`) are exactly the starts of the shifted
  orientation (B, A).
- **Coverage.** `verify.py` lists every ordered pair allowed by Theorems 5.9 and 5.10, with the digit
  lower bound max(⌈A/(b−1)⌉, ⌈B/(b−1)⌉ − d_b(B)). In each base the next pair's bound is above the
  minimum found.
- **Independent check.** `perb.c` is a separate exact search over (carry, σ(x), σ(Bx)) with
  bitsets. It finds the same 100-digit base-12 minimum.

`minperb16.c` is the same program with 16-bit stored layers, which lets the larger witnesses
(bases 15 and 30) be reconstructed in under 2 GB.

## Files

`minperb.c`, `minperb16.c`, `perb.c`, `run_all.sh` (rebuilds everything, about 15 minutes),
`run_output.txt`, `verify.py`, `verify_output.txt`.
