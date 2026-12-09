# The smallest periodic Harshad sequence in base 10 (L = 2)

*Work done with Claude (Anthropic), 9 December 2026. The result is computer-assisted. The lower
bound comes from an exact digit dynamic program, and the witness is checked with exact integers.*

## Question

B. Peet, M. Peña, I. Rivera, S. Rivera and N. Wegeleben, *On termination of digit-sum quotient
sequences for varying a₀ and base b*, arXiv:2612.12178 (7 Dec 2026), study sequences with
a_n = a_{n+1}/σ_b(a_{n+1}) and a_{n+1} ≠ a_n. Here σ_b is the base-b digit sum, so every term after
the first is a Harshad number.

A sequence is *periodic* with period L if a_{n+L} = b^k a_n for all n. In base 10, a sequence with
L = 2 must have digit sums alternating between 6400 = 64·10² (or 64·10³) and 15625 = 5⁶ (their
§5.3). They show that such a sequence "requires a starting value with at least 1732 digits", and
they give an example whose starting value has 6145 digits.

## Result

**Theorem.** The smallest starting value of a base-10 Harshad sequence that is periodic with
L = 2 has exactly **1867 digits**. It is the number `w_min` in `w_min.txt`:

  w_min = 435123123…123 … 353535…3523   (1867 digits),

with σ(w_min) = 6400 and σ(15625·w_min) = 15625. The sequence

  w_min, 15625·w_min, 10⁸·w_min, 15625·10⁸·w_min, …

is periodic with L = 2 and k = 8.

## Proof

**Reduction.** Write w = 64·N₁ + j with 0 ≤ j < 64. Then 15625·w = 10⁶·N₁ + 15625·j, so
σ(15625w) = σ(N₁) + σ(15625j). The conditions become:

- σ(N₁) = 15625 − σ(15625j), which forces N₁ to be almost all nines;
- σ(64N₁ + j) = 6400.

**Dynamic program** (`minper.c`). It runs over the digits 9 − e of N₁ from the least significant.
The state is:

- the carry of 64·N₁ + j (0 to 63, starting at j);
- the deficit Σe, which fixes σ(N₁);
- the exact minimum and maximum of the digit sum of 64N₁ + j produced so far.

**Lower bound.** For every length i ≤ 1864 the target 6400 lies outside the exact [min, max] range
of every admissible final state. So no solution has N₁ < 10^1864 (`lower_bound.txt`). With L = 1865
the target is reachable.

**Witness.** Backtracking from the top digit down, choosing the smallest feasible digit each time,
gives the least N₁ of length 1865, with j = 51. Every final carry that backtracked did so without a
dead end, so this N₁ is the true minimum. `verify.py` rebuilds w = 64N₁ + 51 with exact integers,
checks both digit sums, and checks the Harshad quotient relation along 8 steps of the sequence.

**The other phase and the other cases.**

- The same sequences can be started at the term with digit sum 15625 (v = 15625w). Those are the
  j = 0 solutions of the same program. Their least length is 1871 digits (`lower_bound_v.txt`),
  which is larger.
- The case α = 64·10³ needs σ(w) = 64000, so at least 7112 digits.
- A factor 10^c on 15625 needs a term with digit sum ≥ 156250, which is far larger.
- So 1867 digits is the minimum over all L = 2 sequences in base 10. The authors' bounds were
  [1732, 6145].

## Other bases

The folder `other-bases/` does the same for bases 6, 12, 15, 21, 24 and 30. The least starts have
19, 100, 1138, 121, 108 and 451 base-b digits. See `other-bases/README.md`.

## Also included

`tree.c` is a fast breadth-first enumeration of the trees T_b(1). It stores nodes as base-b digit
arrays and tests each candidate multiplier with one carry pass. It reproduces every finite row of
the paper's Table 1 exactly (heights, sizes and digit counts for b = 3, 4, 5, 6, 8, 9, 10, 12, 14,
18; `table1_reproduction.txt`). For the open bases, 45-minute runs pushed past the paper's level 502
without finding an empty level: b = 17 reached level 801 (≥ 239,938 vertices, numbers up to 2468 digits;
`run_b17.log`), and b = 7 reached level 676 (≥ 368,341 vertices, up to 2700 digits; `run_b7.log`).
These bases stay open.

## Files

`minper.c`, `witness.txt`, `w_min.txt`, `verify.py`, `verify_output.txt`, `lower_bound.txt`,
`lower_bound_v.txt`, `tree.c`, `table1_reproduction.txt`.

Rebuild: `gcc -O2 -o minper minper.c && ./minper 15625 6400 1865 1865 > witness.txt && python3 verify.py`
(and `ONLYJ0=1 ./minper 15625 6400 4000` for the other phase).
