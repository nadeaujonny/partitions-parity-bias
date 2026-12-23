# Overpartition parity bias modulo powers of 2: data on Question 1 of arXiv:2612.14686

Source: *Higher 2-adic congruences for the parity bias of missing integers in overpartitions*, arXiv:2612.14686 (December 2026).
There, M̄(n) is the number of overpartitions of n with an even number of missing integers minus the number with an odd number, and
Σ M̄(n) qⁿ = (−3q; q)∞ / (−q; q)∞ (Bhoria–Eyyunni–Santra).

The paper proves congruences mod 8 and 16, gives a mod-32 expansion, and leaves:

- **Conjecture (con:q1):** c(2ⁿ) ≡ 2, 1, 0, 1 (mod 4) for n ≡ 2, 3, 0, 1 (mod 4), where c(n) = Σ_{k≥1} (−1)^k d(n − k²). Checked there for n ≤ 30. It implies M̄(2^{n+8}) ≡ M̄(2ⁿ) (mod 32).
- **Question 1:** does M̄(2^{n+2^k}) ≡ M̄(2ⁿ) (mod 2^{2+k}) hold for k ≥ 3 and sufficiently large n? (True for k = 1, 2.)

> **Update, December 23, 2026.** The conjecture con:q1 is now proved for every n ≥ 2 in [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/main/problems/overpartition-missing-integer-dyadic) (`im-results/weighted-involution-agent11.md`, December 10, 2026). It follows there that M̄(2ⁿ) mod 32 has period 8 for every n ≥ 2, which is the case k = 3 of Question 1. So items 1 and 2 below are now only a numerical confirmation. The data for k = 4 (items 3 and 4) are not affected.

## Results (computer-assisted, n ≤ 41, i.e. up to M̄(2⁴¹))

1. **Conjecture con:q1 holds for every 2 ≤ n ≤ 41.**
2. **k = 3 (mod 32, period 8):** holds for every tested n, 2 ≤ n ≤ 33.
3. **k = 4 (mod 64, period 16): the pattern fails at n = 19, 20, 22, 23 and 25, and holds at n = 21 and 24.** It fails for n = 2, 3, 5, 8, 9, 11, 15, 19, 20, 22, 23 and 25, and holds for n = 4, 6, 7, 10, 12, 13, 14, 16, 17, 18, 21 and 24 (M̄(2²¹) ≡ M̄(2³⁷) ≡ 0; M̄(2²⁴) ≡ M̄(2⁴⁰) ≡ 54). At n = 25: M̄(2²⁵) ≡ 16 but M̄(2⁴¹) ≡ 48. New at n = 38 and 39: M̄(2³⁸) ≡ 46 but M̄(2²²) ≡ 14, and M̄(2³⁹) ≡ 56 but M̄(2²³) ≡ 24 (each pair differs by 32, so the k = 3 pattern mod 32 still holds). The last failures: M̄(2¹⁹) ≡ 40 but M̄(2³⁵) ≡ 8, and M̄(2²⁰) ≡ 6 but M̄(2³⁶) ≡ 38 (mod 64; n = 36 computed overnight 12-09/10 on a laptop with the same `m64.c`, built for Windows). (M̄(2¹⁹) was also computed by brute force: ≡ 40.) So the data give no sign that the k = 4 pattern becomes valid for large n. We cannot rule that out by computation.
4. **Where it breaks.** Mod 64,
   M̄(n) ≡ 2a(n) + 4d(n) + 8c(n) + 16δ(n) + 32 Σ_{k≥1} δ(n − k²),
   with a, c, δ as in the paper (δ = partitions with exactly two part sizes). For n = 2ⁿ:
   - d(2ⁿ) = n + 1 has period 16 mod 16.
   - δ(2ⁿ) mod 4 has **period 8** for n ≥ 2 (2, 1, 3, 0, 0, 3, 1, 2), observed to n = 41. The paper proves the mod-2 version.
   - The obstruction is c(2ⁿ) mod 8. Mod 4 it is periodic (the conjecture above); mod 8 it shows no period in the data.
5. **The identity behind all moduli.** Since (1 + 3qᵏ)/(1 − qᵏ) = 1 + 4qᵏ/(1 − qᵏ),
   Σ M̄(n) qⁿ = φ(−q) · Σ_λ 4^{ℓ(λ)} q^{|λ|},
   where λ runs over all partitions and ℓ(λ) is the number of distinct part sizes. Equivalently, M̄(n) = Σ_{k∈ℤ} (−1)^k Σ_{j≥0} 4^j p_j(n − k²), with p_j the number of partitions with exactly j part sizes. Reducing mod 2^r keeps only j < r/2 at k = 0 and j < (r − 1)/2 elsewhere. The paper's mod-32 expansion (its Theorem on M̄ mod 32) is the case r = 5, and the formula in item 4 is r = 6. This is a direct extension of the paper's own argument, stated here because the computations use it.

## Files

- `mbar.c`: M̄(n) mod 2⁶⁴ for all n ≤ N by multiplying out the product (unsigned 64-bit arithmetic is exact mod 2⁶⁴). Used to n = 524,288.
- `m64.c`: M̄(N) mod 64 for single N, from the formula in item 4. δ(N) is computed exactly from δ = (T − σ + d)/2, T(N) = Σ_{m<N} d(m) d(N − m), with a segmented divisor sieve. δ(m) mod 2 is the number of pairs i < j with ij = m and i ≡ j (mod 2) (the self-conjugate count, as in the paper). Output: `N  M̄(N) mod 64  δ(N)`.
- `m64c.c`: the same, also printing c(N) and Σ_{k≥1} δ(N − k²) mod 2; `components_n2_30.txt`.
- `m64_powers_of_2.txt`: N = 2ⁿ, n = 1..41. n = 38 to 41 were computed 12-10 to 12-13 on a home Linux box (gcc build of `m64.c` with `primes(1<<21)` so that trial division stays exact above 2³⁸; 43,336 s and 72,437 s at `nice 19` sharing the machine): `274877906944 46 114794125734932` and `549755813888 56 241909767017831` (`n38_botbox.txt`, `n39_botbox.txt`); n = 40 took 116,270 s: `1099511627776 54 509104856651217` (`n40_botbox.txt`); n = 41 took 191,722 s: `2199023255552 48 1070064942599090` (`n41_botbox.txt`). n = 36 and 37 were computed overnight 12-09/10 on Jonny's laptop with the same `m64.c` built for Windows (n = 37: M̄ ≡ 0, δ = 54396970380324). n = 37 was recomputed independently on a Linux machine (gcc build of the same `m64.c`, 3,740 s): identical output, `137438953472 0 54396970380324` (`n37_linux_recompute.txt`).
- `verify.py` → `verify_output.txt`: checks the identity in item 5 with exact integers for n ≤ 40, checks `m64` against `mbar` at 78 values (60 random n ≤ 300,000 and every 2ⁿ, n ≤ 18), and prints the tables above.

Build: `gcc -O3 -o mbar mbar.c`, `gcc -O3 -o m64 m64.c -lm`. M̄(2³⁵) took about 15 minutes on one core. Cost doubles with each n.

## Status

Computed 2026-12-09; not refereed. The work was done with Claude (Anthropic) at Jonny Nadeau's direction. Corrections welcome as issues.
