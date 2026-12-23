# x(x²+1)^m + p^k: the conjecture holds for every m ≤ 47, all p and all k

**Paper:** *Gaussian evaluations, Newton polygons and arithmetic*, arXiv:2612.15256 (Dec 2026). Its Conjecture (Section "A conjecture, computations and questions"):

> For every prime p ≡ 3 (mod 4) and all m, k ≥ 1, the polynomial x(x²+1)^m + p^k is irreducible over Q.

The paper's Corollary (family) proves irreducibility in three cases:

- (a) gcd(m,k) = 1;
- (b) p^k > 2^m;
- (c) gcd(m,k) = 2 and m ≡ 2 (mod 4).

It also handles (p, m, k) = (3, 4, 2) by hand. The other cases are supported by computation over p ≤ 23, m, k ≤ 8 and a reduced family.

## Result (computer-assisted)

Outside (a)–(c), condition (b) forces p^k ≤ 2^m, so **for each fixed m only finitely many pairs (p, k) remain open.** We checked all of them for m = 1, …, 47. That is 209,972 open cases in total, the largest being m = 44 (148,213 cases) and m = 40 (41,222). Every one is irreducible.

> **For every m ≤ 47, x(x²+1)^m + p^k is irreducible over Q for every prime p ≡ 3 (mod 4) and every k ≥ 1.**

This combines the computation with the paper's Corollary (a)–(c). Previously the conjecture was settled for every k only when m ≤ 2.

The open cases are those with g = gcd(m,k) ≥ 2, p^k ≤ 2^m and not (g = 2, m ≡ 2 mod 4). There are none at all when m is prime: then g ≥ 2 forces m | k, and so p^k ≥ 3^m > 2^m. Odd m has far fewer than even m.

> **Update, December 23, 2026.** [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/main/problems/bhattacharjee-multiplier-classification) has since posted proofs for several infinite families of this conjecture, for example all cases where gcd(m, k) is a power of p. According to its page the full conjecture is still open.

## Method and checks

- `irr.py` lists the open cases for each m: k from 2 to ⌊m·log 2/log 3⌋, skipping gcd(m,k) = 1 and the (c) case, and for each k all primes p ≡ 3 (mod 4) with p^k ≤ 2^m.
- **Irreducibility certificate.** For a monic integer polynomial, any factorisation over Z reduces to one modulo every prime ℓ, with the same degrees. The script factors f modulo small primes ℓ, using only those where f mod ℓ is squarefree and ℓ ≠ p. It intersects the sets of degrees of possible factors (subset sums of the irreducible-factor degrees mod ℓ). If the intersection is {0, 2m+1}, f is irreducible over Q. If not, the script would fall back to a full factorisation over Z with FLINT, but **every case was settled by the certificate**.
- **Negative controls.** x⁴+4 and (x³+x+1)(x⁴+3) are correctly *not* certified: their degree sets keep {0, 2, 4} and {0, 3, 4, 7}. The paper's case (3, 4, 2) is certified.
- **Independent check.** Full factorisation over Z (FLINT, no modular shortcut) of all 70 open cases with m ≤ 16 plus 300 random open cases with m ≤ 40 gives 370 irreducible, 0 reducible (`zcheck.txt`).
- Logs: `run1_30.txt`, `run31_47.txt`. Times are single-core, in seconds per m.

Running time grows like 2^{m/2} (the k = 2 cases need every p up to 2^{m/2}), so m = 48 is the practical limit here: about 0.5 million cases and 20 minutes.

## Credit and how this was done

The conjecture, the reduction and the cases (a)–(c) are from the paper. The computation and write-up were done with Claude (Anthropic's AI model) at Jonny Nadeau's request. Jonny has not independently re-run the code. This settles the conjecture only for m ≤ 47, not in general.
