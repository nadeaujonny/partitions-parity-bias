# Local antimagic total chromatic number of one-point unions of cycles

**Paper:** *Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number*, arXiv:2612.15117 (Dec 2026). Its concluding section poses this problem:

> Determine the local antimagic total chromatic number of (disconnected) one-point unions of cycles. In particular, characterize those with χ_lat(G) = 3 as well as those with at most three components satisfying χ_lat(G) = 2.

**Definitions.**

- A *total labeling* is a bijection h : V ∪ E → {1, …, |V|+|E|}.
- The *weight* of a vertex is w(u) = h(u) + Σ h(e), summed over the edges at u.
- The labeling is *local antimagic total* if adjacent vertices get different weights.
- χ_lat(G) is the minimum number of distinct weights over all such labelings.
- Always χ_lat(G) ≥ χ(G), the chromatic number.
- C(n₁, …, n_m) denotes m cycles of lengths n_i glued at one vertex.

## Finding

In every case computed, χ_lat equals the chromatic number:

> **χ_lat(G) = χ(G)**: that is, 2 if every cycle is even and 3 if some cycle is odd.

The cases computed are:

- **242 connected graphs:** every cycle C_n with 3 ≤ n ≤ 20, and every one-point union of 2 to 5 cycles with total length ≤ 20.
- **88 disconnected graphs:** every disjoint union of 2 or 3 components, each a cycle or a one-point union of two cycles, with total length ≤ 14.

There are no exceptions: every bipartite example has χ_lat = 2 and every non-bipartite one has χ_lat = 3.

**Conjecture.** For every (possibly disconnected) one-point union of cycles G, χ_lat(G) = χ(G).

This would answer the paper's problem completely:

- χ_lat = 3 exactly when some cycle is odd;
- χ_lat = 2 exactly when every cycle is even, with any number of components.

The contrast with the non-total parameter χ_la makes this worth stating. For χ_la, the paper recalls that characterizing χ_la = 2 for one-point unions needed genuine arithmetic conditions. In the total version no such condition showed up in any tested case.

It is consistent with known results:

- χ_lat(C_n) = 3 for odd n (Lau–Schaffer–Shiu) is reproduced here.
- The paper's two figure examples, C(3, 4, 7, 7) and C(3, 6, 9) + C(5, 4, 9), give χ_lat = 3, matching the paper (`paper_examples.txt`).

This is computational evidence and a conjecture, **not a proof**. A proof would need a general labeling construction for all cycle lengths.

## Related open problem: s disjoint copies of a cycle (Lau–Schaffer–Shiu Problem 5.1)

Lau, Schaffer and Shiu (*Opuscula Math.* 43(6) (2023), 841–864) proved:

- χ_lat(C_n) = 2 for even n and 3 for odd n (Theorem 3.7);
- χ_lat(sC_{4k+2}) = 2 (Theorem 3.12).

They left open (Problem 5.1): **determine χ_lat(sC_n) for s ≥ 2 and n ≢ 2 (mod 4).**

Since χ_lat ≥ χ always, one labeling with χ weights *proves* χ_lat = χ. We found such labelings and saved them as certificates (`sCn_certificates.json`). `check_certs.py` verifies them without any solver:

- the labels are a bijection;
- the weights are recomputed from the labels;
- adjacent weights differ;
- exactly χ distinct weights occur.

All 25 pass (`check_certs_output.txt`). The first 19 came from the sweep. Six more (2C_15, 3C_11, 3C_13, 4C_7, 4C_9, 6C_3) came from a second pass with a 120 s limit (`more_certs.py`). This settles Problem 5.1 for these cases:

| s | n with χ_lat(sC_n) = χ(sC_n), proved by certificate |
|---|---|
| 2 | 3, 4, 5, 7, 8, 9, 11, 13, 15 |
| 3 | 3, 4, 5, 7, 8, 9, 11, 13 |
| 4 | 3, 4, 5, 7, 9 |
| 5 | 3, 5 |
| 6 | 3 |

That is χ_lat = 2 for n ≡ 0 (mod 4) and 3 for odd n, as small as possible.

Larger cases timed out in this solver: at 60 s in the sweep (`sCn_sweep.txt`, marked UNKNOWN), and 2C_12, 2C_16, 5C_4 and 6C_4 also at 120 s. Bipartite cases with longer cycles or more copies are the hardest for this model. That is a limit of the search, not evidence against. **Status: parked.** The next step would be a general labeling construction, not more search. Every case that finished, here and in the one-point-union sweeps, reached the lower bound. We conjecture χ_lat(sC_n) = χ(sC_n) for all s and n, which would answer Problem 5.1 completely.

A search of recent work (12-10) found no later solution of Problem 5.1. The December 2026 paper above treats copies of one-point unions, kC(2r−1, 2n−2r), not sC_n.

## Method

- `lat.py` and `sweep2.py` decide "χ_lat ≤ c" exactly with the OR-Tools CP-SAT solver.
  - The model's variables are the labels (an all-different constraint over 1…|V|+|E|), the vertex weights, and c weight values W₁ < … < W_c.
  - Each vertex is assigned one of the c values, and the two ends of every edge must get different ones.
- For c = χ(G) every instance was solved, so the lower bound is attained. No infeasibility proof was ever needed.
- Every solution is decoded and re-checked by independent code:
  - the labels are a bijection;
  - the weights are recomputed from the labels;
  - adjacent weights differ;
  - at most c distinct weights occur.
- Data files list each graph, its χ_lat, and the solve time. Every instance took at most about 12 s on 2 cores.

## Credit and how this was done

The problem is from the paper above. The computation, the conjecture as stated, and this write-up were done with Claude (Anthropic's AI model) at Jonny Nadeau's request. Jonny has not independently re-run the code.
