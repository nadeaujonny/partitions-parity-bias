"""Overpartition version of the Du-Singh question (arXiv:2611.40580, Section 6, second question).

For an overpartition lambda of n (total multiplicity m_j of each size j, overlined or not), with
largest part L and k >= 1:
  M_k(lambda)   = #{1 <= j <= L : m_j < k}
  psi_k(lambda) = #(non-overlined parts with size in S_k) + [k even] * #(overlined parts),
  S_k = {1 <= j < k : j = k mod 2} U {j > k : j != k mod 2}       (Du-Singh (1.1)).
abar_k(n) = Me - Mo = sum (-1)^{M_k},  bbar_k(n) = Pe - Po = sum (-1)^{psi_k}.

Generating functions (proved in README; brute-force checked n <= 22, k <= 4):
  sum abar_k q^n = 1 + sum_L prod_{j<L} Fb(q^j) * (Fb(q^L)+1),  Fb(x) = (4x^k - 1 - x)/(1-x)
  sum bbar_k q^n = prod_j (1 + w q^j)/(1 - z_j q^j),  w = (-1)^{k+1},  z_j = -1 if j in S_k else +1.
For k = 1 these are (-3q;q)/(-q;q) (Bhoria-Eyyunni-Santra) and (-q;q^2)/(q;q^2) (Du-Singh Thm 1.6).

Usage: python3 compute_over.py N kmin kmax   -> JSON summary on stdout.
"""
import sys, json
import numpy as np
from compute import div_1mq, order


def abar_series(k, N):
    A = np.zeros(N + 1, dtype=object); A[0] = 1
    P = np.zeros(N + 1, dtype=object); P[0] = 1
    for L in range(1, N + 1):
        num = np.zeros(N + 1, dtype=object)              # P * (4q^{Lk} - 2q^L)
        num[L:] -= 2 * P[:N + 1 - L]
        if L * k <= N:
            num[L * k:] += 4 * P[:N + 1 - L * k]
        A += div_1mq(num, L)
        nP = -P.copy()                                   # P * (4q^{Lk} - 1 - q^L)
        nP[L:] -= P[:N + 1 - L]
        if L * k <= N:
            nP[L * k:] += 4 * P[:N + 1 - L * k]
        P = div_1mq(nP, L)
    return A


def bbar_series(k, N):
    w = -1 if k % 2 == 0 else 1
    def in_S(j):
        return (j < k and (j - k) % 2 == 0) or (j > k and (j - k) % 2 == 1)
    B = [0] * (N + 1); B[0] = 1
    for j in range(1, N + 1):
        z = -1 if in_S(j) else 1
        for t in range(j, N + 1):
            B[t] += z * B[t - j]
        for t in range(N, j - 1, -1):
            B[t] += w * B[t - j]
    return np.array(B, dtype=object)


def summary(k, N):
    A, B = abar_series(k, N), bbar_series(k, N)
    out = {}
    for par, name in ((0, 'even'), (1, 'odd')):
        nn = N if N % 2 == par else N - 1
        fin = order(A[nn], B[nn])
        dev = [n for n in range(1, N + 1) if n % 2 == par and order(A[n], B[n]) != fin]
        out['final_' + name] = fin
        out['last_deviation_' + name] = dev[-1] if dev else 0
    out['last_n_with_a_le_0'] = max([n for n in range(1, N + 1) if A[n] <= 0] or [0])
    out['last_n_with_b_le_0'] = max([n for n in range(1, N + 1) if B[n] <= 0] or [0])
    out['last_n_with_(-1)^n_b_le_0'] = max([n for n in range(1, N + 1) if B[n] * (-1) ** n <= 0] or [0])
    out['last_n_with_absb_le_absa'] = max([n for n in range(1, N + 1) if abs(B[n]) <= abs(A[n])] or [0])
    return out


if __name__ == '__main__':
    N, kmin, kmax = (int(x) for x in sys.argv[1:4])
    print(json.dumps({'N': N, 'results': {k: summary(k, N) for k in range(kmin, kmax + 1)}}, indent=1))
