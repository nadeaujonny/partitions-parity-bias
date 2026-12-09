"""Exact parity differences for the Du-Singh question (arXiv:2611.40580, Section 6).

For k >= 1 and a partition lambda of n with largest part L:
  M_k(lambda) = #{1 <= j <= L : j occurs fewer than k times}
  P_k(lambda) = #{parts different from k}            (counted with multiplicity)
a_k(n) = Me(k,n) - Mo(k,n) = sum_lambda (-1)^{M_k(lambda)}
b_k(n) = Pe(k,n) - Po(k,n) = sum_lambda (-1)^{P_k(lambda)}

Generating functions used (see README):
  sum a_k(n) q^n = 1 + sum_{L>=1} prod_{j<L} F(q^j) * (F(q^L)+1),  F(x) = (2x^k-1)/(1-x)
  sum b_k(n) q^n = (1+q^k)/(1-q^k) * (q;q^2)_inf

Exact integer arithmetic (numpy object arrays). Usage: python3 compute.py N kmin kmax
Writes summary JSON to stdout.
"""
import sys, json
import numpy as np


def div_1mq(a, j):
    """Return a/(1-q^j) truncated to len(a)."""
    n = len(a)
    pad = (-n) % j
    b = np.concatenate([a, np.zeros(pad, dtype=object)]).reshape(-1, j)
    return np.cumsum(b, axis=0).reshape(-1)[:n]


def a_series(k, N):
    A = np.zeros(N + 1, dtype=object); A[0] = 1
    P = np.zeros(N + 1, dtype=object); P[0] = 1          # prod_{j<L} F(q^j)
    for L in range(1, N + 1):
        num = np.zeros(N + 1, dtype=object)              # P * (2q^{Lk} - q^L)
        num[L:] -= P[:N + 1 - L]
        if L * k <= N:
            num[L * k:] += 2 * P[:N + 1 - L * k]
        A += div_1mq(num, L)
        nP = -P                                          # P * (2q^{Lk} - 1)
        if L * k <= N:
            nP[L * k:] += 2 * P[:N + 1 - L * k]
        P = div_1mq(nP, L)
    return A


def b_series(k, N):
    C = [0] * (N + 1); C[0] = 1                         # (q;q^2)_inf
    for j in range(1, N + 1, 2):
        for t in range(N, j - 1, -1):
            C[t] -= C[t - j]
    for t in range(N, k - 1, -1):
        C[t] += C[t - k]
    return div_1mq(np.array(C, dtype=object), k)


def order(a, b):
    d = {'Me': a, 'Mo': -a, 'Pe': b, 'Po': -b}
    return ' > '.join(sorted(d, key=lambda x: -d[x]))


def summary(k, N):
    A, B = a_series(k, N), b_series(k, N)
    out = {}
    for par, name in ((N % 2, 'even' if N % 2 == 0 else 'odd'), (1 - N % 2, 'odd' if N % 2 == 0 else 'even')):
        fin = order(A[N - (0 if par == N % 2 else 1)], B[N - (0 if par == N % 2 else 1)])
        dev = [n for n in range(1, N + 1) if n % 2 == par and order(A[n], B[n]) != fin]
        out['final_' + name] = fin
        out['last_deviation_' + name] = dev[-1] if dev else 0
    out['last_n_with_a_le_0'] = max([n for n in range(1, N + 1) if A[n] <= 0] or [0])
    out['last_n_with_absb_le_absa'] = max([n for n in range(1, N + 1) if abs(B[n]) <= abs(A[n])] or [0])
    out['last_n_with_(-1)^n_b_le_0'] = max([n for n in range(1, N + 1) if B[n] * (-1) ** n <= 0] or [0])
    out['ties_(a=0_or_b=0_or_|a|=|b|)'] = [n for n in range(1, N + 1) if A[n] == 0 or B[n] == 0 or abs(A[n]) == abs(B[n])]
    return out


if __name__ == '__main__':
    N, kmin, kmax = (int(x) for x in sys.argv[1:4])
    res = {k: summary(k, N) for k in range(kmin, kmax + 1)}
    print(json.dumps({'N': N, 'results': res}, indent=1))
