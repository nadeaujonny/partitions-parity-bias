"""Brute force over all overpartitions of n <= 22 (k = 1..4) against compute_over.py,
plus the k = 1 cases against the known products."""
import itertools
from collections import Counter
from compute_over import abar_series, bbar_series


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for a in range(min(n, maxp), 0, -1):
        for r in partitions(n - a, a):
            yield (a,) + r


def brute(n, k):
    def in_S(j):
        return (j < k and (j - k) % 2 == 0) or (j > k and (j - k) % 2 == 1)
    a = b = 0
    for lam in partitions(n):
        m = Counter(lam)
        L = lam[0] if lam else 0
        M = sum(1 for j in range(1, L + 1) if m[j] < k)
        sizes = list(m)
        for ov in itertools.product([0, 1], repeat=len(sizes)):
            nonov = sum(m[s] - o for s, o in zip(sizes, ov) if in_S(s))
            psi = nonov + (sum(ov) if k % 2 == 0 else 0)
            a += (-1) ** M
            b += (-1) ** psi
    return a, b


def product_k1(N):
    """(-3q;q)/(-q;q) and (-q;q^2)/(q;q^2)."""
    C = [0] * (N + 1); C[0] = 1
    for j in range(1, N + 1):
        new = C[:]
        for t in range(N + 1):
            if C[t]:
                m = 1
                while t + j * m <= N:
                    new[t + j * m] += 2 * (-1) ** (m - 1) * C[t]
                    m += 1
        C = new
    D = [0] * (N + 1); D[0] = 1
    for j in range(1, N + 1, 2):
        for t in range(N, j - 1, -1):
            D[t] += D[t - j]
        for t in range(j, N + 1):
            D[t] += D[t - j]
    return C, D


if __name__ == '__main__':
    for k in range(1, 5):
        A, B = abar_series(k, 22), bbar_series(k, 22)
        for n in range(23):
            assert brute(n, k) == (A[n], B[n]), (k, n)
    C, D = product_k1(200)
    A, B = abar_series(1, 200), bbar_series(1, 200)
    assert list(A) == C and list(B) == D
    print("overpartition checks ok: brute force n<=22, k<=4; k=1 products through q^200")
