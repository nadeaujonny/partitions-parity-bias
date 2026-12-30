"""Tests for the note eigenvalue-sums.pdf (numpy). Written with Claude (Anthropic)."""
import itertools
import numpy as np
rng = np.random.default_rng(2026)
eig = lambda M: np.linalg.eigvalsh(M)[::-1]
EPS = 1e-8
def sets(n, m, total):
    return [[i - 1 for i in I] for I in itertools.combinations_with_replacement(range(1, n + 1), m) if sum(I) == total]
def rand(n):
    A = rng.random((n, n)) ** rng.integers(1, 9) * (rng.random((n, n)) < rng.random())
    k = rng.integers(3)
    if k == 1: A = A * rng.choice([-1, 1], size=(n, n))
    if k == 2: A = A * np.exp(2j * np.pi * rng.random((n, n)))
    A = np.triu(A, 1)
    return A + A.conj().T
cnt = dict.fromkeys(["thm1", "thm2", "thm3", "chain", "partition"], 0)
for _ in range(6000):                                            # Theorems 1 and 2
    n = int(rng.integers(2, 9)); M = rand(n); B = np.abs(M); rho = eig(B)[0]; l = eig(M)
    D = np.diag(rng.normal(size=n) * 2 * rng.random()); d = np.diag(D); lD = eig(M + D)
    s = np.exp(rng.normal(size=n) * rng.random()); R = B @ s / s
    for m in (1, 2, 3, 4):
        for I in sets(n, m, (m - 1) * n + 1):
            assert l[I].sum() <= rho + EPS; assert lD[I].sum() <= (m * d + R).max() + EPS
            cnt["thm1"] += 1; cnt["thm2"] += 1
        for I in sets(n, m, n + m - 1):
            assert l[I].sum() >= -rho - EPS; assert lD[I].sum() >= (m * d - R).min() - EPS
for _ in range(6000):                                            # Theorem 3
    n = int(rng.integers(2, 10)); A = np.triu(rng.random((n, n)) < rng.random(), 1) * 1.; A += A.T; d = A.sum(1)
    c = np.ceil(eig(A) - EPS); f = np.floor(eig(np.diag(d) - A) + EPS)
    for m in (1, 2, 3, 4):
        for I in sets(n, m, (m - 1) * n + 1): assert c[I].sum() <= d.max(); cnt["thm3"] += 1
        for I in sets(n, m, n + m - 1): assert f[I].sum() >= (m - 1) * d.min()
for _ in range(6000):                                            # Corollary 5
    n = int(rng.integers(2, 10)); W = np.abs(rand(n)) + np.diag(rng.random(n) * rng.integers(0, 2))
    p = W.sum(1)
    if p.min() < 1e-6: continue
    t = eig(W / np.sqrt(np.outer(p, p))); h = np.diag(W) / p; z = t + t[::-1]
    assert z.max() <= 1 + h.max() + EPS and z.min() >= 3 * h.min() - 1 - EPS; cnt["chain"] += n
for _ in range(1500):                                            # partition into m parts, radius <= lambda_1 / m
    n = int(rng.integers(3, 14)); A = np.triu(rng.random((n, n)) < .2 + .8 * rng.random(), 1) * 1.; A += A.T
    w, U = np.linalg.eigh(A); s = np.abs(U[:, -1])
    if s.min() < 1e-6: continue
    m = int(rng.integers(2, 5)); part = rng.integers(m, size=n); go = True
    while go:                                                    # local moves until no vertex gains
        go = False
        for v in range(n):
            q = np.array([(A[v] * s)[part == j].sum() for j in range(m)])
            if q.min() < q[part[v]] - 1e-12: part[v] = q.argmin(); go = True
    for j in range(m):
        S = part == j
        if S.any(): assert eig(A[np.ix_(S, S)])[0] <= w[-1] / m + EPS
    cnt["partition"] += 1
import networkx as nx                                            # Theorem 6
for G in nx.graph_atlas_g()[1:]:                                 # all graphs with at most 7 vertices
    A = nx.to_numpy_array(G); assert (eig(np.diag(A.sum(1)) - A) >= np.ceil(eig(A) - EPS) - EPS).all()
for _ in range(6000):
    M = rand(int(rng.integers(2, 10))); assert (eig(np.diag(np.abs(M).sum(1)) - M) >= eig(M) - EPS).all()
# examples
K = lambda n: np.ones((n, n)) - np.eye(n)
assert abs(eig(K(3))[1] * 2 + eig(K(3))[0]) < EPS
for m in range(2, 7):
    l = eig(np.kron(np.eye(4), -K(m) / (m - 1))); assert abs(m * l[(m - 1) * 4 - 1] - m / (m - 1)) < EPS
C5 = np.roll(np.eye(5), 1, 0); C5 = C5 + C5.T
assert np.ceil(eig(C5)[2]) * 2 == 2 and np.floor(eig(2 * np.eye(5) - C5)[2]) * 2 == 2
print("all tests passed", cnt)
