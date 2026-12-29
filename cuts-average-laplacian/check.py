"""Checks for cuts-average-laplacian.pdf. Identities in exact arithmetic (standard library); means and chains with numpy."""
import itertools, random
from fractions import Fraction as Fr
import numpy as np
rnd = random.Random(2)

def inv(M):
    n = len(M); A = [list(map(Fr, r)) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for i in range(n):
        p = next(j for j in range(i, n) if A[j][i]); A[i], A[p] = A[p], A[i]; q = A[i][i]; A[i] = [x / q for x in A[i]]
        for j in range(n):
            if j != i and A[j][i]: f = A[j][i]; A[j] = [x - f * y for x, y in zip(A[j], A[i])]
    return [r[n:] for r in A]
def graph(n, connected=True):
    w = [[Fr(0)] * n for _ in range(n)]
    def add(i, j): w[i][j] = w[j][i] = w[i][j] + Fr(rnd.randint(1, 9), rnd.randint(1, 4))
    if connected:
        for i in range(1, n): add(i, rnd.randrange(i))
    for i in range(n):
        for j in range(i):
            if rnd.random() < .5: add(i, j)
    return w
def lap(w): n = len(w); return [[(sum(w[i]) if i == j else 0) - w[i][j] for j in range(n)] for i in range(n)]
def cut(w, S): return sum(w[i][j] for i in S for j in range(len(w)) if j not in S)
def tree_mean(g, phi):
    """E of the sum of phi(S_e) over the edges of a random spanning tree, by enumeration"""
    n = len(g); E = [(i, j) for i in range(n) for j in range(i) if g[i][j]]; Z = val = Fr(0)
    for T in itertools.combinations(E, n - 1):
        adj = {v: [] for v in range(n)}
        for i, j in T: adj[i].append(j); adj[j].append(i)
        def side(v, banned):
            S = {v}; st = [v]
            while st:
                x = st.pop()
                for y in adj[x]:
                    if {x, y} != banned and y not in S: S.add(y); st.append(y)
            return S
        if len(side(0, set())) < n: continue
        p = Fr(1)
        for i, j in T: p *= g[i][j]
        Z += p; val += p * sum(phi(side(i, {i, j})) for i, j in T)
    return val / Z
def subsets(n): return [{i for i in range(n) if m >> i & 1} for m in range(1, 2 ** n - 1)]

for _ in range(200):                                             # Theorem 1
    n = rnd.randint(2, 6); g, h = graph(n), graph(n, rnd.random() < .5)
    P = inv([[x + Fr(1, n) for x in r] for r in lap(g)]); L = lap(h)
    tr = sum(P[i][j] * L[j][i] for i in range(n) for j in range(n))
    assert tr == tree_mean(g, lambda S: cut(h, S) / cut(g, S))
print("Theorem 1: 200 pairs of graphs, exact")

for _ in range(150):                                             # sparsest cuts and Kemeny constant, with loops
    n = rnd.randint(2, 6); g = graph(n); loops = [Fr(rnd.choice([0, 0, 1, 5])) for _ in range(n)]
    d = [sum(g[i]) + loops[i] for i in range(n)]; D = sum(d)
    Z = inv([[int(i == j) - (g[i][j] + (loops[i] if i == j else 0)) / d[i] + d[j] / D for j in range(n)] for i in range(n)])
    K = sum(Z[i][i] for i in range(n)) - 1
    sigma = lambda S: cut(g, S) * D / (sum(d[i] for i in S) * (D - sum(d[i] for i in S)))
    assert K == tree_mean(g, lambda S: 1 / sigma(S))
    sg = [sigma(S) for S in subsets(n)]
    h = min(cut(g, S) / min(sum(d[i] for i in S), D - sum(d[i] for i in S)) for S in subsets(n))
    assert (n - 1) / max(sg) <= K <= (n - 1) / min(sg) < (n - 1) / h
print("Kemeny's constant: 150 graphs, identity exact, K <= (n-1)/sigma_min < (n-1)/h")

for _ in range(1500):                                            # means and monotonicity
    n = rnd.randint(2, 6); g, h = graph(n), graph(n); r = [cut(h, S) / cut(g, S) for S in subsets(n)]; a, b = float(min(r)), float(max(r))
    G, H = np.array(lap(g), float), np.array(lap(h), float)
    lam = np.sort(np.linalg.eigvals(np.linalg.pinv(G) @ H).real)[1:]; e = 1e-9
    am, gm, hm = lam.mean(), np.exp(np.log(lam).mean()), 1 / (1 / lam).mean()
    assert a - e <= hm <= gm + e and gm <= am + e and am <= b + e
    H2 = H / b
    for S in subsets(n):
        S = sorted(S); assert np.linalg.det(H2[np.ix_(S, S)]) <= np.linalg.det(G[np.ix_(S, S)]) * (1 + 1e-9)
    for s in (.2, .5, .8, 1): assert (np.linalg.eigvalsh(H2)[1:] ** s).sum() <= (np.linalg.eigvalsh(G)[1:] ** s).sum() * (1 + 1e-9)
print("means and monotonicity: 1500 pairs")

rg = np.random.default_rng(7); c = 0
while c < 1500:                                                  # non-reversible chains
    n = int(rg.integers(2, 7)); P = rg.exponential(size=(n, n)) ** rg.choice([1, 3]); P += .01 * np.roll(np.eye(n), 1, axis=1); P /= P.sum(1, keepdims=True)
    pi = np.linalg.lstsq(np.vstack([P.T - np.eye(n), np.ones(n)]), np.r_[np.zeros(n), 1], rcond=None)[0]
    K = np.trace(np.linalg.inv(np.eye(n) - P + np.outer(np.ones(n), pi))) - 1; Q = pi[:, None] * P
    s = min(sum(Q[i, j] for i in S for j in range(n) if j not in S) / (pi[list(S)].sum() * (1 - pi[list(S)].sum())) for S in subsets(n))
    assert K <= (n - 1) / s * (1 + 1e-9); c += 1
print("non-reversible chains: 1500")

kf = lambda w: len(w) * (sum(inv([[x + Fr(1, len(w)) for x in r] for r in lap(w)])[i][i] for i in range(len(w))) - 1)
G = [[0,1,0,0],[1,0,2,0],[0,2,0,2],[0,0,2,0]]; H = [[0,1,0,0],[1,0,1,1],[0,1,0,1],[0,1,1,0]]
assert all(cut(H, S) <= cut(G, S) for S in subsets(4)); print("Kf(H), Kf(G) =", kf(H), kf(G))
for n in range(2, 9):
    star = [[Fr(int((i == 0) != (j == 0))) for j in range(n)] for i in range(n)]
    d = [sum(r) for r in star]; D = sum(d); Z = inv([[int(i == j) - star[i][j] / d[i] + d[j] / D for j in range(n)] for i in range(n)])
    assert sum(Z[i][i] for i in range(n)) - 1 == n - Fr(3, 2)
print("stars: K = n - 3/2")
