"""Tests for the note near-symmetry.pdf (numpy, scipy, networkx). Written with Claude (Anthropic)."""
import math
import numpy as np, networkx as nx
from scipy.sparse.linalg import eigsh
rng = np.random.default_rng(1230); cnt = 0; best = 0
def c(k): return 4 * k / math.e ** 2 if k <= 7 else math.log(k) ** 2
def test(G):
    global cnt, best
    G = G.subgraph(max(nx.connected_components(G), key=len)); A = nx.to_numpy_array(G); w, U = np.linalg.eigh(A); l = w[-1]
    if l < 1.001: return
    p = np.abs(U[:, -1]); phi = np.log(p) / math.log(l); u, v = np.nonzero(np.triu(A)); d = np.abs(phi[u] - phi[v]); assert d.max() < 1 + 1e-6
    d = np.minimum(d, 1); s = l + w[0]; b = math.pi ** 2 * (p[u] * p[v] * (1 - d) ** 2).sum()
    k = max(nx.core_number(G).values()); assert s <= b + 1e-8 and b <= math.pi ** 2 * c(k) * l / math.log(l) ** 2 + 1e-8; cnt += 1; best = max(best, s / b)
for i in range(4000):
    n = int(rng.integers(4, 70)); r = i % 4
    test([lambda: nx.gnp_random_graph(n, rng.uniform(.03, .95), seed=i), lambda: nx.barabasi_albert_graph(n, 1 + i % 3, seed=i),
          lambda: nx.full_join(nx.path_graph(1 + i % 3), nx.path_graph(n), rename=("a", "b")), lambda: nx.random_labeled_tree(n, seed=i)][r]())
print("inequality (2) and Theorem 1:", cnt, "graphs, largest quotient of the two sides of (2):", round(best, 3))
def Q(m):
    x, z = 2 ** (m / 2), 2 ** ((m + 1) / 2); W = [x] + [x, z] * m; N = 2 * m + 1; M = np.zeros((N + 1, N + 1))
    for i in range(N): M[i, (i + 1) % N] += W[i]; M[(i + 1) % N, i] += W[i]
    M[1, N] = M[N, 1] = x; return np.linalg.eigvalsh(M)
def build(m):
    size = [1] + [2 ** (m - j // 2) if j % 2 else 2 ** (2 * m + 1 - j // 2) for j in range(1, 2 * m + 1)]; off = np.cumsum([0] + size); G = nx.empty_graph(off[-1])
    for i in range(2 * m + 1):
        j = (i + 1) % (2 * m + 1); a, b = (i, j) if size[i] < size[j] else (j, i); r = size[b] // size[a]
        G.add_edges_from((off[a] + v // r, off[b] + v) for v in range(size[b]))
    G.add_edges_from((1 + v, ("w", v, i)) for v in range(size[1]) for i in range(2 ** m)); return G
for m in range(1, 6):
    G = build(m); S = nx.to_scipy_sparse_array(G, dtype=float); q = Q(m)
    a, b = (np.linalg.eigvalsh(S.toarray())[[-1, 0]] if m < 5 else (eigsh(S, 1, which="LA")[0][0], eigsh(S, 1, which="SA")[0][0]))
    assert nx.check_planarity(G)[0] and abs(a - (1 + 2 ** .5) * 2 ** (m / 2)) < 1e-7 and abs(b - q[0]) < 1e-7; print("m =", m, "n =", len(G), "ok")
for m in list(range(1, 60)) + [100, 300]:
    q = Q(m); l = (1 + 2 ** .5) * 2 ** (m / 2); g = (q[-1] + q[0]) / l; assert g * (m + 2) ** 2 >= 2 ** .5 - 1 and g * math.log(l) ** 2 > 1 / 21
    if m in (1, 5, 10, 30, 300): print("m =", m, "scaled gap", round(g * math.log(l) ** 2, 3))
print("all tests passed")
