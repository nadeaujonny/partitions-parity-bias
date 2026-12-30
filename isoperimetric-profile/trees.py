"""Evidence for the conjecture: all trees with n <= N vertices (numpy, networkx). usage: python3 trees.py [N]"""
import sys, itertools
import numpy as np, networkx as nx
N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
rg = np.random.default_rng(5)
def gram(T):
    """Gram matrix of the projected indicators of the sides S_e, and the sizes |S_e|"""
    n = len(T); par = {0: None}; order = [0]
    for u in order:
        for v in T[u]:
            if v not in par: par[v] = u; order.append(v)
    A = np.eye(n)
    for v in reversed(order[1:]): A[par[v]] += A[v]
    A = A[1:]; s = A.sum(1); return A @ A.T - np.outer(s, s) / n, s
def profile(n, kind):
    h = n // 2
    if kind == 0: return np.ones(h + 1)
    if kind == 1: return np.array([s * (n - s) for s in range(h + 1)], float)
    return rg.choice([.01, 1]) + np.cumsum(rg.exponential(size=h + 1) ** rg.choice([1, 4, 8]) * (rg.random(h + 1) < rg.choice([.2, .5, 1])))
def partial(G, s, n, F): w = np.sqrt(F[np.minimum(s, n - s).astype(int)] * n) / (s * (n - s)) ** .5 / np.sqrt(1); return np.cumsum(np.linalg.eigvalsh(G * np.outer(w, w))[::-1])
total = 0
for n in range(4, N + 1):
    D = [(max(d for _, d in T.degree()), *gram(T)) for T in nx.nonisomorphic_trees(n)]; P = next(x for x in D if x[0] == 2)
    for kind in range(2 + (20 if n <= 10 else 3)):
        F = profile(n, kind); top = partial(*P[1:], n, F)
        for _, G, s in D: assert (partial(G, s, n, F) <= top * (1 + 1e-9)).all(); total += 1
    print(n, len(D), "trees: the path has the largest partial sums", flush=True)
print(total, "cases")
count = 0
for n in range(5, min(N, 9) + 1):                                  # generalized tree shifts
    for T in nx.nonisomorphic_trees(n):
        for x, y in itertools.permutations(T.nodes, 2):
            p = nx.shortest_path(T, x, y)
            if T.degree(x) == 1 or T.degree(y) == 1 or any(T.degree(q) != 2 for q in p[1:-1]): continue
            H = T.copy()
            for w in list(T[y]):
                if w != p[-2]: H.remove_edge(y, w); H.add_edge(x, w)
            for kind in range(3): F = profile(n, kind); assert (partial(*gram(H), n, F) <= partial(*gram(T), n, F) * (1 + 1e-9)).all(); count += 1
print(count, "tree shifts: no partial sum increases")

T = nx.path_graph(6); T.add_edges_from([(0, 6), (0, 7), (5, 8), (5, 9)]); H = T.copy(); H.remove_edges_from([(5, 8), (5, 9)]); H.add_edges_from([(0, 8), (0, 9)])   # a shift that increases a partial sum
F = np.array([1, 1, 1, 1, 1, 100.]); print("sum of the 8 largest eigenvalues: tree %.5f, shifted tree %.5f, path %.5f" % tuple(partial(*gram(X), 10, F)[7] for X in (T, H, nx.path_graph(10))))
