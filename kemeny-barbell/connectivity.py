"""Checks for the section 'Connectivity' of kemeny-barbell.pdf.
1. Resistance bounds on all small graphs: R <= (h+k-2)/k^2 for k-connected graphs, R <= (h-1)/3 for bridgeless ones.
2. The extremal families: K, relaxation time, hitting time against the leading constants.
Needs networkx and numpy."""
import numpy as np, networkx as nx

def resistance(A):
    n = len(A); L = np.diag(A.sum(1)) - A
    G = np.linalg.inv(L + 1.0/n); d = np.diag(G)
    return d[:, None] + d[None, :] - 2*G

def stats(A):
    d = A.sum(1); s = 1/np.sqrt(d); ev = np.linalg.eigvalsh(s[:, None]*A*s[None, :])
    R = resistance(A); m2 = d.sum()
    H = 0.5*(m2*R + (R@d)[None, :] - (R@d)[:, None])   # H[x,y] = E_x T_y
    return (1/(1-ev[:-1])).sum(), 1/(1-ev[-2]), max(H.max(), H.T.max())

def join(a, mid, b, left, right):
    """clique K_a, middle graph mid, clique K_b (b may be 0); left/right = ends in mid for a matching"""
    h = mid.number_of_nodes(); n = a+h+b; A = np.zeros((n, n))
    A[:a, :a] = 1; A[a+h:, a+h:] = 1; np.fill_diagonal(A, 0)
    for u, v in mid.edges: A[a+u, a+v] = A[a+v, a+u] = 1
    for i, u in enumerate(left): A[i, a+u] = A[a+u, i] = 1
    if b:
        for i, u in enumerate(right): A[a+h+i, a+u] = A[a+u, a+h+i] = 1
    return A

def prism(k, L):
    g = nx.Graph(); g.add_nodes_from(range(k*L))
    for l in range(L):
        for i in range(k):
            for j in range(i): g.add_edge(k*l+i, k*l+j)
            if l: g.add_edge(k*l+i, k*(l-1)+i)
    return g, list(range(k)), list(range(k*(L-1), k*L))

def triangles(a, L, b):
    """K_a and K_b (or a last vertex, b = 1) joined by a chain of L triangles with common vertices"""
    n = a + (L-1) + L + b; A = np.zeros((n, n)); A[:a, :a] = 1; A[n-b:, n-b:] = 1; np.fill_diagonal(A, 0)
    sp = [0] + list(range(a, a+L-1)) + [n-1]
    for i in range(L):
        t = a+L-1+i
        for u, v in ((sp[i], sp[i+1]), (sp[i], t), (sp[i+1], t)): A[u, v] = A[v, u] = 1
    return A

print("families: value divided by the claimed leading term")
print("  n     class          K      relax   hitting")
for n in (300, 600, 1200, 1800):
    for k in (1, 2, 3, 4):
        L = round(n/3/k); a = (n-k*L)//2; g, l, r = prism(k, L)
        K, t, _ = stats(join(a, g, n-k*L-a, l, r))
        H = stats(join(n-k*L, g, 0, l, r))[2]
        print(f"{n:5d}  {k}-connected  {K*54*k*k/n**3:.4f}  {t*54*k*k/n**3:.4f}  {H*27*k*k/4/n**3:.4f}")
    L = round(n/6); a = (n-2*L+1)//2
    K, t, _ = stats(triangles(a, L, n-2*L+1-a)); H = stats(triangles(n-2*L, L, 1))[2]
    print(f"{n:5d}  bridgeless   {K*162/n**3:.4f}  {t*162/n**3:.4f}  {H*81/4/n**3:.4f}")

print("all graphs with 3 to 7 vertices: largest R*k^2/(h+k-2) over k-connected graphs, largest 3R/(h-1) over bridgeless graphs (claim: all <= 1)")
from networkx.generators.atlas import graph_atlas_g
best = {}; cnt = {}
for g in graph_atlas_g():
    h = g.number_of_nodes()
    if h < 3 or not nx.is_connected(g): continue
    Rm = resistance(nx.to_numpy_array(g)).max(); k = nx.node_connectivity(g)
    keys = [(h, f"{j}-connected", Rm*j*j/(h+j-2)) for j in range(1, k+1)]
    if not nx.has_bridges(g): keys.append((h, "bridgeless", 3*Rm/(h-1)))
    for a, b, v in keys: best[a, b] = max(best.get((a, b), 0), v); cnt[a, b] = cnt.get((a, b), 0)+1
for a, b in sorted(best): print(a, b, cnt[a, b], round(best[a, b], 6))
