"""Checks for the note `resistance-connectivity-degree.pdf`.
1. Lemma 1 (light vertices): linear programs at random positions, general and regular case.
2. Extremal graphs: degrees, edge-connectivity, resistance, algebraic connectivity.
3. The weighted-path inequality used for the relaxation time.
Everything here is floating point or small cases; the proofs are in the note."""
import itertools, numpy as np, networkx as nx
from scipy.optimize import linprog
rng = np.random.default_rng(7)

def P(l, d):            # general case: 1/Phi
    return l*max(.5, 1-l/d)
def G(u):               # regular case, P_reg = d G(l/d)
    return u*(1-u) if u <= .5 else .25+(u-.5)*(1.5-u)

G_ = G

def lp(p, l, regular):
    p = np.sort(p); k = len(p)
    c = np.r_[p**2, (1-p)**2, 1.]
    A, b, Ae, be = [], [], [], []
    for j in range(k+1):
        r = np.zeros(2*k+1); r[j:k] = -1; r[k:k+j] = -1; r[-1] = -1
        A.append(r); b.append(-l)
    for v in range(k):
        r = np.zeros(2*k+1); r[v] = r[k+v] = 1
        if regular: Ae.append(r); be.append(1.)
        else: A.append(-r); b.append(-1.)
    s = linprog(c, A_ub=np.array(A), b_ub=b, A_eq=np.array(Ae) if Ae else None,
                b_eq=be if be else None, method='highs')
    assert s.status == 0
    return s.fun

def test_lemma(N=20000):
    for reg in (False, True):
        w = 9
        for _ in range(N):
            k = rng.integers(0, 7); l = rng.uniform(.02, 1)
            p = rng.beta(2, 2, k)
            w = min(w, lp(p, l, reg)/(G(l) if reg else P(l, 1.)))
        # positions of the extremal configurations
        t = []
        for l in np.linspace(.05, 1, 39):
            q = [l] if l <= .5 else ([l-.5, .5] if reg else [.5])
            t.append(lp(np.array(q), l, reg)/(G(l) if reg else P(l, 1.)))
        print("Lemma 1", "regular" if reg else "general", "min ratio over", N, "random cases: %.6f" % w,
              " extremal positions: %.9f .. %.9f" % (min(t), max(t)))
        assert w > 1-1e-7 and max(t) < 1+1e-7

def clique(g, vs): g.add_edges_from(itertools.combinations(vs, 2))

def chain(d, l, k):
    """k cliques K_{d+1}; one vertex between consecutive cliques: max(l,d-l) edges back, l forward."""
    g = nx.Graph(); m = d+1; x = max(l, d-l)
    for i in range(k): clique(g, range(i*m, i*m+m))
    for i in range(k-1):
        g.add_edges_from((k*m+i, i*m+a) for a in range(m-x, m))
        g.add_edges_from((k*m+i, (i+1)*m+a) for a in range(l))
    return g

def regular_chain(d, l, k):
    """d and l even; l <= d/2 (one vertex per gap) or d/2+2 <= l <= d (two vertices per gap)."""
    assert d % 2 == 0 and l % 2 == 0
    g = nx.Graph(); m = d+1; N = k*m; h = d//2
    for i in range(k): clique(g, range(i*m, i*m+m))
    if l <= h: L = [("a", l)]; R = [("a", d-l)]
    else: L = [("a", l-h), ("b", h)]; R = [("a", d-(l-h)), ("b", h)]
    q = len(L)
    for i in range(k):
        # ports: attach edges cyclically over the first d vertices, left ones first
        port = []
        if i > 0: port += [N+q*(i-1)+j for j, (_, c) in enumerate(L) for _ in range(c)]
        if i < k-1: port += [N+q*i+j for j, (_, c) in enumerate(R) for _ in range(c)]
        need = [0]*m
        for t, v in enumerate(port):
            a = i*m+t % d
            assert not g.has_edge(v, a); g.add_edge(v, a); need[t % d] += 1
        # delete a subgraph of the clique with degrees `need` (0, 1 or 2)
        H = nx.havel_hakimi_graph(need)
        g.remove_edges_from((i*m+a, i*m+b) for a, b in H.edges())
    return g

def two_light_chain(l, k, closed=False):
    """Theorem on the next term: cliques of order l-1, two vertices between consecutive cliques (l even)."""
    q = l//2-1; g = nx.Graph()
    for i in range(k):
        clique(g, [(i, a) for a in range(l-1)])       # L = 0..q-1, middle = q, R = q+1..2q
        if i+1 < k or closed:
            for s in "uw":
                g.add_edges_from(((s, i), (i, a)) for a in range(q, 2*q+1))
                g.add_edges_from(((s, i), ((i+1) % k, a)) for a in range(q+1))
    return g

def test_two_light():
    for l in range(6, 21, 2):
        g = two_light_chain(l, 5, closed=True)
        assert min(x for _, x in g.degree()) == l and nx.edge_connectivity(g) == l
        r = []
        for k in (6, 7):
            G = nx.convert_node_labels_to_integers(two_light_chain(l, k), label_attribute="o")
            o = {v: x for x, v in nx.get_node_attributes(G, "o").items()}
            r.append(resistance(G, o[(0, 0)], o[(k-1, l-2)]))
        c = (l+1)/(r[1]-r[0])
        print("two-vertex chain: l = %2d, edge-connectivity %2d, vertices per ohm %.6f, (l^2-l+4)/2 = %d" % (l, l, c, (l*l-l+4)//2))
        assert abs(c-(l*l-l+4)/2) < 1e-6

def resistance(g, s, t):
    n = g.number_of_nodes(); L = nx.laplacian_matrix(g, nodelist=range(n)).toarray().astype(float)
    b = np.zeros(n); b[s] = 1; b[t] = -1
    x = np.linalg.solve(L+np.ones((n, n))/n, b); return x[s]-x[t]
def mu(g):
    n = g.number_of_nodes()
    return np.linalg.eigvalsh(nx.laplacian_matrix(g, nodelist=range(n)).toarray().astype(float))[1]

def test_graphs():
    print("graph      d   l   k     n  degrees  conn  R/((k-1)/P)  (n/d)/P/R   n^2 mu/(8 d P) for k=2")
    for f in (chain, regular_chain):
        for d in (8, 12, 20, 60, 200):
            for l in sorted({2, d//4//2*2, d//2//2*2, (3*d//4+1)//2*2, d}):
                if f is regular_chain and d//2 < l < d//2+2: continue
                p = P(l, d) if f is chain else d*G(l/d)
                k = 6 if d <= 60 else 4
                g = f(d, l, k); n = g.number_of_nodes(); deg = [x for _, x in g.degree()]
                assert min(deg) >= d and (f is chain or max(deg) == d)
                con = nx.edge_connectivity(g) if d <= 20 else None
                assert con in (None, l), (d, l, con)
                r = resistance(g, d, (k-1)*(d+1)+d)
                assert r >= (k-1)/p-1e-9
                g2 = f(d, l, 2); n2 = g2.number_of_nodes()
                print("%-8s %4d %3d %3d %5d  %3d-%3d  %4s  %9.4f  %9.4f  %9.4f" % (
                    "general" if f is chain else "regular", d, l, k, n, min(deg), max(deg), con,
                    r*p/(k-1), n/d/p/r, n2**2*mu(g2)/(8*d*p)))

def regular_chain_any(d, l, k):
    """Any parity (l even if d is even): cliques of order d+1 or d+2, chosen by parity."""
    assert d % 2 or l % 2 == 0
    full = d % 2 == 1 and l == d                        # then join the two gap vertices and add one direct edge
    if 2*l <= d: Lf = [l]; Rt = [d-l]                   # edges to the right / left clique of each gap vertex
    elif full: Lf = Rt = [d//2, d//2]
    else: Lf = [l-d//2, d//2]; Rt = [d-Lf[0], d-Lf[1]]
    g = nx.Graph(); q = len(Lf); start = 0; ends = []
    for i in range(k):
        port = []
        if i > 0: port += [("v", i-1, j) for j in range(q) for _ in range(Lf[j])]
        if i < k-1: port += [("v", i, j) for j in range(q) for _ in range(Rt[j])]
        if full: port += [("c", i-1, 0)]*(i > 0) + [None]*(i < k-1)
        N = d+1 if len(port) % 2 == 0 else d+2
        if d % 2 == 0: assert len(port) % 2 == 0
        need = [N-1-d]*N
        clique(g, [("c", i, a) for a in range(N)])
        for t, v in enumerate(port):
            a = t % (N-1); need[a] += 1
            if v is None: nxt = a
            else:
                if v[0] == "c": v = ("c", i-1, last)
                assert not g.has_edge(v, ("c", i, a)); g.add_edge(v, ("c", i, a))
        if full and i < k-1: last = nxt; g.add_edge(("v", i, 0), ("v", i, 1))
        g.remove_edges_from((("c", i, a), ("c", i, b)) for a, b in nx.havel_hakimi_graph(need).edges())
        ends.append(("c", i, N-1))
    return g, ends[0], ends[-1]

def test_parity():
    for d in (13, 14, 15, 81):
        for l in range(1 if d % 2 else 2, d+1, 1 if d % 2 else 2):
            if d == 81 and l not in (1, 3, 20, 40, 45, 60, 81): continue
            if 2*l > d and l-d//2 < 2: continue
            g, x, y = regular_chain_any(d, l, 4)
            assert set(v for _, v in g.degree()) == {d}
            if d < 20: assert nx.edge_connectivity(g) == l, (d, l, nx.edge_connectivity(g))
            else:
                G = nx.convert_node_labels_to_integers(g, label_attribute="o")
                o = {v: i for i, v in nx.get_node_attributes(G, "o").items()}
                print("parity: d = 81, l = %2d, n = %d, R*P/(k-1) = %.4f" % (l, len(G), resistance(G, o[x], o[y])*d*G_(l/d)/3))
    print("parity: regular graphs with edge-connectivity exactly l built for d = 13, 14, 15 and all possible l except l = floor(d/2)+1")

def matched_chain(d, kap, k, regular=False):
    """k cliques K_{d+1}, consecutive ones joined by kap disjoint edges (regular: kap and d even)"""
    g = nx.Graph(); m = d+1; need = [[0]*m for _ in range(k)]
    for i in range(k): clique(g, range(i*m, i*m+m))
    for i in range(k-1):
        for a in range(kap):
            b = (kap+a) % d if i > 0 else a             # right ports of clique i, after its left ports
            g.add_edge(i*m+b, (i+1)*m+a); need[i][b] += 1; need[i+1][a] += 1
    if regular:
        for i in range(k): g.remove_edges_from((i*m+a, i*m+b) for a, b in nx.havel_hakimi_graph(need[i]).edges())
    return g

def test_vertex():
    for reg in (False, True):
        for d, kap in [(8, 2), (8, 4), (8, 6), (12, 4), (12, 8), (12, 10), (100, 10), (100, 50), (100, 98)]:
            g = matched_chain(d, kap, 4, reg); deg = [x for _, x in g.degree()]
            assert min(deg) >= d and (not reg or max(deg) == d)
            if d <= 12: assert nx.node_connectivity(g) == kap
            R = resistance(g, d, 3*(d+1)+d); g2 = matched_chain(d, kap, 2, reg)
            print("vertex-connectivity: %s d %3d kappa %3d  R*kappa/3 = %.4f  n^2 mu/(8 d kappa), 2 cliques: %.4f" % (
                "regular" if reg else "general", d, kap, R*kap/3, (2*d+2)**2*mu(g2)/(8*d*kap)))

def test_path(N=200000):
    w = 0
    for _ in range(N):
        k = rng.integers(2, 9); m = 1+rng.exponential(rng.choice([.001, .1, 1]), k); rho = m.sum()
        c = np.cumsum(m)[:-1]
        B = np.minimum.outer(c, c)*(rho-np.maximum.outer(c, c))/rho
        w = max(w, np.linalg.eigvalsh(B)[-1]*8/rho**2)
    print("path inequality: largest ratio %.6f (must be <= 1)" % w); assert w <= 1+1e-9

if __name__ == "__main__":
    test_lemma(); test_graphs(); test_path(); test_two_light(); test_parity(); test_vertex()
