#!/usr/bin/env python3
"""
Nonbacktracking Kemeny constant K_E^nb, cyclomatic number 5: the maximizer for every n >= 5.
(Open problem 2 of Li-Sun-Yang, arXiv:2612.12817, case c = 5.)  Run: python3 nbk_c5.py   (~10 min on 2 cores)

Kernel lemma (nbk_c3.py): on a fixed kernel H, 2mK = l^T A l - sum l, with l the path lengths and m = n + 4 = sum l.
All comparisons below are exact (Fraction / integer arithmetic); floats only pre-screen, with a margin.

 1. The 1,076 kernels, built by growing cubic multigraphs and contracting edges, up to isomorphism (canonical forms).
 2. For each kernel an exact upper bound of 2mK over real lengths >= the lower bounds (3 for loops, 1 otherwise):
    every KKT face gives a stationary point affine in t = m - sum(lb), so the bound is a maximum of quadratics in t.
    Connecting paths from which a unit can always be moved into a loop with gain are fixed at length 1 first.
 3. n = 5..14: brute force over all kernels and all simple length vectors.
 4. n = 15..1200: a lower bound by hill climbing; only kernels whose exact bound reaches it survive.
    n <= 26: brute force over the survivors. n >= 27: -Q is strongly convex on sum-zero vectors with an exact constant lam,
    so any vector as good as the incumbent v lies within 2 sqrt((bound - v)/lam) of it; that ball is scanned completely.
 5. n > 1200: integer rounding costs D_5 at most 4*Lam; D_5 minus that beats every piece of every other kernel.
 6. Uniqueness: all maximizing length vectors are equivalent under kernel automorphisms.
 7. Direct check from the transition matrix of the actual graphs on both sides of each change.
"""
import itertools, math, os, sys, time
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np
C1, NTOP = 4, 1200                      # m = n + C1

# ---------------------------------------------------------------- 1. kernels
def canon(V, ed):
    M = [[0] * V for _ in range(V)]
    for a, b in ed:
        if a == b: M[a][a] += 1
        else: M[a][b] += 1; M[b][a] += 1
    def refine(col):
        while True:
            sig = [(col[v], tuple(sorted((col[w], M[v][w]) for w in range(V) if w != v and M[v][w]))) for v in range(V)]
            pos = {s: i for i, s in enumerate(sorted(set(sig)))}; new = [pos[s] for s in sig]
            if len(pos) == len(set(col)): return new
            col = new
    best = [None]
    def search(col):
        cells = {}
        for v, c in enumerate(col): cells.setdefault(c, []).append(v)
        ns = [c for c in sorted(cells) if len(cells[c]) > 1]
        if not ns:
            o = sorted(range(V), key=lambda v: col[v]); cert = tuple(M[o[i]][o[j]] for i in range(V) for j in range(i, V))
            if best[0] is None or cert < best[0]: best[0] = cert
            return
        for v in cells[ns[0]]: search(refine([2 * x + (1 if x == ns[0] and u != v else 0) for u, x in enumerate(col)]))
    search(refine([(M[v][v], sum(M[v][w] for w in range(V) if w != v)) for v in range(V)])); return (V, best[0])

def cubic(c):
    if c == 2: return {canon(V, e): (V, e) for V, e in ((2, [(0, 1)] * 3), (2, [(0, 0), (0, 1), (1, 1)]))}
    out = {}
    def put(V, e): out.setdefault(canon(V, e), (V, e))
    for V, ed in cubic(c - 1).values():
        a, b = V, V + 1
        for i, (u, v) in enumerate(ed):
            rest = ed[:i] + ed[i + 1:]
            put(V + 2, rest + [(u, a), (a, v), (a, b), (b, b)]); put(V + 2, rest + [(u, a), (a, b), (a, b), (b, v)])
            for j in range(i):
                x, y = ed[j]; put(V + 2, [e for k, e in enumerate(ed) if k not in (i, j)] + [(u, a), (a, v), (x, b), (b, y), (a, b)])
    return out

def kernels(c):
    level = cubic(c); allk = {}
    while level:
        allk.update(level); nxt = {}
        for V, ed in level.values():
            for i, (u, v) in enumerate(ed):
                if u == v: continue
                lo, hi = min(u, v), max(u, v); f = lambda x: lo if x == hi else (x - 1 if x > hi else x)
                e2 = [(f(p), f(q)) for k, (p, q) in enumerate(ed) if k != i]; nxt.setdefault(canon(V - 1, e2), (V - 1, e2))
        level = nxt
    return [sorted(tuple(sorted(e)) for e in allk[k][1]) for k in sorted(allk)]

# ---------------------------------------------------------------- 2. exact bounds
def bareiss(M, n):
    """fraction-free Gauss-Jordan on an integer n x (n+r) matrix: (det, rows), solution rows[i][n:]/det; None if singular"""
    M = [r[:] for r in M]; prev = 1
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None: return None
        M[c], M[p] = M[p], M[c]; pv = M[c][c]; rc = M[c]
        for r in range(n):
            if r != c: f = M[r][c]; M[r] = [(pv * a - f * b) // prev for a, b in zip(M[r], rc)]
        prev = pv
    return prev, M

def quad(ker):
    D = [x for e, (u, v) in enumerate(ker) for x in ((e, u, v), (e, v, u))]; nd = len(D); E = len(ker); T = [[F(0)] * nd for _ in range(nd)]
    for i, (e, t, h) in enumerate(D):
        nx = [j for j in range(nd) if D[j][1] == h and j != (i ^ 1)]
        for j in nx: T[i][j] += F(1, len(nx))
    den = math.lcm(*(x.denominator for r in T for x in r)); A = [[F(0)] * E for _ in range(E)]
    for (e, t, h) in D: A[e][e] += F(1, 2)
    for Y in range(1, nd):
        S = [i for i in range(nd) if i != Y]; n = len(S)
        d, R = bareiss([[int(den * (int(a == b) - T[b][a])) for b in S] + [den * int(a == 0)] for a in S], n)
        for z, Z in enumerate(S): v = F(R[z][n], d) / 2; A[D[Y][0]][D[Z][0]] += v; A[D[Z][0]][D[Y][0]] += v
    return A

def reducible(ker, A):
    """paths b with a loop L such that Q(l + e_L - e_b) > Q(l) for every admissible l with l_b >= 2"""
    E = len(ker); red = []
    for b in range(E):
        if ker[b][0] == ker[b][1]: continue
        for L in range(E):
            if ker[L][0] != ker[L][1]: continue
            co = [2 * (A[e][L] - A[e][b]) for e in range(E)]; k = A[L][L] + A[b][b] - 2 * A[L][b]
            lb = [3 if u == v else 1 for u, v in ker]; lb[b] = 2
            if all(x >= 0 for x in co) and sum(x * y for x, y in zip(co, lb)) + k > 0: red.append(b); break
    return red

def build(ker):
    A = quad(ker); E = len(ker); lb = [3 if u == v else 1 for u, v in ker]; red = reducible(ker, A); free = [e for e in range(E) if e not in red]
    Q0 = sum(A[e][f] * lb[e] * lb[f] for e in range(E) for f in range(E)) - sum(lb); h = [2 * sum(A[e][f] * lb[f] for f in range(E)) - 1 for e in range(E)]
    den = math.lcm(*(x.denominator for r in A for x in r), *(x.denominator for x in h)); Ai = [[int(2 * den * x) for x in r] for r in A]; hi = [int(den * x) for x in h]; P = []
    for r in range(1, len(free) + 1):
        for S in itertools.combinations(free, r):
            s = bareiss([[Ai[i][j] for j in S] + [-1, -hi[i], 0] for i in S] + [[1] * r + [0, 0, 1]], r + 1)
            if s is None: continue              # a singular face attains its maximum on a subface
            d, R = s
            if d < 0: d = -d; R = [[-x for x in w] for w in R]
            lo, up, ok = F(0), None, True
            for i in range(r):
                a, b = R[i][r + 1], R[i][r + 2]
                if b > 0: lo = max(lo, F(-a, b))
                elif b < 0: up = F(-a, b) if up is None else min(up, F(-a, b))
                elif a < 0: ok = False; break
            if not ok or (up is not None and up < lo): continue
            mu0, mu1 = F(R[r][r + 1], d * den), F(R[r][r + 2], d * den)
            h0 = F(sum(hi[e] * R[i][r + 1] for i, e in enumerate(S)), d * den); h1 = F(sum(hi[e] * R[i][r + 2] for i, e in enumerate(S)), d * den)
            P.append((lo, up, mu1 / 2, (h1 + mu0) / 2, Q0 + h0 / 2))
    qd = math.lcm(*(x.denominator for r in A for x in r)); par = {}
    for e, (u, v) in enumerate(ker):
        if u != v: par.setdefault((u, v), []).append(e)
    return dict(ker=ker, A=A, lbs=sum(lb), lb=np.array(lb), red=red, free=free, P=P, den=qd, Ai=np.array([[int(x * qd) for x in r] for r in A], dtype=np.int64),
                grp=[g for g in par.values() if len(g) > 1], lam=None, p=np.array([[float(x[0]), np.inf if x[1] is None else float(x[1]), float(x[2]), float(x[3]), float(x[4])] for x in P]).reshape(-1, 5))

def bound(d, m):
    t = m - d["lbs"]; return None if t < 0 else max(a * t * t + b * t + c for lo, up, a, b, c in d["P"] if t >= lo and (up is None or t <= up))
def fbound(d, m):
    t = m - d["lbs"]
    if t < 0: return -1.0
    p = d["p"]; ok = (p[:, 0] <= t + 1e-9) & (p[:, 1] >= t - 1e-9); return float((p[ok, 2] * t * t + p[ok, 3] * t + p[ok, 4]).max())

# ---------------------------------------------------------------- 3./4. integer maxima
def qv(d, Z): return ((Z @ d["Ai"]) * Z).sum(1)
def simple(d, Z):      # simple subdivision <=> loops >= 3 and at most one path of length 1 in each parallel class
    ok = (Z >= d["lb"]).all(1)
    for g in d["grp"]: ok &= (Z[:, g] == 1).sum(1) <= 1
    return ok
def best_rows(d, m, Z):
    Z = Z[simple(d, Z)]
    if len(Z) == 0: return None
    q = qv(d, Z); x = int(q.max()); return F(x, d["den"]) - m, [tuple(int(a) for a in z) for z in Z[q == x]]
def brute(d, m):
    E = len(d["lb"]); t = m - d["lbs"]; best = None
    if t < 0: return None
    it = itertools.combinations(range(t + E - 1), E - 1)
    while True:
        ch = list(itertools.islice(it, 200000))
        if not ch: return best
        Cc = np.array(ch, dtype=np.int64).reshape(len(ch), E - 1)
        b = best_rows(d, m, np.diff(np.c_[-np.ones(len(Cc), int), Cc, np.full(len(Cc), t + E - 1)], axis=1) - 1 + d["lb"])
        if b and (best is None or b[0] > best[0]): best = b
        elif b and b[0] == best[0]: best = (best[0], best[1] + b[1])
def climb(d, m, warm=None):
    L = d["lb"].copy(); E = len(L)
    for g in d["grp"]: L[g[1:]] = 2
    if m < L.sum(): return None
    if warm is not None and warm.sum() <= m: L = warm.copy()
    while L.sum() < m:
        r = m - L.sum(); s = 1 if r < 12 else r // 6; Z = L + s * np.eye(E, dtype=int); L = Z[int(qv(d, Z).argmax())]
    mv = np.array([[(k == b) - (k == a) for k in range(E)] for a in range(E) for b in range(E) if a != b]); v = int(L @ d["Ai"] @ L)
    while True:
        Z = L + mv; Z = Z[simple(d, Z)]
        if len(Z) == 0: break
        q = qv(d, Z); j = int(q.argmax())
        if q[j] <= v: break
        v = int(q[j]); L = Z[j]
    return F(v, d["den"]) - m, L
def posdef(M):
    n = len(M); A = [r[:] for r in M]
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n): A[i][j] -= f * A[k][j]
    return True
def ball(d, m, v, L):
    fr = d["free"]; A = d["A"]
    if d["lam"] is None:
        l = fr[-1]; n = len(fr) - 1; G = [[A[i][j] - A[i][l] - A[l][j] + A[l][l] for j in fr[:-1]] for i in fr[:-1]]; x = F(4)
        while not posdef([[-G[i][j] - x * (1 + (i == j)) for j in range(n)] for i in range(n)]): x /= 2; assert x > F(1, 1024), "not concave"
        d["lam"] = x
    assert all(L[e] == 1 for e in d["red"])
    r2 = math.floor(4 * (bound(d, m) - v) / d["lam"]); R = math.isqrt(r2); pts = [()]
    for _ in fr[:-1]: pts = [p + (x,) for p in pts for x in range(-R, R + 1) if sum(y * y for y in p) + x * x <= r2]
    X = np.array(pts); X = np.c_[X, -X.sum(1)]; X = X[(X ** 2).sum(1) <= r2]; Z = np.tile(L, (len(X), 1)); Z[:, fr] += X; return best_rows(d, m, Z)
def orbits(ker, args):
    """number of length vectors up to automorphisms of the kernel"""
    V = 1 + max(max(e) for e in ker); key = sorted(ker); auts = [p for p in itertools.permutations(range(V)) if sorted(tuple(sorted((p[u], p[v]))) for u, v in ker) == key]
    return len({min(tuple(sorted((tuple(sorted((p[u], p[v]))), l) for (u, v), l in zip(ker, a))) for p in auts) for a in args})

# ---------------------------------------------------------------- 7. direct check
def graph(ker, L):
    n = 1 + max(max(e) for e in ker); ed = []
    for (u, v), l in zip(ker, L): p = [u] + list(range(n, n + l - 1)) + [v]; n += l - 1; ed += list(zip(p, p[1:]))
    return n, ed
def K_direct(n, ed):
    adj = [[] for _ in range(n)]
    for u, v in ed: adj[u].append(v); adj[v].append(u)
    ix = {a: i for i, a in enumerate((u, v) for u in range(n) for v in adj[u])}; N = len(ix); assert N == 2 * len(ed); P = np.zeros((N, N))
    for (u, v), i in ix.items():
        o = [w for w in adj[v] if w != u]
        for w in o: P[i, ix[(v, w)]] = 1 / len(o)
    return np.trace(np.linalg.inv(np.eye(N) - P + 1 / N)) - 1

NAMES = {"star": [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)], "triangle chain T3": [(0, 0), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3), (2, 2), (3, 3), (4, 4)],
         "two triangles + three long cycles": [(0, 0), (0, 1), (0, 5), (1, 1), (1, 4), (2, 2), (2, 5), (3, 3), (3, 5), (4, 4)], "D_5": [(0, 0), (0, 5), (0, 6), (1, 1), (1, 6), (2, 2), (2, 6), (3, 3), (3, 5), (4, 4), (4, 5)]}
def main():
    T0 = time.time(); assert [len(kernels(c)) for c in (3, 4)] == [15, 111]; ks = kernels(5); assert len(ks) == 1076
    with Pool() as pool: D = pool.map(build, ks, chunksize=4)
    cid = {canon(1 + max(map(max, v)), v): k for k, v in NAMES.items()}; name = [cid.get(canon(1 + max(map(max, d["ker"])), d["ker"]), f"kernel {d['ker']}") for d in D]
    print(f"Steps 1-2: 1076 kernels, exact bounds ({time.time() - T0:.0f} s)", flush=True); W = {}; warm = {}; mult = 0
    for n in range(5, NTOP + 1):
        m = n + C1; cand = []
        if n <= 14: cand = [(b[0], k, b[1]) for k, d in enumerate(D) for b in [brute(d, m)] if b]; sv = range(len(D))
        else:
            r = sorted(((fbound(d, m), k) for k, d in enumerate(D)), reverse=True); LB = None; got = 0
            for x, k in r:
                if got >= (40 if n < 30 else 8): break
                o = climb(D[k], m, warm.get(k))
                if o: got += 1; warm[k] = o[1]; LB = o[0] if LB is None else max(LB, o[0])
            sv = [k for x, k in itertools.takewhile(lambda z: z[0] >= float(LB) - 1e-3, r) if bound(D[k], m) >= LB]
            for k in sv:
                if n <= 26: b = brute(D[k], m)
                else: o = climb(D[k], m, warm.get(k)); b = ball(D[k], m, *o)
                if b: cand.append((b[0], k, b[1]))
            assert max(c[0] for c in cand) >= LB
        top = max(c[0] for c in cand); w = [(k, a) for x, k, a in cand if x == top]; W[n] = (top, w, sum(orbits(D[k]["ker"], a) for k, a in w), len(sv))
    prev = None
    for n in range(5, NTOP + 1):
        top, w, u, s = W[n]; key = tuple(name[k] for k, _ in w)
        if key != prev: print(f"  n = {n}: " + "; ".join(f"{name[k]}, lengths {a[0]}" for k, a in w) + f"; K = {top / (2 * (n + C1))} ~ {float(top / (2 * (n + C1))):.6f}", flush=True)
        prev = key
    nu = [n for n in W if W[n][2] != 1]; print(f"Steps 3-4, 6: exact maxima for n = 5..{NTOP}; more than one maximizing graph at n = {nu if nu else 'none'}; only one kernel survives the bound for all n >= {1 + max(n for n in W if W[n][3] > 1)} ({time.time() - T0:.0f} s)")
    i5 = name.index("D_5"); d = D[i5]; p = max((q for q in d["P"] if q[1] is None), key=lambda q: q[2]); Lam = max(sum(abs(x) for x in r) for r in d["A"]); m0 = NTOP + 1 + C1; assert p[2] == F(85, 12) and p[0] <= m0 - d["lbs"]
    for k, e in enumerate(D):
        if k == i5: continue
        for lo, up, a, b, c in e["P"]:
            x0 = max(F(m0), lo + e["lbs"]); x1 = None if up is None else up + e["lbs"]
            if x1 is not None and x1 < x0: continue
            f = lambda m: p[2] * (m - d["lbs"]) ** 2 + p[3] * (m - d["lbs"]) + p[4] - 4 * Lam - (a * (m - e["lbs"]) ** 2 + b * (m - e["lbs"]) + c)
            a2 = p[2] - a; a1 = f(F(1)) - f(F(0)) - a2; pts = [x0] + ([x1] if x1 is not None else []); assert x1 is not None or a2 > 0 or (a2 == 0 and a1 >= 0)
            if a2 > 0 and -a1 / (2 * a2) > x0 and (x1 is None or -a1 / (2 * a2) < x1): pts.append(-a1 / (2 * a2))
            assert all(f(x) > 0 for x in pts), (e["ker"], x0)
    print(f"Step 5: D_5 beats every other kernel for all n > {NTOP}")
    for n in [5, 8, 12, 15, 16, 19, 20, 63, 64, 202, 203]:
        top, w, _, _ = W[n]; nn, ed = graph(D[w[0][0]]["ker"], w[0][1][0]); assert nn == n and abs(K_direct(nn, ed) - float(top / (2 * (n + C1)))) < 1e-7
    for n, a, b in ((19, "star", "triangle chain T3"), (20, "triangle chain T3", "star"), (63, "triangle chain T3", "two triangles + three long cycles"), (64, "two triangles + three long cycles", "triangle chain T3"), (202, "two triangles + three long cycles", "D_5"), (203, "D_5", "two triangles + three long cycles")):
        v = [K_direct(*graph(D[name.index(x)]["ker"], climb(D[name.index(x)], n + C1)[1])) for x in (a, b)]; print(f"  direct, n = {n}: {a} {v[0]:.6f} > {b} {v[1]:.6f}"); assert v[0] > v[1] + 1e-6
    print(f"Step 7: transition-matrix values agree\nALL CHECKS PASSED ({time.time() - T0:.0f} s)")
if __name__ == "__main__": main()
