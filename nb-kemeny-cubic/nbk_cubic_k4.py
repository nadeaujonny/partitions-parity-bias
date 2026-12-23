#!/usr/bin/env python3
"""Cubic constant of the nonbacktracking Kemeny constants: lower 1/297 (chain of K4's between two cliques), upper < 0.0578.
Exact checks of the crossing probability and waiting time, K_E of actual graphs, and the upper-bound function."""
from fractions import Fraction as F
import numpy as np, math
def graph(s, L):
    """K_s - bridge edge - K4 - ... - K4 - K_s; in each K4 the bridge edges sit at two different vertices"""
    ed = [(i, j) for i in range(s) for j in range(i)]; n = s; prev = 0; x = 0; first = None
    for _ in range(L):
        a, b, c, d = range(n, n + 4); n += 4; ed += [(prev, a), (a, b), (a, c), (a, d), (b, c), (b, d), (c, d)]; first = first if first is not None else a; prev = b
    y = n; ed += [(prev, y)] + [(n + i, n + j) for i in range(s) for j in range(i)]; return n + s, ed, x, first, prev, y
def arcs(n, ed):
    adj = [[] for _ in range(n)]
    for u, v in ed: adj[u].append(v); adj[v].append(u)
    A = [(u, v) for u in range(n) for v in adj[u]]; return adj, A, {a: i for i, a in enumerate(A)}
def solve(M, b):
    n = len(M); M = [r[:] + [x] for r, x in zip(M, b)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c]); M[c], M[p] = M[p], M[c]
        for r in range(c + 1, n):
            if M[r][c]: f = M[r][c] / M[c][c]; M[r] = [a - f * z for a, z in zip(M[r], M[c])]
    x = [F(0)] * n
    for i in range(n - 1, -1, -1): x[i] = (M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))) / M[i][i]
    return x
def hit(n, ed, start, stop_val, cost):
    """E of the value/cost collected from arc start until an arc in stop_val; exact"""
    adj, A, ix = arcs(n, ed); seen = [start]; pos = {start: 0}
    for a in seen:
        if a in stop_val: continue
        for w in adj[a[1]]:
            b = (a[1], w)
            if w != a[0] and b not in pos: pos[b] = len(seen); seen.append(b)
    N = len(seen); M = [[F(int(i == j)) for j in range(N)] for i in range(N)]; r = [F(0)] * N
    for a in seen:
        i = pos[a]
        if a in stop_val: r[i] = F(stop_val[a]); continue
        o = [(a[1], w) for w in adj[a[1]] if w != a[0]]; r[i] = F(cost)
        for b in o: M[i][pos[b]] -= F(1, len(o))
    return solve(M, r)[0]
for L in range(1, 6):
    n, ed, x, f, g, y = graph(3, L); p = hit(n, ed, (x, f), {(g, y): 1, (f, x): 0}, 0); assert p == F(11, 11 + 8 * L); print(f"L = {L}: crossing probability {p} = 11/(11+8L)")
for s in range(3, 7):
    n, ed, x, f, g, y = graph(s, 1); t = hit(n, ed, (f, x), {(x, f): 0}, 1); assert t == s * (s - 1) + 1; print(f"s = {s}: waiting time {t} = s(s-1)+1")
def KE(n, ed):
    adj, A, ix = arcs(n, ed); N = len(A); P = np.zeros((N, N))
    for (u, v), i in ix.items():
        o = [w for w in adj[v] if w != u]
        for w in o: P[i, ix[(v, w)]] = 1 / len(o)
    return np.trace(np.linalg.inv(np.eye(N) - P + 1 / N)) - 1
def tri(s, L):       # the previous record: path with a triangle at each of L-1 inner vertices
    n, ed = s, [(i, j) for i in range(s) for j in range(i)]; prev = 0
    for _ in range(L - 1): ed += [(prev, n), (n, n + 1), (n, n + 2), (n + 1, n + 2)]; prev = n; n += 3
    ed += [(prev, n)] + [(n + i, n + j) for i in range(s) for j in range(i)]; return n + s, ed
def lower(s, L): m = s * (s - 1) + 7 * L + 1; return 2 * F((s - 1) ** 2, 2 * m) ** 2 * F(8 * L, 11) * (s * s - s + 1)
print("K_E of actual graphs (float): new vs previous family at the same n")
for s, L4, L3 in ((12, 3, 5), (18, 6, 9), (24, 6, 9)):
    n, ed, *_ = graph(s, L4); k = KE(n, ed); n2, e2 = tri(s, L3); k2 = KE(n2, e2); assert k >= float(lower(s, L4)); print(f"  s = {s}: n = {n}, K = {k:.1f} (proved bound {float(lower(s, L4)):.1f}); previous n = {n2}, K = {k2:.1f}")
for N in (10 ** 3, 10 ** 5, 10 ** 7): s = N // 3; L = (N - 2 * s) // 4; n = 2 * s + 4 * L; print(f"  n = {n}: proved bound / n^3 = {float(lower(s, L) / n ** 3):.7f}   (1/297 = {1 / 297:.7f})")
# upper bound: K_E <= (sup_x B(x) + o(1)) n^3, B(x) = (1-x)^2/2 * 3x(1-x)/(3-x)  (x = fraction of vertices on a longest shortest path)
B = lambda x: 1.5 * x * (1 - x) ** 3 / (3 - x); xs = max((i / 10 ** 6 for i in range(1, 10 ** 6)), key=B); g = 3 - math.sqrt(6)
print(f"upper bound: max B = {B(xs):.6f} at x = {xs:.4f}; tail x > {g:.4f}: at most {(1 - g) ** 2 / 2 * 3 * g * (1 - g) / (3 - g):.6f}"); assert B(xs) < .0578
print("ALL CHECKS PASSED")
