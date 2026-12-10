#!/usr/bin/env python3
"""
Cyclomatic number 5: enumerate all kernels (connected multigraphs with loops, min degree >= 3, cyclomatic
number 5) up to isomorphism, and compute each kernel's leading constant alpha (max of the quadratic part
of 2mK over the simplex of relative path lengths). Run: python3 nbk_c5_alpha.py  (~4 min)

Isomorphism: exact canonical form by colour refinement + individualization (checked: gives 15 and 111
kernels for c = 3, 4). alpha: floating point over all faces, then exact (Fraction) for the top kernels.
"""
import itertools, os, sys, time
import numpy as np
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbk_c3 import kernel_quadratic, sym_matrix, simplex_max

def canon(V, ed):
    M = [[0] * V for _ in range(V)]
    for a, b in ed:
        if a == b: M[a][a] += 1
        else: M[a][b] += 1; M[b][a] += 1
    def refine(col):
        while True:
            sig = [(col[v], tuple(sorted((col[w], M[v][w]) for w in range(V) if w != v and M[v][w]))) for v in range(V)]
            keys = sorted(set(sig)); new = [keys.index(s) for s in sig]
            if len(set(new)) == len(set(col)): return new
            col = new
    col0 = refine([(M[v][v], sum(M[v][w] for w in range(V) if w != v)) for v in range(V)])
    best = [None]
    def search(col):
        cells = {}
        for v, c in enumerate(col): cells.setdefault(c, []).append(v)
        nonsing = [c for c in sorted(cells) if len(cells[c]) > 1]
        if not nonsing:
            order = sorted(range(V), key=lambda v: col[v])
            cert = tuple(M[order[i]][order[j]] for i in range(V) for j in range(i, V))
            if best[0] is None or cert < best[0]: best[0] = cert
            return
        c = nonsing[0]
        for v in cells[c]:
            search(refine([2 * x + (1 if (x == c and u != v) else 0) for u, x in enumerate(col)]))
    search(col0)
    return (V, best[0])

def enum_kernels_canon(c):
    out = {}
    for V in range(1, 2 * (c - 1) + 1):
        E = V + c - 1
        def degseqs(k, rem, mx):
            if k == 0:
                if rem == 0: yield []
                return
            for d in range(min(mx, rem - 3 * (k - 1)), 2, -1):
                for rest in degseqs(k - 1, rem - d, d): yield [d] + rest
        for ds in degseqs(V, 2 * E, 2 * E):
            cells = [(i, j) for i in range(V) for j in range(i, V)]; a = {}
            def rec(ci, deg):
                if ci == len(cells):
                    if deg == ds:
                        ed = [p for p, k in a.items() for _ in range(k)]
                        seen = {0}; st = [0]
                        while st:
                            x = st.pop()
                            for u, v in ed:
                                for p, q in ((u, v), (v, u)):
                                    if p == x and q not in seen: seen.add(q); st.append(q)
                        if len(seen) == V: yield ed
                    return
                i, j = cells[ci]; ri = ds[i] - deg[i]; rj = ds[j] - deg[j]
                for k in range((ri // 2 if i == j else min(ri, rj)) + 1):
                    if k: a[(i, j)] = k
                    else: a.pop((i, j), None)
                    deg[i] += 2 * k if i == j else k
                    if i != j: deg[j] += k
                    if not (j == V - 1 and deg[i] != ds[i]): yield from rec(ci + 1, deg)
                    deg[i] -= 2 * k if i == j else k
                    if i != j: deg[j] -= k
                a.pop((i, j), None)
            for ed in rec(0, [0] * V):
                k = canon(V, ed)
                if k not in out: out[k] = list(ed)
    return list(out.values())

def kq_float(ker):
    D = []
    for e, (u, v) in enumerate(ker): D.append((e, u, v)); D.append((e, v, u))
    nd = len(D); T = np.zeros((nd, nd))
    for i, (e, t, h) in enumerate(D):
        nxt = [j for j, (e2, t2, h2) in enumerate(D) if t2 == h and j != (i ^ 1)]
        for j in nxt: T[i, j] += 1 / len(nxt)
    E = len(ker); A = np.zeros((E, E))
    for (e, t, h) in D: A[e, e] += 0.5
    for Y in range(1, nd):
        S = [i for i in range(nd) if i != Y]
        Nv = np.linalg.solve(np.eye(len(S)) - T[np.ix_(S, S)].T, np.array([1.0 if s == 0 else 0.0 for s in S]))
        for z, Z in enumerate(S):
            A[D[Y][0], D[Z][0]] += Nv[z] / 2; A[D[Z][0], D[Y][0]] += Nv[z] / 2
    return A

def smax(A):
    E = len(A); best = -1
    for r in range(1, E + 1):
        for S in itertools.combinations(range(E), r):
            k = len(S); M = np.zeros((k + 1, k + 1)); M[:k, :k] = A[np.ix_(S, S)]; M[:k, k] = -1; M[k, :k] = 1
            b = np.zeros(k + 1); b[k] = 1
            try: sol = np.linalg.solve(M, b)
            except np.linalg.LinAlgError: continue
            if np.all(sol[:k] > 1e-12) and sol[k] > best: best = sol[k]
    return best

def main():
    t0 = time.time()
    assert len(enum_kernels_canon(3)) == 15 and len(enum_kernels_canon(4)) == 111
    k5 = enum_kernels_canon(5); print(f"c = 5: {len(k5)} kernels ({time.time() - t0:.0f} s)")
    res = sorted(((smax(kq_float(k)), k) for k in k5), key=lambda r: -r[0])
    print("largest leading constants (float):")
    for a, k in res[:10]: print(f"  {a:.6f}  {k}")
    print("exact for the top 4 (weights of the maximizing direction; unlisted edges have weight 0):")
    for a, k in res[:4]:
        q, l = kernel_quadratic(k); ex, arg = simplex_max(sym_matrix(q, len(k)))
        print(f"  {ex} = {float(ex):.6f}  " + ", ".join(f"{k[e]}: {x}" for e, x in arg.items()) + f"  kernel {k}")
    print(f"done ({time.time() - t0:.0f} s)")

if __name__ == "__main__":
    main()
