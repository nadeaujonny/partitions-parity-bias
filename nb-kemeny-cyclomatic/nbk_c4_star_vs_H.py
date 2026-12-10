#!/usr/bin/env python3
"""
Cyclomatic number 4: the cycle star is NOT the maximizer of K_E^nb for large n.
Uses the kernel polynomials of nbk_c3.py.  Run:  python3 nbk_c4_star_vs_H.py   (~1 min)

1. Enumerates the 111 kernels of cyclomatic number 4 (degree-sequence fill; checked to give
   the same 15 kernels as nbk_c3.enum_kernels for c = 3) and their leading constants alpha.
2. Compares, for n = 13..60, the best cycle star (centre of degree 4, four pendant cycles)
   with the best H-shaped cycle tree (two adjacent degree-3 centres, two pendant cycles each),
   both with all connecting paths of length 1, over all loop-length choices.
"""
from fractions import Fraction as F
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbk_c3 import kernel_quadratic, eval_Q, sym_matrix, simplex_max, enum_kernels

def enum_kernels_fast(c):
    out = set(); res = []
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
                    if not (j == V - 1 and deg[i] != ds[i]):
                        yield from rec(ci + 1, deg)
                    deg[i] -= 2 * k if i == j else k
                    if i != j: deg[j] -= k
                a.pop((i, j), None)
            for ed in rec(0, [0] * V):
                key = min(tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in ed))
                          for p in itertools.permutations(range(V)))
                if key not in out: out.add(key); res.append(list(key))
    return sorted(res)

def best_bridges1(d, n, c=4):
    ker = d["ker"]; m = n + c - 1
    loops = [e for e, (u, v) in enumerate(ker) if u == v]; others = [e for e in range(len(ker)) if e not in loops]
    s = m - len(others); best = None
    for comp in itertools.combinations_with_replacement(range(3, s + 1), len(loops)):
        if sum(comp) != s: continue
        for perm in set(itertools.permutations(comp)):
            L = [0] * len(ker)
            for e in others: L[e] = 1
            for e, l in zip(loops, perm): L[e] = l
            v = eval_Q(d["quad"], d["lin"], L)
            if best is None or v > best[0]: best = (v, tuple(L))
    return best

def main():
    assert sorted(map(tuple, enum_kernels_fast(3))) == sorted(map(tuple, enum_kernels(3)))
    kers = enum_kernels_fast(4); print("kernels with cyclomatic number 4:", len(kers)); assert len(kers) == 111
    D = []
    for k in kers:
        q, l = kernel_quadratic(k); a, arg = simplex_max(sym_matrix(q, len(k)))
        D.append(dict(ker=k, quad=q, lin=l, alpha=a))
    D.sort(key=lambda d: (-d["alpha"], d["ker"]))
    assert all(v == -1 for d in D for v in d["lin"].values())
    print("largest leading constants alpha (max of the quadratic part on the simplex):")
    for d in D[:8]:
        print(f"  {str(d['ker']):70s} {str(d['alpha']):>8s} = {float(d['alpha']):.6f}")
    H = D[0]; assert H["ker"] == [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (3, 4), (3, 5), (4, 4), (5, 5)] and H["alpha"] == F(79, 12)
    ST = next(d for d in D if d["ker"] == [(0, 0), (0, 1), (1, 2), (1, 3), (1, 4), (2, 2), (3, 3), (4, 4)])
    assert ST["alpha"] == F(13, 2) and all(d["alpha"] <= F(533, 81) for d in D[1:])
    print("H-shaped tree: alpha = 79/12 (unique maximum); cycle star: 13/2; all other kernels <= 533/81")
    print("\n n   best cycle star K      best H-tree K        winner")
    for n in range(13, 61):
        bs = best_bridges1(ST, n); bh = best_bridges1(H, n) if n >= 14 else None
        ks = bs[0] / (2 * (n + 3)); kh = bh[0] / (2 * (n + 3)) if bh else None
        w = "star" if kh is None or ks > kh else "H"
        print(f"{n:3d}  {float(ks):.6f} {str(bs[1]):24s} " + (f"{float(kh):.6f} {str(bh[1]):28s}" if bh else " " * 38) + w)

if __name__ == "__main__":
    main()
