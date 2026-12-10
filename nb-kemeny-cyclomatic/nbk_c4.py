#!/usr/bin/env python3
"""
Nonbacktracking Kemeny constant K_E^nb, cyclomatic number 4: the maximizer for every n >= 7.
(Open problem 2 of Li-Sun-Yang, arXiv:2612.12817, case c = 4.)   Run: python3 nbk_c4.py  (~11 min)

Uses the kernel lemma of nbk_c3.py: on a fixed kernel H, 2m*K = Q_H(l), quadratic in the path lengths.

 1. 111 kernels; leading constants alpha (H-tree 79/12 unique max; cycle star 13/2).
 2. Star and H kernels: exchange identities force every connecting path to length 1; closed forms
      star:  2mK = 7 s^2 - 2 sum L^2 + 37 s + 40                         (s = n - 1)
      H:     2mK = 20/3 s^2 - 5/3 sum L^2 + 4/3 P R + 47 s + 191/3      (s = n - 2; P, R = cycle totals
             at the two centres), checked against exact search.
 3. Star vs H: star larger for 14 <= n <= 43, H for all n >= 44.
 4. (a) every other kernel: exact piecewise-quadratic continuous bound (KKT on every face, affine in the
        total length), per n for 13 <= n <= 600 and by exact quadratic analysis beyond;
    (b) three kernels escape (a) on finite windows; there, connecting paths are fixed by exchange identities
        and the exact integer maximum is found in a box around the constrained real optimum whose radius is
        proved sufficient by an exact strong-concavity bound;
    (c) the winner for every n = 13..600 (beyond: H).
 5. n = 7..14: exact maxima by enumeration over all 111 kernels.
Result: star (13..31), triangle-spacer kernels (32..521 with a tie at 33), H-tree (522 and >= 524), with
523 going back to the triangle kernel; see c4_proof_output.txt.
"""
import itertools, math, os, sys, time
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbk_c3 import kernel_quadratic, eval_Q, sym_matrix, simplex_max, solve_or_none, subdivide, is_simple
from nbk_c4_star_vs_H import enum_kernels_fast

N0 = 600

def exchange(d, frm, to):
    E = len(d["ker"]); A = sym_matrix(d["quad"], E); g = [d["lin"].get(e, F(0)) for e in range(E)]
    v = [F(0)] * E; v[to] += 1; v[frm] -= 1
    coef = [2 * sum(A[e][f] * v[f] for f in range(E)) for e in range(E)]
    const = sum(A[e][f] * v[e] * v[f] for e in range(E) for f in range(E)) + sum(g[e] * v[e] for e in range(E))
    return coef, const

def reducible_edges(d):
    """non-loop edges e for which moving one unit from e (when l_e >= 2) into some loop strictly increases Q
    for every admissible length vector: all coefficients >= 0 and positive at the lower bounds."""
    ker = d["ker"]; loops = [e for e, (u, v) in enumerate(ker) if u == v]; red = {}
    for b in range(len(ker)):
        if b in loops: continue
        for L in loops:
            coef, const = exchange(d, b, L)
            lb = [3 if u == v else 1 for (u, v) in ker]; lb[b] = 2
            if all(c >= 0 for c in coef) and sum(c * x for c, x in zip(coef, lb)) + const > 0:
                red[b] = L; break
    return red

def minsq(s, k):
    q, r = divmod(s, k); return (k - r) * q * q + r * (q + 1) * (q + 1)

def star_Q(n):
    s = n - 1; return F(7 * s * s - 2 * minsq(s, 4) + 37 * s + 40)

def H_Q(n):
    s = n - 2; best = None
    for P in range(6, s - 5):
        R = s - P
        v = F(20, 3) * s * s - F(5, 3) * (minsq(P, 2) + minsq(R, 2)) + F(4, 3) * P * R + 47 * s + F(191, 3)
        if best is None or v > best: best = v
    return best

def Qbest(n):
    h = H_Q(n); s = star_Q(n); return s if h is None else max(s, h)

def face_pieces(d):
    ker = d["ker"]; E = len(ker); lb = [3 if u == v else 1 for (u, v) in ker]
    A = sym_matrix(d["quad"], E); g = [d["lin"].get(e, F(0)) for e in range(E)]
    h = [2 * sum(A[e][f] * lb[f] for f in range(E)) + g[e] for e in range(E)]
    Q0 = eval_Q(d["quad"], d["lin"], lb); pieces = []
    for r in range(1, E + 1):
        for S in itertools.combinations(range(E), r):
            k = len(S)
            M = [[2 * A[S[i]][S[j]] for j in range(k)] + [F(-1)] for i in range(k)] + [[F(1)] * k + [F(0)]]
            s0 = solve_or_none(M, [-h[S[i]] for i in range(k)] + [F(0)])
            if s0 is None: continue
            s1 = solve_or_none(M, [-h[S[i]] for i in range(k)] + [F(1)])
            y0 = s0[:k]; y1 = [a - b for a, b in zip(s1[:k], s0[:k])]
            lo, hi, ok = F(0), None, True
            for a, b in zip(y0, y1):
                if b > 0: lo = max(lo, -a / b)
                elif b < 0: hi = -a / b if hi is None else min(hi, -a / b)
                elif a < 0: ok = False
            if not ok or (hi is not None and hi < lo): continue
            Y0 = [F(0)] * E; Y1 = [F(0)] * E
            for i, e in enumerate(S): Y0[e] = y0[i]; Y1[e] = y1[i]
            qa = sum(A[e][f] * Y1[e] * Y1[f] for e in range(E) for f in range(E))
            qb = 2 * sum(A[e][f] * Y0[e] * Y1[f] for e in range(E) for f in range(E)) + sum(h[e] * Y1[e] for e in range(E))
            qc = sum(A[e][f] * Y0[e] * Y0[f] for e in range(E) for f in range(E)) + sum(h[e] * Y0[e] for e in range(E)) + Q0
            pieces.append((lo, hi, qa, qb, qc))
    return sum(lb), pieces

def cmax_at(lbs, pieces, m):
    t = m - lbs
    if t < 0: return None
    best = None
    for lo, hi, a, b, c in pieces:
        if t >= lo and (hi is None or t <= hi):
            v = a * t * t + b * t + c
            if best is None or v > best: best = v
    return best

HLOW_C = F(191, 3) - F(25, 12) - F(1, 3)
def Hlow(m):   # lower bound for H_Q(m - 3): P = floor(s/2), balanced within sides; s = m - 5
    s = m - 5; return F(79, 12) * s * s + 47 * s + HLOW_C

def positive_on(a2, a1, a0, lo, hi):
    f = lambda x: a2 * x * x + a1 * x + a0
    if hi is None and (a2 < 0 or (a2 == 0 and a1 < 0)): return False
    pts = [lo] + ([hi] if hi is not None else [])
    if a2 > 0:
        v = -a1 / (2 * a2)
        if v > lo and (hi is None or v < hi): pts.append(v)
    return all(f(x) > 0 for x in pts)

def ldl_psd(M):
    n = len(M); A = [row[:] for row in M]
    for k in range(n):
        if A[k][k] < 0: return False
        if A[k][k] == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)): return False
            continue
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n): A[i][j] -= f * A[k][j]
    return True

class KernelInt:
    """exact integer max of Q over a kernel with the reducible edges fixed at 1 (valid by the exchange identities)"""
    def __init__(self, d):
        self.d = d; ker = d["ker"]; E = len(ker)
        self.red = reducible_edges(d); self.free = [e for e in range(E) if e not in self.red]
        self.lb = {e: (3 if ker[e][0] == ker[e][1] else 1) for e in range(E)}
        A = sym_matrix(d["quad"], E); g = [d["lin"].get(e, F(0)) for e in range(E)]
        fr = self.free; k = len(fr); last = fr[-1]; zs = fr[:-1]; T = {}
        for e in range(E):
            row = [F(0)] * (k + 1)
            if e in self.red: row[k] = F(1)
            elif e == last:
                for j in range(k - 1): row[j] = F(-1)
                row[k - 1] = F(1)
            else: row[zs.index(e)] = F(1)
            T[e] = row
        V = k + 1; Qm = [[F(0)] * V for _ in range(V)]
        for e in range(E):
            for f in range(E):
                if A[e][f] == 0: continue
                for p in range(V):
                    if T[e][p] == 0: continue
                    for q in range(V): Qm[p][q] += A[e][f] * T[e][p] * T[f][q]
        for e in range(E):
            for p in range(V):
                Qm[p][V - 1] += g[e] * T[e][p] / 2; Qm[V - 1][p] += g[e] * T[e][p] / 2
        self.Qm = Qm; self.k = k
        self.G = [[Qm[i][j] for j in range(k - 1)] for i in range(k - 1)]
        lam = F(1)
        while not ldl_psd([[-self.G[i][j] - (lam if i == j else 0) for j in range(k - 1)] for i in range(k - 1)]):
            lam /= 2; assert lam > F(1, 10 ** 6), "not concave"
        self.lam = lam      # Q(z*) - Q(z) >= lam |z - z*|^2 on the hyperplane
    def Q(self, z, S):
        v = list(z) + [S, 1]; return sum(self.Qm[i][j] * v[i] * v[j] for i in range(len(v)) for j in range(len(v)))
    def zstar(self, S):
        k = self.k; return solve_or_none(self.G, [-(self.Qm[i][k - 1] * S + self.Qm[i][k]) for i in range(k - 1)])
    def feasible(self, z, S):
        # simple subdivision  <=>  loops have length >= 3 and, among parallel non-loop kernel edges,
        # at most one has length 1 (checked against subdivide/is_simple in main)
        ker = self.d["ker"]; fr = self.free; x = dict(zip(fr[:-1], z)); x[fr[-1]] = S - sum(z)
        if any(x[e] < self.lb[e] for e in fr): return False
        full = [1 if e in self.red else x[e] for e in range(len(ker))]
        ones = {}
        for e, (u, v) in enumerate(ker):
            if u != v and full[e] == 1:
                if (u, v) in ones: return False
                ones[(u, v)] = 1
        return True
    def zcon(self, S):
        """exact maximizer of the (strictly concave) Q over the real region z_i >= lb, x_last = S - sum z >= lb:
        best feasible stationary point over all faces (every face = a set of active lower bounds)."""
        k = self.k; fr = self.free; lbv = [self.lb[e] for e in fr]
        b = [self.Qm[i][k - 1] * S + self.Qm[i][k] for i in range(k - 1)]
        best = None
        for r in range(0, k):
            for act in itertools.combinations(range(k), r):
                rows = []; rhs = []
                for j in act:
                    if j < k - 1:
                        rows.append([F(int(i == j)) for i in range(k - 1)]); rhs.append(F(lbv[j]))
                    else:
                        rows.append([F(1)] * (k - 1)); rhs.append(F(S - lbv[k - 1]))
                c = len(rows); n = k - 1 + c
                M = [[2 * self.G[i][j] for j in range(k - 1)] + [rows[q][i] for q in range(c)] for i in range(k - 1)]
                M += [rows[q] + [F(0)] * c for q in range(c)]
                sol = solve_or_none(M, [-2 * b[i] for i in range(k - 1)] + rhs)
                if sol is None: continue
                z = sol[:k - 1]
                if any(z[i] < lbv[i] for i in range(k - 1)) or S - sum(z) < lbv[k - 1]: continue
                v = self.Q(z, S)
                if best is None or v > best[0]: best = (v, z)
        return best
    def int_max(self, n):
        """exact integer max. With z_c the constrained real maximizer and Q strongly concave (curvature lam),
        Q(z) <= Q(z_c) - lam |z - z_c|^2 for every feasible z (first-order optimality at z_c), so after finding
        a feasible integer point of value v, every better point lies within radius sqrt((Q(z_c) - v)/lam)."""
        import numpy as np
        S = n + 3 - len(self.red); Qc, zc = self.zcon(S)
        k = self.k; fr = self.free; ker = self.d["ker"]; lbv = np.array([self.lb[e] for e in fr], dtype=np.int64)
        den = 1
        for row in self.Qm:
            for x in row: den = den * x.denominator // math.gcd(den, x.denominator)
        Qi = np.array([[int(x * den) for x in row] for row in self.Qm], dtype=np.int64)
        par = {}
        for e, (u, v) in enumerate(ker):
            if u != v: par.setdefault((u, v), []).append(e)
        groups = [g for g in par.values() if len(g) > 1]
        base = np.array([math.floor(x) for x in zc], dtype=np.int64)
        def scan(R):
            rng = np.arange(-R, R + 2, dtype=np.int64); best = None
            # chunk over the first coordinate to bound memory
            for a in rng:
                if k - 1 == 1: grid = np.array([[base[0] + a]], dtype=np.int64)
                else:
                    sub = np.stack(np.meshgrid(*([rng] * (k - 2)), indexing="ij"), -1).reshape(-1, k - 2) + base[1:]
                    grid = np.concatenate([np.full((len(sub), 1), base[0] + a, dtype=np.int64), sub], 1)
                X = np.concatenate([grid, (S - grid.sum(1))[:, None]], 1)
                ok = np.all(X >= lbv, 1)
                for g in groups:
                    cnt = np.zeros(len(X), dtype=np.int64)
                    for e in g:
                        cnt += (X[:, fr.index(e)] == 1) if e in fr else 1
                    ok &= cnt <= 1
                Z = grid[ok]
                if len(Z) == 0: continue
                Vv = np.concatenate([Z, np.full((len(Z), 1), S, dtype=np.int64), np.ones((len(Z), 1), dtype=np.int64)], 1)
                vals = ((Vv @ Qi) * Vv).sum(1)
                assert np.abs(Vv).max() < 10 ** 5 and np.abs(Qi).max() < 10 ** 6   # no int64 overflow
                j = int(np.argmax(vals)); v = int(vals[j])
                if best is None or v > best[0]: best = (v, [int(x) for x in X[ok][j]])
            if best is None: return None
            self.last_arg = dict(zip(fr, best[1])); return F(best[0], den)
        R = 1
        while True:
            best = scan(R)
            if best is None: R += 1; assert R < 60; continue
            rad = math.isqrt(int(math.ceil((Qc - best) / self.lam))) + 1
            if rad <= R: return best
            R = rad; assert R < 60, "radius too large"

def int_max_all(d, m):
    ker = d["ker"]; E = len(ker); lb = [3 if u == v else 1 for (u, v) in ker]; t = m - sum(lb)
    if t < 0: return None, None
    best = [None, None]
    def rec(i, rem, cur):
        if i == E - 1:
            L = cur + [lb[i] + rem]; n, ed = subdivide(ker, L)
            if not is_simple(n, ed): return
            v = eval_Q(d["quad"], d["lin"], L)
            if best[0] is None or v > best[0]: best[0], best[1] = v, L
            return
        for a in range(rem + 1): rec(i + 1, rem - a, cur + [lb[i] + a])
    rec(0, t, []); return best[0], best[1]

def main():
    T0 = time.time()
    kers = enum_kernels_fast(4); assert len(kers) == 111
    D = []
    for k in kers:
        q, l = kernel_quadratic(k); a, arg = simplex_max(sym_matrix(q, len(k)))
        D.append(dict(ker=k, quad=q, lin=l, alpha=a))
    D.sort(key=lambda d: (-d["alpha"], d["ker"]))
    assert all(v == -1 for d in D for v in d["lin"].values())
    Hk = [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (3, 4), (3, 5), (4, 4), (5, 5)]
    Sk = [(0, 0), (0, 1), (1, 2), (1, 3), (1, 4), (2, 2), (3, 3), (4, 4)]
    iH = next(i for i, d in enumerate(D) if d["ker"] == Hk); iS = next(i for i, d in enumerate(D) if d["ker"] == Sk)
    print(f"Step 1: 111 kernels; alpha(H) = {D[iH]['alpha']} (unique max), alpha(star) = {D[iS]['alpha']}")
    assert iH == 0 and D[iH]["alpha"] == F(79, 12) and D[iS]["alpha"] == F(13, 2)

    print("Step 2: exchange identities (connecting paths -> length 1)")
    for name, i in (("star", iS), ("H", iH)):
        red = reducible_edges(D[i]); nonloop = [e for e, (u, v) in enumerate(D[i]["ker"]) if u != v]
        assert sorted(red) == nonloop, (name, red)
        print(f"  {name}: every connecting path is reducible: {red}")
    for name, i, fn in (("star", iS, star_Q), ("H", iH, H_Q)):
        ki = KernelInt(D[i])
        for n in range(14, 80):
            assert ki.int_max(n) == fn(n), (name, n)
    print("  closed forms for star and H agree with the exact integer maximum, n = 14..79")

    print("Step 3: star vs H")
    flips = [n for n in range(14, 2001) if (H_Q(n) > star_Q(n)) != (n >= 44)]
    assert not flips
    # beyond 2000: H >= Hlow, star <= 7 s^2 - 2(s^2/4) + 37 s + 40 = 13/2 s^2 + 37 s + 40 (s = n-1)
    # star_Q(n) <= 13/2 s^2 + 37 s + 40 (sum L^2 >= s^2/4), H_Q(n) >= Hlow(n+3): the difference is a
    # quadratic in n (interpolated exactly from 3 values) that is positive on [2001, inf)
    Dq = lambda n: Hlow(F(n) + 3) - (F(13, 2) * (n - 1) ** 2 + 37 * (n - 1) + 40)
    d0, d1, d2 = Dq(0), Dq(1), Dq(2); a2 = (d2 - 2 * d1 + d0) / 2; a1 = d1 - d0 - a2; a0 = d0
    assert all(Dq(n) == a2 * n * n + a1 * n + a0 for n in (5, 77, 1234)) and a2 == F(1, 12)
    assert positive_on(a2, a1, a0, F(2001), None)
    print("  star > H for 14 <= n <= 43; H > star for 44 <= n <= 2000 (exact) and for all n > 2000 (leading terms)")

    print(f"Step 4a: continuous piecewise bounds, all other kernels, n = 13..{N0} exact, beyond analytically")
    PCS = [face_pieces(d) for d in D]
    QB = {n: Qbest(n) for n in range(13, N0 + 1)}
    escapes = {}
    for i, (lbs, pcs) in enumerate(PCS):
        if i in (iS, iH): continue
        for n in range(13, N0 + 1):
            cm = cmax_at(lbs, pcs, n + 3)
            if cm is not None and cm >= QB[n]: escapes.setdefault(i, []).append(n)
    assert all(Hlow(n + 3) <= H_Q(n) for n in range(14, N0 + 1))
    for i, (lbs, pcs) in enumerate(PCS):
        if i in (iS, iH): continue
        for lo, hi, a, b, c in pcs:
            mlo = max(F(N0 + 3), lo + lbs); mhi = None if hi is None else hi + lbs
            if mhi is not None and mhi < mlo: continue
            a2 = F(79, 12) - a; a1 = F(79, 12) * (-10) + 47 - (a * (-2 * lbs) + b)
            a0 = F(79, 12) * 25 - 47 * 5 + HLOW_C - (a * lbs * lbs - b * lbs + c)
            assert positive_on(a2, a1, a0, mlo, mhi), (i, lo, hi)
    print("  every piece of every other kernel lies strictly below H for all n >", N0)
    for i, ns in escapes.items():
        print(f"  continuous bound not enough for kernel {D[i]['ker']} (alpha {D[i]['alpha']}) at n = {ns[0]}..{ns[-1]} ({len(ns)} values)")

    print("Step 4b: exact integer maxima of the escaping kernels on their windows")
    import random
    random.seed(4)
    KI = {i: KernelInt(D[i]) for i in escapes}
    for i, ki in KI.items():
        ker = D[i]["ker"]
        for _ in range(300):   # fast simplicity test == full check
            S = random.randint(14, 40) + 3 - len(ki.red)
            z = [random.randint(0, 12) for _ in range(ki.k - 1)]
            x = dict(zip(ki.free[:-1], z)); x[ki.free[-1]] = S - sum(z)
            full = [1 if e in ki.red else x[e] for e in range(len(ker))]
            if any(full[e] < ki.lb[e] for e in range(len(ker))): continue
            nn, ed = subdivide(ker, full)
            assert ki.feasible(z, S) == is_simple(nn, ed)
        for n in (18, 24, 30):     # box search == brute force over all compositions
            S = n + 3 - len(ki.red); best = None
            def rec(j, rem, cur):
                nonlocal best
                if j == ki.k - 1:
                    if ki.feasible(cur, S):
                        v = ki.Q(cur, S)
                        if best is None or v > best: best = v
                    return
                for a in range(ki.lb[ki.free[j]], rem + 1): rec(j + 1, rem - a, cur + [a])
            rec(0, S, [])
            assert best == ki.int_max(n), (ker, n)
        print(f"  kernel {ker}: paths fixed at 1: {sorted(ki.red)}; curvature bound {ki.lam}")
    print("  box search validated against brute force (n = 18, 24, 30); fast simplicity test validated")
    print("Step 4c: the maximum for every n = 13..%d (star, H, and the escaping kernels computed exactly)" % N0)
    names = {iS: "cycle star", iH: "H-tree"}
    for j, i in enumerate(sorted(escapes)): names[i] = f"kernel {D[i]['ker']}"
    winners = {}
    for n in range(13, N0 + 1):
        vals = {iS: star_Q(n)}
        h = H_Q(n)
        if h is not None: vals[iH] = h
        args = {}
        for i, ki in KI.items():
            if n in escapes[i]:
                vals[i] = ki.int_max(n); args[i] = dict(ki.last_arg)
        top = max(vals.values()); winners[n] = ([i for i in vals if vals[i] == top], top, args)
    prev = None; start = 13
    for n in range(13, N0 + 2):
        cur = tuple(winners[n][0]) if n <= N0 else None
        if cur != prev and prev is not None:
            ex = winners[start]
            print(f"  n = {start}..{n - 1}: maximizer kernel(s): " + ", ".join(names[i] for i in prev)
                  + (f"  (e.g. n={start}: K = {ex[1] / (2 * (start + 3))}" + (f", free lengths {ex[2][prev[0]]}" if prev[0] in ex[2] else "") + ")"))
            start = n
        prev = cur
    print(f"  n > {N0}: H-tree (Steps 3 and 4a)")
    print("Step 5: small n (exact enumeration over all 111 kernels)")
    for n in range(7, 15):
        m = n + 3; res = []
        for i, d in enumerate(D):
            v, arg = int_max_all(d, m)
            if v is not None: res.append((v, i, arg))
        res.sort(key=lambda r: -r[0]); top = [r for r in res if r[0] == res[0][0]]
        print(f"  n={n:2d}: max K = {res[0][0] / (2 * m)} ~ {float(res[0][0] / (2 * m)):.6f}; " +
              "; ".join(f"kernel {D[r[1]]['ker']} lengths {r[2]}" for r in top))
        if n >= 13: assert res[0][0] == winners[n][1]
    print(f"ALL CHECKS PASSED ({time.time() - T0:.0f} s)")

if __name__ == "__main__":
    main()
