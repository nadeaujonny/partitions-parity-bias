#!/usr/bin/env python3
"""
Nonbacktracking Kemeny constant K_E^nb: maximizers among graphs with cyclomatic number 3.
(Open problem 2 of Li-Sun-Yang, arXiv:2612.12817, case c = 3.)

Everything is exact rational arithmetic (fractions.Fraction); numpy is used only for an
optional floating-point eigenvalue cross-check. Run:  python3 nbk_c3.py
Expected run time: well under a minute.

Steps
 1. Exact K_E^nb by matrix: K = tr((I - P + J/N)^{-1}) - 1 on the N = 2m arcs.
    Reproduces the paper's values K(K4 - e) = 301/30 and K(bowtie) = 49/4.
 2. Kernel lemma: for a fixed kernel H (multigraph with loops, min degree >= 3), every
    subdivision G with edge-path lengths l_e has 2m*K_E^nb(G) = Q_H(l), an explicit
    quadratic polynomial with rational coefficients. Q_H is computed from expected
    numbers of chain traversals of the walk on the kernel's darts, which do not depend on l.
    Checked against step 1 on random subdivisions of every kernel.
 3. The 15 kernels with cyclomatic number 3. For each: alpha_H = max of the quadratic part
    of Q_H over the simplex sum(x) = 1, x >= 0 (exact, by KKT face enumeration).
    Cycle-star kernel: 55/9; every other kernel: <= 6.
 4. For every non-star kernel and every m >= 12 (n >= 10): an exact upper bound on Q_H over
    all real l with l >= lower bounds and sum l = m lies strictly below S(m), the value of the
    balanced cycle star. For m below a threshold m0 this is the exact continuous maximum;
    for m >= m0 the bound alpha_H m^2 + lam_H m is used.
 5. Star kernel: moving one unit of length from a bridge into its own loop changes 2mK by
    2L_i + 4(L_j + L_k) + 4b_i + 4(b_j + b_k) - 1 > 0, so all bridges have length 1;
    then balanced loop lengths are optimal (coefficient of sum L_i^2 is -5/3 < 0).
 6. Small n (5..12): exact maximizers by integer enumeration over all kernels.
 7. Sanity check, c = 2: the same pipeline reproduces the paper's bicyclic theorem.
"""
from fractions import Fraction as F
import itertools, random, sys

# ---------------------------------------------------------------- exact linear algebra
def solve_or_none(A, b):
    n = len(A); M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]; pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]

def inv_trace(M):
    n = len(M); A = [list(row) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]; pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return sum(A[i][n + i] for i in range(n))

# ---------------------------------------------------------------- step 1: matrix method
def nb_matrix(n, edges):
    adj = {v: [] for v in range(n)}
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    arcs = [(u, v) for u in range(n) for v in adj[u]]
    idx = {a: i for i, a in enumerate(arcs)}; N = len(arcs)
    P = [[F(0)] * N for _ in range(N)]
    for (u, v), i in idx.items():
        outs = [w for w in adj[v] if w != u]
        for w in outs:
            P[i][idx[(v, w)]] += F(1, len(outs))
    return P, N

def K_matrix(n, edges):
    P, N = nb_matrix(n, edges)
    M = [[F(int(i == j)) - P[i][j] + F(1, N) for j in range(N)] for i in range(N)]
    return inv_trace(M) - 1

# ---------------------------------------------------------------- step 2: kernel polynomial
def kernel_quadratic(kernel):
    """2m*K = sum quad[(e,f)] l_e l_f + sum lin[e] l_e for every simple subdivision."""
    D = []
    for e, (u, v) in enumerate(kernel):
        D.append((e, u, v)); D.append((e, v, u))   # dart 2e: u->v, dart 2e+1: v->u
    nd = len(D); deg = {}
    for u, v in kernel:
        deg[u] = deg.get(u, 0) + 1; deg[v] = deg.get(v, 0) + 1
    T = [[F(0)] * nd for _ in range(nd)]
    for i, (e, t, h) in enumerate(D):
        nxt = [j for j, (e2, t2, h2) in enumerate(D) if t2 == h and j != (i ^ 1)]
        assert len(nxt) == deg[h] - 1
        for j in nxt:
            T[i][j] += F(1, len(nxt))
    X = 0; quad = {}; lin = {}
    def addq(e, f, c):
        k = (min(e, f), max(e, f)); quad[k] = quad.get(k, 0) + c
    for (e, t, h) in D:                      # sum over darts Y of l_Y(l_Y - 1)/2
        addq(e, e, F(1, 2)); lin[e] = lin.get(e, 0) - F(1, 2)
    for Y in range(nd):
        if Y == X:
            continue
        S = [i for i in range(nd) if i != Y]
        A = [[F(int(a == b)) - T[b][a] for b in S] for a in S]
        Nvec = solve_or_none(A, [F(int(a == X)) for a in S])
        for z, Z in enumerate(S):
            if Nvec[z] != 0:
                addq(D[Y][0], D[Z][0], Nvec[z])
    return quad, lin

def eval_Q(quad, lin, L):
    return sum(c * L[e] * L[f] for (e, f), c in quad.items()) + sum(c * L[e] for e, c in lin.items())

def subdivide(kernel, L):
    V = 1 + max(max(u, v) for u, v in kernel); n = V; edges = []
    for (u, v), l in zip(kernel, L):
        path = [u] + list(range(n, n + l - 1)) + [v]; n += l - 1
        edges += list(zip(path[:-1], path[1:]))
    return n, edges

def is_simple(n, edges):
    s = set()
    for u, v in edges:
        if u == v:
            return False
        k = (min(u, v), max(u, v))
        if k in s:
            return False
        s.add(k)
    return True

# ---------------------------------------------------------------- step 3: kernels, alpha
def enum_kernels(c):
    out = {}
    for V in range(1, 2 * (c - 1) + 1):
        E = V + c - 1
        pairs = [(i, j) for i in range(V) for j in range(i, V)]
        for ms in itertools.combinations_with_replacement(range(len(pairs)), E):
            ed = [pairs[k] for k in ms]; deg = [0] * V
            for u, v in ed:
                deg[u] += 1; deg[v] += 1
            if min(deg) < 3:
                continue
            seen = {0}; st = [0]
            while st:
                x = st.pop()
                for u, v in ed:
                    for a, b in ((u, v), (v, u)):
                        if a == x and b not in seen:
                            seen.add(b); st.append(b)
            if len(seen) < V:
                continue
            canon = min(tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in ed))
                        for p in itertools.permutations(range(V)))
            out[canon] = list(canon)
    return [out[k] for k in sorted(out)]

def sym_matrix(quad, E):
    A = [[F(0)] * E for _ in range(E)]
    for (e, f), c in quad.items():
        if e == f: A[e][e] += c
        else: A[e][f] += c / 2; A[f][e] += c / 2
    return A

def simplex_max(A):
    """max x^T A x over the simplex; global max is a KKT point in the relative interior of a
    face where the KKT system is nonsingular (singular faces attain their max on a subface)."""
    E = len(A); best = None; arg = None
    for r in range(1, E + 1):
        for S in itertools.combinations(range(E), r):
            k = len(S)
            M = [[A[S[i]][S[j]] for j in range(k)] + [F(-1)] for i in range(k)] + [[F(1)] * k + [F(0)]]
            sol = solve_or_none(M, [F(0)] * k + [F(1)])
            if sol is None:
                continue
            if all(x > 0 for x in sol[:k]) and (best is None or sol[k] > best):
                best = sol[k]; arg = dict(zip(S, sol[:k]))
    return best, arg

def lbs(ker):
    return [3 if u == v else 1 for (u, v) in ker]

def cont_max(d, m):
    """exact max of Q_H over real l with l_e >= lb_e, sum l = m (face enumeration)."""
    ker = d["ker"]; E = len(ker); lb = lbs(ker)
    A = sym_matrix(d["quad"], E); g = [d["lin"].get(e, F(0)) for e in range(E)]
    t = m - sum(lb)
    if t < 0:
        return None
    h = [2 * sum(A[e][f] * lb[f] for f in range(E)) + g[e] for e in range(E)]
    Q0 = eval_Q(d["quad"], d["lin"], lb)
    if t == 0:
        return Q0
    best = None
    for r in range(1, E + 1):
        for Sset in itertools.combinations(range(E), r):
            k = len(Sset)
            M = [[2 * A[Sset[i]][Sset[j]] for j in range(k)] + [F(-1)] for i in range(k)] + [[F(1)] * k + [F(0)]]
            sol = solve_or_none(M, [-h[Sset[i]] for i in range(k)] + [F(t)])
            if sol is None or not all(v >= 0 for v in sol[:k]):
                continue
            y = [F(0)] * E
            for i, e in enumerate(Sset): y[e] = sol[i]
            val = sum(A[e][f] * y[e] * y[f] for e in range(E) for f in range(E)) + sum(h[e] * y[e] for e in range(E)) + Q0
            if best is None or val > best:
                best = val
    return best

def int_max(d, m):
    ker = d["ker"]; E = len(ker); lb = lbs(ker); t = m - sum(lb)
    if t < 0:
        return None, None
    best = [None, None]
    def rec(i, rem, cur):
        if i == E - 1:
            L = cur + [lb[i] + rem]; n, ed = subdivide(ker, L)
            if not is_simple(n, ed): return
            v = eval_Q(d["quad"], d["lin"], L)
            if best[0] is None or v > best[0]: best[0], best[1] = v, L
            return
        for a in range(rem + 1): rec(i + 1, rem - a, cur + [lb[i] + a])
    rec(0, t, [])
    return best[0], best[1]

def poly_str(ker, quad, lin):
    nm = {e: ("L" if u == v else "p") + str(e) for e, (u, v) in enumerate(ker)}
    t = [f"{c}*{nm[e]}^2" if e == f else f"{c}*{nm[e]}*{nm[f]}" for (e, f), c in sorted(quad.items()) if c]
    t += [f"{c}*{nm[e]}" for e, c in sorted(lin.items()) if c]
    return " + ".join(t)

def main():
    random.seed(20261210)
    print("Step 1: paper values")
    k1 = K_matrix(4, [(0,1),(0,2),(0,3),(1,2),(2,3)]); k2 = K_matrix(5, [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)])
    print("  K(K4-e) =", k1, " K(bowtie) =", k2); assert k1 == F(301, 30) and k2 == F(49, 4)

    kers = enum_kernels(3); print("Step 3: kernels with cyclomatic number 3:", len(kers)); assert len(kers) == 15
    KQ = []
    for ker in kers:
        quad, lin = kernel_quadratic(ker)
        alpha, arg = simplex_max(sym_matrix(quad, len(ker)))
        KQ.append(dict(ker=ker, quad=quad, lin=lin, alpha=alpha, arg=arg))
    KQ.sort(key=lambda d: (-d["alpha"], d["ker"]))

    print("Step 2: kernel polynomial vs exact matrix on random subdivisions")
    try:
        import numpy as np
    except ImportError:
        np = None
    ntest = 0
    for d in KQ:
        ok = 0; tries = 0
        while ok < 8 and tries < 1000:
            tries += 1
            L = [random.randint(1, 6) if u != v else random.randint(3, 7) for (u, v) in d["ker"]]
            n, ed = subdivide(d["ker"], L)
            if not is_simple(n, ed): continue
            m = len(ed); Km = K_matrix(n, ed)
            assert Km == eval_Q(d["quad"], d["lin"], L) / (2 * m), (d["ker"], L)
            if np is not None:
                P, N = nb_matrix(n, ed); ev = sorted(np.linalg.eigvals(np.array(P, dtype=float)), key=lambda z: abs(z - 1))
                assert abs(sum(1 / (1 - z) for z in ev[1:]).real - float(Km)) < 1e-6 * float(Km)
            ok += 1; ntest += 1
        assert ok == 8
    print("  all 15 kernels agree on", ntest, "random graphs (exact; float eigenvalues too)" if np else "")

    with open("kernel_polynomials.txt", "w") as fh:
        fh.write("2m*K_E^nb = Q_H(l) for the 15 kernels with cyclomatic number 3\n")
        fh.write("Kernel edges (u,v); u==v is a loop. Variable L<e> = loop path length, p<e> = other path length.\n")
        fh.write("alpha = max of the quadratic part over sum(l) = 1\n\n")
        for i, d in enumerate(KQ):
            fh.write(f"[{i}] kernel {d['ker']}\n    alpha = {d['alpha']} at {{{', '.join(f'{e}: {x}' for e, x in d['arg'].items())}}}\n")
            fh.write("    Q = " + poly_str(d["ker"], d["quad"], d["lin"]) + "\n\n")
    print("Step 3: leading constants alpha_H (max of quadratic part on the simplex)")
    for i, d in enumerate(KQ):
        print(f"  [{i:2d}] {str(d['ker']):58s} alpha = {str(d['alpha']):>10s} = {float(d['alpha']):.6f}")
    star = KQ[0]
    assert star["ker"] == [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (3, 3)] and star["alpha"] == F(55, 9)
    assert all(d["alpha"] <= 6 for d in KQ[1:])

    loops = [e for e, (u, v) in enumerate(star["ker"]) if u == v]; brs = [e for e in range(6) if e not in loops]
    def S(m):
        s = m - 3; L = [s // 3 + (1 if i < s % 3 else 0) for i in range(3)]; ell = [0] * 6
        for e in brs: ell[e] = 1
        for e, l in zip(loops, L): ell[e] = l
        return eval_Q(star["quad"], star["lin"], ell)
    def S_formula(m):
        c = 3; s = F(m - 3); L = [(m - 3) // 3 + (1 if i < (m - 3) % 3 else 0) for i in range(3)]
        return 2 * ((4 - F(2, c)) * s * s - (F(3, 2) - F(2, c)) * sum(F(x) ** 2 for x in L)
                    + (6 * c - F(13, 2) + F(4, c)) * s + 2 * c * c - F(7 * c, 2) + 2)
    assert all(S(m) == S_formula(m) for m in range(12, 200))
    Slow = lambda m: F(55, 9) * (m - 3) ** 2 + F(77, 3) * (m - 3) + F(161, 9)
    assert all(S(m) >= Slow(m) for m in range(12, 2000))
    print("  star formula (balanced cycle star) = kernel polynomial for m = 12..199")

    print("Step 4: every other kernel is strictly below the balanced star for all m >= 12 (n >= 10)")
    for i, d in enumerate(KQ[1:], 1):
        lam = max([max(v, 0) for v in d["lin"].values()] + [0])
        dq = lambda m: Slow(m) - d["alpha"] * m * m - lam * m     # quadratic in m, leading coeff 55/9 - alpha > 0
        a2 = F(55, 9) - d["alpha"]; a1 = dq(F(1)) - dq(F(0)) - a2
        m0 = 12
        while dq(m0) <= 0: m0 += 1
        assert -a1 / (2 * a2) < m0          # dq increasing on [m0, inf), so dq(m) > 0 for all m >= m0
        for m in range(12, m0):
            cm = cont_max(d, m)
            assert cm is None or cm < S(m), (d["ker"], m)
        print(f"  [{i:2d}] exact continuous bound < S(m) for 12 <= m < {m0}; alpha*m^2 + {lam}*m < S(m) for m >= {m0}")

    print("Step 5: star kernel exchange identity (bridge -> own loop)")
    def Qs(L, b):
        ell = [0] * 6; li = {0: 0, 2: 4, 3: 5}; bi = {0: 1, 2: 2, 3: 3}
        for k, v in enumerate([0, 2, 3]): ell[li[v]] = L[k]; ell[bi[v]] = b[k]
        return eval_Q(star["quad"], star["lin"], ell)
    # Delta is affine in (L, b) (difference of a quadratic along a fixed direction); checking it at
    # 7 affinely independent points plus random points proves the identity.
    pts = [([3,3,3],[2,1,1])] + [([3+(k==j) for k in range(3)],[2,1,1]) for j in range(3)] + [([3,3,3],[2+(k==j) for k in range(3)]) for j in range(3)]
    pts += [([random.randint(3, 50) for _ in range(3)], [random.randint(2, 50)] + [random.randint(1, 50) for _ in range(2)]) for _ in range(500)]
    for L, b in pts:
        delta = Qs([L[0] + 1, L[1], L[2]], [b[0] - 1, b[1], b[2]]) - Qs(L, b)
        assert delta == 2 * L[0] + 4 * (L[1] + L[2]) + 4 * b[0] + 4 * (b[1] + b[2]) - 1
    print("  Delta = 2L_i + 4(L_j+L_k) + 4b_i + 4(b_j+b_k) - 1  (verified)")

    print("Step 6: exact maximizers for small n (m = n + 2)")
    for n in range(5, 13):
        m = n + 2; res = []
        for i, d in enumerate(KQ):
            v, arg = int_max(d, m)
            if v is not None: res.append((v, i, arg))
        res.sort(key=lambda r: -r[0]); top = [r for r in res if r[0] == res[0][0]]
        print(f"  n={n:2d}: max K = {res[0][0] / (2 * m)} ~ {float(res[0][0] / (2 * m)):.6f}  kernel(s) "
              + "; ".join(f"[{r[1]}] {KQ[r[1]]['ker']} lengths {r[2]}" for r in top))

    print("Step 7: c = 2 sanity check (paper's bicyclic theorem: CB(2, ceil(n/2), floor(n/2)))")
    k2s = enum_kernels(2); assert len(k2s) == 3
    D2 = [dict(ker=k, **dict(zip(("quad", "lin"), kernel_quadratic(k)))) for k in k2s]
    for n in range(6, 31):
        m = n + 1; res = []
        for d in D2:
            v, arg = int_max(d, m)
            if v is not None: res.append((v, d["ker"], arg))
        res.sort(key=lambda r: -r[0]); best = res[0]
        assert best[1] == [(0, 0), (0, 1), (1, 1)] and best[2][1] == 1 and abs(best[2][0] - best[2][2]) <= 1, (n, best)
        assert res[1][0] < best[0]
    print("  maximizer for n = 6..30 is two balanced cycles joined by one edge, uniquely: matches the paper")
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
