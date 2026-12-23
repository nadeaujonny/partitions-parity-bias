#!/usr/bin/env python3
"""
Nonbacktracking Kemeny constant K = K_E^nb at fixed cyclomatic number c, by effective resistances. Exact arithmetic.
 usage: nbk_resist.py lb c NMAX           lower bounds LB(n) from a few families      -> lb<c>.json
        nbk_resist.py scan c W K BIN...   kernels i = W mod K from kernels.cpp files  -> scan<c>_<W>.jsonl  (restartable)
        nbk_resist.py fin c NMIN NMAX     exact maxima, ties, tail                    -> stdout, table<c>.json

Kernel H, path lengths l (sum l = m = n + c - 1). Resistance form (checked against the transition matrices for all kernels c <= 5):
   2mK + m = l'Al,   l'Al = 2 l'Rl + 2 m^2 + m sum_e q_e l_e ,
 R_ef = effective resistance between the edge nodes e, f in the network where edge node e is joined to each end v by a
 resistor 1/2 - 1/deg v;   q_e = (1 - Reff(u,v)/r_e)/r_e,  r_e = 1 - 1/deg u - 1/deg v  (loops: q_e = 1/r_e).
Concavity: for sum z = 0,  -z'Az = 4 * (energy of the flow with sources z) >= sum_e w_e z_e^2,  w_e = 4 h_u h_v/(h_u+h_v) >= 1/3,
 because the current z_e leaves node e through its two resistors h_u, h_v. So on each kernel a KKT point is THE maximum: the exact bound is
 found by one active-set solve per piece, and every integer point z satisfies  f(z) <= f(x*) - sum s_e z_e - sum w_e (z_e-x*_e)^2.
"""
import sys, json, math, os, itertools, time
from fractions import Fraction as F
import numpy as np

def bareiss(M, n):
    M = [r[:] for r in M]; prev = 1
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None: return None
        M[c], M[p] = M[p], M[c]; pv = M[c][c]; rc = M[c]
        for r in range(n):
            if r != c: f = M[r][c]; M[r] = [(pv * a - f * b) // prev for a, b in zip(M[r], rc)]
        prev = pv
    return prev, M

def form(ker):
    """(den, integer matrix den*A)"""
    V = 1 + max(map(max, ker)); d = [0] * V; E = len(ker)
    for u, v in ker: d[u] += 1; d[v] += 1
    g = [F(d[u] * d[v], d[u] * d[v] - d[u] - d[v]) for u, v in ker]; D = math.lcm(*(x.denominator for x in g)); g = [int(x * D) for x in g]
    L = [[0] * V for _ in range(V)]
    for (u, v), x in zip(ker, g):
        if u != v: L[u][u] += x; L[v][v] += x; L[u][v] -= x; L[v][u] -= x
    n = V - 1
    if n: det, R = bareiss([L[i][:n] + [int(i == j) for j in range(n)] for i in range(n)], n); G = [r[n:] + [0] for r in R] + [[0] * V]
    else: det, G = 1, [[0]]
    # potential of edge node e = (h_v V_u + h_u V_v)/(h_u+h_v);  Green function of the vertices = D*G/det
    DD = math.lcm(*d); h = [DD // 2 * 0 + F(1, 2) - F(1, x) for x in d]; w = []
    for u, v in ker: s = h[u] + h[v]; w.append((u, h[v] / s, v, h[u] / s))
    c = F(D, det); gg = [[None] * E for _ in range(E)]
    for e in range(E):
        u, a, v, b = w[e]
        row = [a * x + b * y for x, y in zip(G[u], G[v])]
        for f in range(e, E): x, p, y, q = w[f]; gg[e][f] = c * (p * row[x] + q * row[y])
    q = []
    for e, (u, v) in enumerate(ker):
        s = h[u] + h[v]; gg[e][e] += h[u] * h[v] / s; q.append((1 - c * (G[u][u] + G[v][v] - 2 * G[u][v]) / s) / s)
    A = [[None] * E for _ in range(E)]
    for e in range(E):
        for f in range(e, E): A[e][f] = A[f][e] = 2 * (gg[e][e] + gg[f][f] - 2 * gg[e][f]) + 2 + (q[e] + q[f]) / 2
    den = math.lcm(*(x.denominator for r in A for x in r)); return den, [[int(x * den) for x in r] for r in A]

def qpf(A, h, t):
    """float: support of max x'Ax + hx, x >= 0, sum x = t (concave on sum-zero vectors)"""
    E = len(h); x = np.zeros(E); S = [int(np.argmax(np.diag(A) * t + h))]; x[S[0]] = t
    for _ in range(300):
        while True:
            k = len(S); M = np.zeros((k + 1, k + 1)); M[:k, :k] = 2 * A[np.ix_(S, S)]; M[:k, k] = -1; M[k, :k] = 1
            y = np.linalg.solve(M, np.r_[-h[S], t]); z = y[:k]
            if (z > 1e-9 * t).all(): x[:] = 0; x[S] = z; break
            xs = x[S]; bad = z <= 1e-9 * t; al = min(xs[i] / (xs[i] - z[i]) if xs[i] > z[i] else 0. for i in np.where(bad)[0]); xs = xs + al * (z - xs)
            keep = [i for i in range(k) if not (bad[i] and xs[i] <= 1e-9 * t)]
            x[:] = 0
            for i in keep: x[S[i]] = max(xs[i], 0)
            S = [S[i] for i in keep]
        gr = 2 * A @ x + h - y[-1]; gr[S] = -1; e = int(gr.argmax())
        if gr[e] <= 1e-9 * (1 + abs(y[-1])): return S
        S.append(e)
    raise RuntimeError("qp")

class Ker:
    def __init__(s, ker):
        s.ker = ker; s.den, s.Ai = form(ker); E = s.E = len(ker); s.lb = [3 if u == v else 1 for u, v in ker]; s.lbs = sum(s.lb)
        s.h = [2 * sum(a * b for a, b in zip(r, s.lb)) for r in s.Ai]; s.Q0 = sum(a * b for a, b in zip(s.h, s.lb)) // 2      # scaled by den
        s.Af = np.array([[a / s.den for a in r] for r in s.Ai]); s.hf = np.array([a / s.den for a in s.h])
    def face(s, S):
        """exact stationary point on the face S: x_i = (a_i + b_i t)/d, mu = (a+bt)/d (scaled), and the t-interval where it is the KKT point"""
        k = len(S); r = bareiss([[2 * s.Ai[i][j] for j in S] + [-1, -s.h[i], 0] for i in S] + [[1] * k + [0, 0, 1]], k + 1)
        d, R = r; X = [(-R[i][k + 1], -R[i][k + 2]) if d < 0 else (R[i][k + 1], R[i][k + 2]) for i in range(k + 1)]; d = abs(d); lo, up = F(0), None; con = X[:k]
        for e in range(s.E):
            if e not in S:
                a = [2 * s.Ai[e][j] for j in S]; con.append((X[k][0] - sum(p * x[0] for p, x in zip(a, X)) - s.h[e] * d, X[k][1] - sum(p * x[1] for p, x in zip(a, X))))
        for a, b in con:                                    # a + b t >= 0
            if b > 0: lo = max(lo, F(-a, b))
            elif b < 0: up = F(-a, b) if up is None else min(up, F(-a, b))
            elif a < 0: return None
        hx0 = sum(s.h[i] * X[j][0] for j, i in enumerate(S)); hx1 = sum(s.h[i] * X[j][1] for j, i in enumerate(S)); D = d * s.den
        # f = x'Ax + hx + Q0 = (mu t + hx)/2 + Q0
        return lo, up, F(X[k][1], 2 * D), F(X[k][0] + hx1, 2 * D), F(hx0, 2 * D) + F(s.Q0, s.den), S, d, X
    def at(s, t):
        """exact KKT face valid at the integer t"""
        S = qpf(s.Af, s.hf, float(t)); seen = set()
        for _ in range(60):
            k = tuple(sorted(S))
            if k in seen: break
            seen.add(k); f = s.face(list(k))
            if f and f[0] <= t and (f[1] is None or t <= f[1]): return f
            # degenerate point: exact pivoting
            r = bareiss([[2 * s.Ai[i][j] for j in k] + [-1, -s.h[i]] for i in k] + [[1] * len(k) + [0, t]], len(k) + 1); d, R = r; x = [F(q[-1], d) for q in R]; neg = [i for i in range(len(k)) if x[i] < 0]
            if neg: j = min(neg, key=lambda i: x[i]); S = [a for i, a in enumerate(k) if i != j]; continue
            g = {e: sum(2 * s.Ai[e][j] * x[i] for i, j in enumerate(k)) + s.h[e] - x[-1] for e in range(s.E) if e not in k}; e = max(g, key=g.get); S = list(k) + [e]
        raise RuntimeError(f"no face {s.ker} t={t}")
    def pieces(s, t0):
        t = max(t0, 1); P = []
        while True:
            f = s.at(t); P.append((t, f))
            if f[1] is None: return P
            t = math.floor(f[1]) + 1
    def simple(s, l):
        if any(a < b for a, b in zip(l, s.lb)): return False
        o = [k for k, a in zip(s.ker, l) if a == 1]; return len(o) == len(set(o))
    def val(s, l): return F(sum(l[i] * sum(a * b for a, b in zip(s.Ai[i], l)) for i in range(s.E)), s.den)
    def climb(s, m):
        t = m - s.lbs
        if t < 0: return None
        if t == 0: l = s.lb[:]
        else:
            f = s.at(t); x = [0.] * s.E
            for i, e in enumerate(f[5]): x[e] = (f[7][i][0] + f[7][i][1] * t) / f[6]
            y = [math.floor(a + 1e-9) for a in x]
            for e in sorted(range(s.E), key=lambda e: y[e] - x[e])[:t - sum(y)]: y[e] += 1
            l = [a + b for a, b in zip(y, s.lb)]
        if not s.simple(l):                                  # lengthen repeated parallel paths, take from the longest
            seen = set()
            for i, k in enumerate(s.ker):
                if k[0] != k[1] and l[i] == 1:
                    if k in seen: l[i] = 2; j = max(range(s.E), key=lambda j: l[j] - s.lb[j]); l[j] -= 1
                    seen.add(k)
            if not s.simple(l) or sum(l) != m: return None
        v = s.val(l)
        while True:
            b = None
            for i in range(s.E):
                for j in range(s.E):
                    if i != j:
                        z = l[:]; z[i] -= 1; z[j] += 1
                        if s.simple(z):
                            w = s.val(z)
                            if w > v: v = w; b = z
            if b is None: return v, l
            l = b
    def exact(s, m, LB):
        """all simple integer l with value >= LB (complete: pruned by slack + curvature)"""
        t = m - s.lbs
        if t < 0: return []
        if t == 0: return [(s.val(s.lb), s.lb)] if s.simple(s.lb) and s.val(s.lb) >= LB else []
        f = s.at(t); B = f[2] * t * t + f[3] * t + f[4]; gap = B - LB
        if gap < 0: return []
        S, d, X = f[5:]; k = len(S); x = [F(0)] * s.E; deg = {}
        for i, e in enumerate(S): x[e] = F(X[i][0] + X[i][1] * t, d)
        mu = F(X[k][0] + X[k][1] * t, d); sl = [F(0) if e in S else (mu - 2 * sum(a * b for a, b in zip(s.Ai[e], x)) - s.h[e]) / s.den for e in range(s.E)]
        for u, v in s.ker: deg[u] = deg.get(u, 0) + 1; deg[v] = deg.get(v, 0) + 1
        w = []
        for u, v in s.ker: a, b = F(1, 2) - F(1, deg[u]), F(1, 2) - F(1, deg[v]); w.append(4 * a * b / (a + b))
        od = sorted(range(s.E), key=lambda e: (e in S, -sl[e])); out = []; y = [0] * s.E; g = float(gap) + 1e-7; xf = list(map(float, x)); wf = list(map(float, w)); sf = list(map(float, sl))
        def rec(i, left, sm, dv):
            # remaining coordinates must absorb the deviation: cost >= dv^2 / sum(1/w)
            if i == s.E - 1:
                e = od[i]; y[e] = sm
                if sm >= 0 and sf[e] * sm + wf[e] * (sm - xf[e]) ** 2 <= left:
                    l = [a + b for a, b in zip(y, s.lb)]
                    if s.simple(l):
                        v = s.val(l)
                        if v >= LB: out.append((v, l))
                return
            e = od[i]; r = math.sqrt(left / wf[e]); a = max(0, math.ceil(xf[e] - r)); b = min(sm, math.floor(xf[e] + r))
            for z in range(a, b + 1):
                c = sf[e] * z + wf[e] * (z - xf[e]) ** 2
                if c > left: continue
                y[e] = z; rec(i + 1, left - c, sm - z, 0)
        rec(0, g, t, 0); return out

def fams(c):
    """star, and trees of centres joined by a path of L-spacers: j triangles in the path, long cycles at the ends"""
    out = {}
    def path(k, a, b):                   # a pendant cycles at the left end vertex, b at the right, k looped vertices between; a = 1 means the end IS the looped path vertex
        ed = []; n = 0; prev = None
        def pend(v, j):
            nonlocal n
            for _ in range(j): ed.append((v, n)); ed.append((n, n)); n += 1
        if a > 1: prev = n; n += 1; pend(prev, a)
        else: prev = n; n += 1; ed.append((prev, prev))
        for _ in range(k): ed.append((prev, n)); prev = n; n += 1; ed.append((prev, prev))
        if b > 1: ed.append((prev, n)); prev = n; n += 1; pend(prev, b)
        else: ed.append((prev, n)); ed.append((n, n)); n += 1
        return [tuple(sorted(e)) for e in ed]
    out["star"] = [(0, i) for i in range(1, c + 1)] + [(i, i) for i in range(1, c + 1)]
    for a in range(1, c):
        for b in range(a, c):
            if c - a - b >= 0: out[f"P{a},{b}"] = path(c - a - b, a, b)
    return out

class Tail:
    """D_c minus its rounding loss as a quadratic; test(la, lbs) = True if it beats all pieces la of a kernel for every n > N1"""
    def __init__(s, c, N1):
        s.dk = Ker(fams(c)["P2,2"]); s.f = s.dk.pieces(N1)[-1][1]; s.loss = 4 * max(sum(abs(F(a, s.dk.den)) for a in r) for r in s.dk.Ai); s.m0 = N1 + c; s.top = s.f[2]
        assert s.f[0] <= s.m0 - s.dk.lbs
        f, L = s.f, s.dk.lbs; s.D = (f[2], f[3] - 2 * f[2] * L, f[2] * L * L - f[3] * L + f[4] - s.loss)
    def test(s, la, lb):
        for ts, te, a, b, g in la:
            x0 = max(s.m0, lb + ts); x1 = None if te is None else lb + te
            if x1 is not None and x1 < x0: continue
            a2 = s.D[0] - a; a1 = s.D[1] - (b - 2 * a * lb); a0 = s.D[2] - (a * lb * lb - b * lb + g); pts = [x0] + ([x1] if x1 is not None else [])
            if x1 is None and not (a2 > 0 or (a2 == 0 and a1 >= 0)): return False
            if a2 > 0:
                v = -a1 / (2 * a2)
                if v > x0 and (x1 is None or v < x1): pts.append(v)
            if any((a2 * x + a1) * x + a0 <= 0 for x in pts): return False
        return True

def readbin(fn):
    for f in fn:
        b = open(f, "rb").read(); p = 0
        while p < len(b): E = b[p + 1]; yield [tuple(sorted((b[p + 2 + 2 * i], b[p + 3 + 2 * i]))) for i in range(E)]; p += 2 + 2 * E

def main():
    cmd, c = sys.argv[1], int(sys.argv[2])
    if cmd == "lb":
        N = int(sys.argv[3]); K = {k: Ker(v) for k, v in fams(c).items()}; L = {}
        for n in range(4, N + 1):
            b = None
            for k, d in K.items():
                t = n + c - 1 - d.lbs
                if t < 0: continue
                if b and t > 0:
                    f = d.at(t)
                    if f[2] * t * t + f[3] * t + f[4] < b[0]: continue
                o = d.climb(n + c - 1)
                if o and (b is None or o[0] > b[0]): b = (o[0], k)
            L[n] = [str(b[0]), b[1]] if b else ["0", ""]
        json.dump(L, open(f"lb{c}.json", "w")); pr = None
        for n in L:
            if L[n][1] != pr: print(n, L[n][1]); pr = L[n][1]
    if cmd == "scan":
        W, KK = int(sys.argv[3]), int(sys.argv[4]); L = json.load(open(f"lb{c}.json")); NM = max(map(int, L)); lbf = np.zeros(NM + 1); lbx = [F(0)] * (NM + 1)
        for n in L: lbx[int(n)] = F(L[n][0]); lbf[int(n)] = float(lbx[int(n)])
        fn = f"scan{c}_{W}.jsonl"; done = -1
        if os.path.exists(fn):
            for l in open(fn):
                x = json.loads(l)
                if x[0] == "C": done, cnt0, al0 = x[1:]
        o = open(fn, "a"); t0 = time.time(); cnt = 0 if done < 0 else cnt0; al = {} if done < 0 else al0; tl = Tail(c, NM)
        for i, ker in enumerate(readbin(sys.argv[5:])):
            if i % KK != W or i <= done: continue
            d = Ker(ker); t = max(0, 4 + c - 1 - d.lbs); P = d.pieces(t); keep = []; cnt += 1
            if d.lbs - c + 1 <= NM and t == 0:
                n = d.lbs - c + 1
                if d.val(d.lb) >= lbx[n]: keep.append(n)
            for j, (ts, f) in enumerate(P):
                te = min(P[j + 1][0] - 1 if j + 1 < len(P) else 10 ** 9, NM + c - 1 - d.lbs)
                if te < ts: continue
                T = np.arange(ts, te + 1); nn = T + d.lbs - c + 1; v = float(f[2]) * T * T + float(f[3]) * T + float(f[4])
                for q in np.where(v >= lbf[nn] - 1e-4)[0]:
                    t_ = int(T[q])
                    if f[2] * t_ * t_ + f[3] * t_ + f[4] >= lbx[int(nn[q])]: keep.append(int(nn[q]))
            late = [[ts, P[j + 1][0] - 1 if j + 1 < len(P) else None, f[2], f[3], f[4]] for j, (ts, f) in enumerate(P) if j + 1 == len(P) or P[j + 1][0] + d.lbs > NM + c - 1]
            a_ = P[-1][1][2]; ok = tl.test(late, d.lbs)
            if a_ > tl.top - F(1, 10): al[str(a_)] = al.get(str(a_), 0) + 1
            if keep or not ok or a_ >= tl.top: o.write(json.dumps([i, ker, keep, str(a_), ok]) + "\n")
            if cnt % 2000 == 0: o.write(json.dumps(["C", i, cnt, al]) + "\n"); o.flush(); print(i, cnt, round(time.time() - t0), flush=True)
        o.write(json.dumps(["C", i, cnt, al]) + "\n")
        o.close(); print("DONE", W, cnt, round(time.time() - t0), flush=True)
    if cmd == "fin":
        N0, N1 = int(sys.argv[3]), int(sys.argv[4]); L = json.load(open(f"lb{c}.json")); byn = {}; bad = []; T = {}; nk = 0; import glob; al = {}; nm = {}
        for fn in sorted(glob.glob(f"scan{c}_*.jsonl")):
            last = None
            for l in open(fn):
                x = json.loads(l)
                if x[0] == "C": last = x; continue
                i, ker, keep, a_, ok = x; ker = [tuple(e) for e in ker]
                if not ok: bad.append((i, ker))
                for n in keep: byn.setdefault(n, {})[i] = ker
                if F(a_) >= F(6 * c + 55, 12): T[i] = (a_, ker)
            nk += last[2]
            for k, v in last[3].items(): al[k] = al.get(k, 0) + v
        byn = {n: list(v.items()) for n, v in byn.items()}; o = sorted(al, key=F, reverse=True)
        print(f"c = {c}: {nk} kernels; largest leading constant {o[0]} (exact), attained by {al[o[0]]} kernels; next: " + ", ".join(f"{k} ({al[k]})" for k in o[1:4]))
        assert F(o[0]) == F(6 * c + 55, 12); 
        cache = {}; tab = {}; prev = None
        import networkx as nx
        def cl(ker, l=None):
            G = nx.Graph()
            for j, (u, v) in enumerate(ker): G.add_node(("e", j), w=(l[j] if l else 1)); G.add_node(u, w=0); G.add_node(v, w=0); G.add_edge(u, ("e", j), k=2 if u == v else 1); G.add_edge(v, ("e", j), k=2 if u == v else 1)
            return G
        iso = lambda a, b: nx.is_isomorphic(a, b, node_match=lambda x, y: x["w"] == y["w"], edge_match=lambda x, y: x["k"] == y["k"])
        FG = {k: cl(v) for k, v in fams(c).items()}
        def name(i, ker):
            if i not in nm: nm[i] = next((k for k, g in FG.items() if iso(g, cl(ker))), f"#{i} " + " ".join(f"{u}-{v}" for u, v in ker))
            return nm[i]
        for n in range(N0, N1 + 1):
            m = n + c - 1; ks = []; LB = F(L[str(n)][0]); m2 = []
            for i, ker in byn.get(n, []):
                if i not in cache: cache[i] = Ker(ker)
                d = cache[i]; t = m - d.lbs; f = d.at(t) if t > 0 else None; m2.append((f[2] * t * t + f[3] * t + f[4] if f else d.val(d.lb), i, d))
            m2.sort(key=lambda x: (-x[0], x[1])); t1 = time.time()
            for B, i, d in m2[:(400 if n < 30 else 6)]:
                o = d.climb(m)
                if o and o[0] > LB: LB = o[0]
            res = []
            for B, i, d in m2:
                if B < LB: break
                for v, l in d.exact(m, LB):
                    if v > LB: LB = v
                    res.append((v, i, l))
            print(n, len(m2), sum(x[0] >= LB for x in m2), len(res), round(time.time() - t1, 1), file=sys.stderr, flush=True); res = [r for r in res if r[0] == LB]; g = []
            for v, i, l in res:
                x = cl(cache[i].ker, l)
                if not any(iso(x, y[0]) for y in g): g.append((x, i, l))
            tab[n] = [str((LB - m) / (2 * m)), [[name(i, cache[i].ker), l, cache[i].ker] for x, i, l in g]]; key = tuple(name(i, cache[i].ker) for x, i, l in g)
            if key != prev: print(f"  n = {n}: K = {tab[n][0]}  " + " || ".join(f"{name(i, cache[i].ker)} {l}" for x, i, l in g), flush=True); prev = key
        json.dump(tab, open(f"table{c}_{N0}.json", "w"))
        bad = [(i, k) for i, k in bad if name(i, k) != "P2,2"]
        print(f"tail: for every n > {N1} the spaced dumbbell D_{c} beats " + (f"the other {nk - 1} kernels" if not bad else f"all but {len(bad)}: {bad[:5]}") + f". More than one maximizing graph: n = {[n for n in tab if len(tab[n][1]) > 1]}")
if __name__ == "__main__": main()
