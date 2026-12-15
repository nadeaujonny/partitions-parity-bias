#!/usr/bin/env python3
"""Are the kernels attaining the top leading constant exactly the spacer chains? Reads top_c<c>.txt (output of alpha)."""
import itertools, os, re, sys
def canon(V, ed):
    M=[[0]*V for _ in range(V)]
    for a,b in ed:
        if a==b: M[a][a]+=1
        else: M[a][b]+=1; M[b][a]+=1
    nb=[[(w,M[v][w]) for w in range(V) if w!=v and M[v][w]] for v in range(V)]
    def refine(col):
        while True:
            sig=[(col[v],tuple(sorted((col[w],k) for w,k in nb[v]))) for v in range(V)]; pos={s:i for i,s in enumerate(sorted(set(sig)))}; new=[pos[s] for s in sig]
            if len(pos)==len(set(col)): return new
            col=new
    best=[None]
    def search(col):
        cnt={}
        for v,c in enumerate(col): cnt.setdefault(c,[]).append(v)
        ns=[c for c in sorted(cnt) if len(cnt[c])>1]
        if not ns:
            inv=sorted(range(V),key=col.__getitem__); cert=tuple(M[inv[i]][inv[j]] for i in range(V) for j in range(i,V))
            if best[0] is None or cert<best[0]: best[0]=cert
            return
        for v in cnt[ns[0]]: search(refine([2*x+(1 if x==ns[0] and u!=v else 0) for u,x in enumerate(col)]))
    search(refine([(M[v][v],sum(k for _,k in nb[v])) for v in range(V)])); return bytes([V])+bytes(best[0])
def chain(word):
    """two cherries (centre with two pendant looped vertices) joined through spacers: L = vertex carrying a loop, T = two vertices joined by a double edge"""
    ed=[];n=0
    def new():
        nonlocal n; n+=1; return n-1
    def cherry():
        c=new()
        for _ in range(2): a=new(); ed.extend([(a,a),(a,c)])
        return c
    cur=cherry()
    for s in word:
        if s=='L': v=new(); ed.extend([(cur,v),(v,v)]); cur=v
        else: u,v=new(),new(); ed.extend([(cur,u),(u,v),(u,v)]); cur=v
    ed.append((cur,cherry())); return canon(n,ed)

for c in map(int, sys.argv[1:] or ["5", "6", "7", "8"]):
    top = (6 * c + 55) / 12; found = set(); best = 0
    for l in open(f"top_c{c}.txt"):
        a = float(l.split()[0]); best = max(best, a)
        if abs(a - top) < 1e-8:
            ed = [tuple(map(int, x.split("-"))) for x in l.split("|")[1].split()]; found.add(canon(1 + max(map(max, ed)), ed))
    words = {min(w, w[::-1]) for w in itertools.product("LT", repeat=c - 4)}; pred = {chain(w) for w in words}
    assert abs(best - top) < 1e-8 and found == pred and len(pred) == len(words)
    print(f"c = {c}: top constant {best:.10f} = (6c+55)/12, attained by {len(found)} kernels = the {len(words)} spacer chains (words in L, T up to reversal)")
