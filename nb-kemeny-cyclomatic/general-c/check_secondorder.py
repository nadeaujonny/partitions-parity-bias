#!/usr/bin/env python3
"""For large n the spacer chain with word w loses about (5/4) * (number of T's) in K against D_c. Exact kernel form, integer maxima by hill climbing."""
import itertools, nbk_resist as R
def chain(word):
    ed=[];n=[0]
    def new(): n[0]+=1; return n[0]-1
    def cherry():
        c=new()
        for _ in range(2): a=new(); ed.extend([(c,a),(a,a)])
        return c
    cur=cherry()
    for s in word:
        if s=="L": v=new(); ed.extend([(cur,v),(v,v)]); cur=v
        else: u,v=new(),new(); ed.extend([(cur,u),(u,v),(u,v)]); cur=v
    ed.append((cur,cherry())); return [tuple(sorted(e)) for e in ed]
for c in (5,6,7,8):
    n=8000; m=n+c-1; base=None
    for w in sorted({min(w,w[::-1]) for w in itertools.product("LT",repeat=c-4)}):
        d=R.Ker(chain(w)); v,l=d.climb(m); K=float((v-m)/(2*m))
        if base is None: base=K; print(f"c = {c}, n = {n}: D_c K = {K:.3f}, lengths {sorted(l)[-4:]} + {sorted(l)[:-4]}")
        else: t=w.count("T"); print("   ","".join(w),f"loses {base-K:.4f}  (5/4 per T: {1.25*t})"); assert abs(base-K-1.25*t)<.05
