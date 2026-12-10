# Disconnected unions: G = C(a..) + C(b..) + ... ; components given as tuples (a single tuple of length 1 = a cycle).
import itertools, sys, time
from ortools.sat.python import cp_model
def graph_multi(comps):
    V=0; E=[]
    for ns in comps:
        hub=V; V+=1
        for n in ns:
            path=[hub]+list(range(V,V+n-1))+[hub]; V+=n-1
            E+=[(path[i],path[i+1]) for i in range(n)]
    return V,E
def solve(comps,c,tl=60):
    V,E=graph_multi(comps); N=V+len(E); m=cp_model.CpModel()
    hv=[m.NewIntVar(1,N,'') for i in range(V)]; he=[m.NewIntVar(1,N,'') for j in E]
    m.AddAllDifferent(hv+he)
    inc=[[] for _ in range(V)]
    for j,(a,b) in enumerate(E): inc[a].append(j); inc[b].append(j)
    mw=N*(1+max(len(x) for x in inc)); w=[m.NewIntVar(1,mw,'') for i in range(V)]
    for i in range(V): m.Add(w[i]==hv[i]+sum(he[j] for j in inc[i]))
    W=[m.NewIntVar(1,mw,'') for t in range(c)]
    for t in range(c-1): m.Add(W[t]<W[t+1])
    col=[[m.NewBoolVar('') for t in range(c)] for i in range(V)]
    for i in range(V):
        m.AddExactlyOne(col[i])
        for t in range(c): m.Add(w[i]==W[t]).OnlyEnforceIf(col[i][t])
    for a,b in E:
        for t in range(c): m.AddBoolOr([col[a][t].Not(),col[b][t].Not()])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=2
    r=s.Solve(m)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        hvv=[s.Value(x) for x in hv]; hee=[s.Value(x) for x in he]
        ww=hvv[:]
        for j,(a,b) in enumerate(E): ww[a]+=hee[j]; ww[b]+=hee[j]
        assert sorted(hvv+hee)==list(range(1,N+1)) and all(ww[a]!=ww[b] for a,b in E) and len(set(ww))<=c
        return True
    return False if r==cp_model.INFEASIBLE else None
def run(comps,out):
    bip=all(n%2==0 for ns in comps for n in ns); c=2 if bip else 3
    t=time.time(); r=solve(comps,c)
    res = f'chi_lat={c}' if r else ('INFEASIBLE at %d'%c if r is False else 'UNKNOWN')
    line=f"{'+'.join('C'+str(ns) for ns in comps)} {'bip' if bip else 'nonbip'} {res} [{time.time()-t:.1f}s]"
    print(line,flush=True); out.write(line+'\n'); out.flush()
if __name__=='__main__':
    mode=sys.argv[1]; out=open(sys.argv[2],'a')
    if mode=='conn':
        lo,hi=int(sys.argv[3]),int(sys.argv[4])
        for m in (1,2,3,4,5):
            for ns in itertools.combinations_with_replacement(range(3,hi),m):
                if lo<=sum(ns)<=hi: run([ns],out)
    else:
        # disconnected: 2 or 3 components, each a cycle or a one-point union of 2 cycles, total edges <= hi
        hi=int(sys.argv[3])
        shapes=[(a,) for a in range(3,hi)]+[ (a,b) for a in range(3,hi) for b in range(a,hi)]
        seen=set()
        for k in (2,3):
            for comps in itertools.combinations_with_replacement(shapes,k):
                if sum(sum(x) for x in comps)>hi: continue
                run(list(comps),out)
