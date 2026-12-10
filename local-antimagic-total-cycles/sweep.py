import itertools, sys, time
from lat import graph, feasible
def check(ns,sol,c):
    hv,he,w=sol; V,E=graph(ns); N=V+len(E)
    assert sorted(hv+he)==list(range(1,N+1))
    ww=[hv[i] for i in range(V)]
    for j,(a,b) in enumerate(E): ww[a]+=he[j]; ww[b]+=he[j]
    assert ww==w
    assert all(ww[a]!=ww[b] for a,b in E)
    return len(set(ww))<=c
maxsum=int(sys.argv[1]); out=open(sys.argv[2],'a')
for m in (2,3,4):
    for ns in itertools.combinations_with_replacement(range(3,maxsum),m):
        if sum(ns)>maxsum: continue
        bip=all(n%2==0 for n in ns); c=2 if bip else 3
        t=time.time(); sol=feasible(list(ns),c,time=40,want=True)
        if sol is None: res='UNKNOWN'
        elif sol is False:
            sol3=feasible(list(ns),c+1,time=40,want=True)
            res=f'chi_lat={c+1} (c={c} INFEASIBLE)' if sol3 and check(list(ns),sol3,c+1) else f'>{c}, c+1 unknown'
        else: res=f'chi_lat={c}' if check(list(ns),sol,c) else 'CHECK FAILED'
        line=f"C{ns} {'bip' if bip else 'nonbip'} {res} [{time.time()-t:.1f}s]"
        print(line,flush=True); out.write(line+'\n'); out.flush()
