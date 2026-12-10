# chi_lat of one-point unions of cycles C(n1,...,nm) (arXiv 2612.15117, Problem on one-point unions).
# Total labeling h: V u E -> {1..|V|+|E|} bijective; w(u) = h(u) + sum of labels of incident edges;
# need w(u) != w(v) on edges; chi_lat = min number of distinct weights. Decide "<= c" exactly with CP-SAT.
import sys, itertools
from ortools.sat.python import cp_model
def graph(ns):
    V=1; E=[]
    for n in ns:
        path=[0]+list(range(V,V+n-1))+[0]
        V+=n-1
        E+=[(path[i],path[i+1]) for i in range(n)]
    return V,E
def feasible(ns,c,time=60,want=False):
    V,E=graph(ns); N=V+len(E)
    m=cp_model.CpModel()
    hv=[m.NewIntVar(1,N,f'v{i}') for i in range(V)]
    he=[m.NewIntVar(1,N,f'e{j}') for j in range(len(E))]
    m.AddAllDifferent(hv+he)
    inc=[[] for _ in range(V)]
    for j,(a,b) in enumerate(E): inc[a].append(j); inc[b].append(j)
    maxw=N*(1+max(len(x) for x in inc))
    w=[m.NewIntVar(1,maxw,f'w{i}') for i in range(V)]
    for i in range(V): m.Add(w[i]==hv[i]+sum(he[j] for j in inc[i]))
    W=[m.NewIntVar(1,maxw,f'W{t}') for t in range(c)]
    for t in range(c-1): m.Add(W[t]<W[t+1])          # symmetry breaking
    col=[[m.NewBoolVar(f'x{i}_{t}') for t in range(c)] for i in range(V)]
    for i in range(V):
        m.AddExactlyOne(col[i])
        for t in range(c): m.Add(w[i]==W[t]).OnlyEnforceIf(col[i][t])
    for (a,b) in E:
        for t in range(c): m.AddBoolOr([col[a][t].Not(),col[b][t].Not()])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=time; s.parameters.num_workers=2
    r=s.Solve(m)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        sol=([s.Value(x) for x in hv],[s.Value(x) for x in he],[s.Value(x) for x in w]) if want else True
        return sol
    if r==cp_model.INFEASIBLE: return False
    return None   # unknown (timeout)
def chi_lat(ns,time=60):
    bip=all(n%2==0 for n in ns)
    lo=2 if bip else 3
    for c in range(lo,6):
        f=feasible(ns,c,time)
        if f: return c,'exact'
        if f is None: return c,f'unknown at c={c}'
    return None
if __name__=='__main__':
    ns=list(map(int,sys.argv[1:])); print(ns, chi_lat(ns))
