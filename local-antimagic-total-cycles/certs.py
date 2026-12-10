# Re-solve the sC_n cases that were solved, and save each labeling as a certificate (JSON) + verify it with a standalone checker.
import json, sys, re
from ortools.sat.python import cp_model
from sweep2 import graph_multi
def solve_cert(comps,c,tl=90):
    V,E=graph_multi(comps); N=V+len(E); m=cp_model.CpModel()
    hv=[m.NewIntVar(1,N,'') for i in range(V)]; he=[m.NewIntVar(1,N,'') for j in E]
    m.AddAllDifferent(hv+he)
    inc=[[] for _ in range(V)]
    for j,(a,b) in enumerate(E): inc[a].append(j); inc[b].append(j)
    mw=N*3; w=[m.NewIntVar(1,mw,'') for i in range(V)]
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
    if s.Solve(m) in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return {'edges':E,'vertex_labels':[s.Value(x) for x in hv],'edge_labels':[s.Value(x) for x in he]}
    return None
def main():
    certs={}
    
    for line in open('sCn.txt'):
        if 'chi_lat=' not in line: continue
        comps=re.findall(r'C\((\d+),\)',line); n=int(comps[0]); sct=len(comps)
        c=2 if n%2==0 else 3
        cert=solve_cert([(n,)]*sct,c)
        if cert: certs[f'{sct}C_{n}']=dict(chi=c,**cert); print(f'{sct}C_{n} certificate saved',flush=True)
        else: print(f'{sct}C_{n} re-solve timed out',flush=True)
    json.dump(certs,open('sCn_certificates.json','w'))
if __name__=='__main__': main()
