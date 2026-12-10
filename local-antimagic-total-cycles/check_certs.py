# Standalone checker (no solver): every certificate must be a bijection onto 1..|V|+|E| whose vertex weights
# differ on every edge and take exactly chi distinct values. Since chi_lat >= chi always, this proves chi_lat = chi.
import json, sys
C=json.load(open(sys.argv[1])); ok=0
for name,c in C.items():
    E=[tuple(e) for e in c['edges']]; hv=c['vertex_labels']; he=c['edge_labels']; V=len(hv); N=V+len(E)
    assert sorted(hv+he)==list(range(1,N+1)), name
    w=hv[:]
    for (a,b),l in zip(E,he): w[a]+=l; w[b]+=l
    assert all(w[a]!=w[b] for a,b in E), name
    assert len(set(w))==c['chi'], name
    ok+=1; print(f"{name}: valid, {len(set(w))} weights {sorted(set(w))}")
print(ok,'certificates valid')
