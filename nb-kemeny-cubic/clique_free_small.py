"""Exact (rational) check of all blocks with k<=7 vertices for the clique-free theorem: R <= 2k/15 (triangle-free), k/6 (K4-free). Needs networkx."""
from cubic_sharp import *
def cf(G,r):
    from networkx import find_cliques
    return max(len(c) for c in find_cliques(G))<=r
for r,rho in((2,F(2,15)),(3,F(1,6))):
    n=0;eq=set()
    for G in graph_atlas_g():
        k=G.number_of_nodes()
        if k==0 or not nx.is_connected(G) or not cf(G,r): continue
        for a in G:
            for b in G:
                if b<a: continue
                x=block_R(G,a,b)
                if x is None: continue
                n+=1;assert x<=rho*k,(G.edges,a,b)
                if x==rho*k: eq.add((k,tuple(sorted(G.edges)),a==b))
    print("K%d-free, exact, k<=7:"%(r+1),n,"cases, equality:",[(k,len(e),s) for k,e,s in eq])
