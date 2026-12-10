# Independent BFS with explicit stacks and per-disk colors (no peg-color compression).
from collections import deque
def opt(n):
    start=(tuple((d,0) for d in range(n-1,-1,-1)),(),())   # stacks bottom->top, (size,color)
    dist={start:0}; q=deque([start]); best={}
    while q:
        s=q.popleft(); d=dist[s]
        if not s[0] and not s[1] and len(s[2])==n:
            cols={c for _,c in s[2]}
            if len(cols)==1:
                r=cols.pop(); best.setdefault(r,d)
                if len(best)==3: return best
        for p in range(3):
            if not s[p]: continue
            size,c=s[p][-1]; nc=(c+1)%3
            for t in range(3):
                if t==p: continue
                if s[t] and (s[t][-1][0]<size or s[t][-1][1]!=nc): continue
                st=list(s); st[p]=s[p][:-1]; st[t]=s[t]+((size,nc),); ns=tuple(st)
                if ns not in dist: dist[ns]=d+1; q.append(ns)
    return best
for n in range(1,8): b=opt(n); print(n,b.get(0),b.get(1),b.get(2))
