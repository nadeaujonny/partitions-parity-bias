import numpy as np, nbk_resist as R, sys, collections
def fA(ker):
    V=1+max(map(max,ker));d=np.zeros(V)
    for u,v in ker:d[u]+=1;d[v]+=1
    h=.5-1/d;L=np.zeros((V,V))
    for u,v in ker:
        if u!=v:
            g=1/(h[u]+h[v]);L[u,u]+=g;L[v,v]+=g;L[u,v]-=g;L[v,u]-=g
    G=np.zeros((V,V))
    if V>1:G[:-1,:-1]=np.linalg.inv(L[:-1,:-1])
    E=len(ker);w=np.zeros((E,V));q=np.zeros(E);s0=np.zeros(E)
    for e,(u,v) in enumerate(ker):
        s=h[u]+h[v];w[e,u]+=h[v]/s;w[e,v]+=h[u]/s;s0[e]=h[u]*h[v]/s;q[e]=(1-(G[u,u]+G[v,v]-2*G[u,v])/s)/s
    g=w@G@w.T+np.diag(s0);D=np.diag(g);return 2*(D[:,None]+D[None]-2*g)+2+(q[:,None]+q[None])/2,q
def alpha(ker):
    A,q=fA(ker);S=R.qpf(A,np.zeros(len(ker)),1.0);k=len(S)
    M=np.zeros((k+1,k+1));M[:k,:k]=2*A[np.ix_(S,S)];M[:k,k]=-1;M[k,:k]=1;y=np.linalg.solve(M,np.r_[np.zeros(k),1.]);mu=np.zeros(len(ker));mu[S]=y[:k];return y[k]/2,mu,A,q
def delete(ker,e):
    """delete non-bridge edge e, prune degree 1, suppress degree 2; None if disconnected/degenerate"""
    ed=[list(x) for i,x in enumerate(ker) if i!=e]
    while True:
        d=collections.Counter(x for a in ed for x in a)
        one=[v for v in d if d[v]==1]
        if one:
            ed=[a for a in ed if one[0] not in a];continue
        two=[v for v in d if d[v]==2 and not any(a==[v,v] for a in ed)]
        if not two:break
        v=two[0];x=[a for a in ed if v in a];ed=[a for a in ed if v not in a];o=[(a[0] if a[1]==v else a[1]) for a in x];ed.append(o)
    vs=sorted({x for a in ed for x in a});m={v:i for i,v in enumerate(vs)}
    ed=[tuple(sorted((m[a],m[b]))) for a,b in ed]
    p=list(range(len(vs)))
    def f(x):
        while p[x]!=x:x=p[x]
        return x
    for a,b in ed:p[f(a)]=f(b)
    return ed if ed and len({f(x) for x in p})==1 else None
if __name__=="__main__":
    import glob
    for c in map(int,sys.argv[1:]):
        worst=[];tot=0;cub=[]
        for ker in R.readbin(sorted(glob.glob(f"b/b{c}_v*.bin"))):
            a,mu,A,q=alpha(ker);best=-9;who=None
            for e in range(len(ker)):
                if q[e]<1e-9:continue            # bridge
                k=delete(ker,e)
                if k is None or len(k)-(1+max(map(max,k)))+1!=c-1:continue
                b=alpha(k)[0]
                if b>best:best=b;who=e
            worst.append((a-best,a,ker,who,round(float(mu[who]),3)));tot+=1
        worst.sort(key=lambda x:-x[0]);print(c,tot,"max loss",worst[0][0],"count loss>0.5:",sum(x[0]>.5+1e-9 for x in worst),"=0.5:",sum(abs(x[0]-.5)<1e-9 for x in worst))
        for x in worst[:8]:print("  ",x)
