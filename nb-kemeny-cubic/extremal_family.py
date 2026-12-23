import numpy as np,itertools,sys
from family_values import K,cl
# blocks: (size, edges, in, out)
def Kk(k,minus=False):
    e=cl(list(range(k)));
    if minus:e.remove((0,1))
    return k,e,0,1
B={'K4':Kk(4),'K4-':Kk(4,True),'K5':Kk(5),'K5-':Kk(5,True),'L':(3,[(0,1),(0,2),(1,2)],0,0),'D':(3,[(0,1),(0,2),(1,2)],0,1)}
def KE(n,ed):
    # allow degree 2 via tiny resistor
    d=np.zeros(n,int)
    for u,v in ed:d[u]+=1;d[v]+=1
    if d.min()>2:return K(n,ed)
    # suppress: use directed arcs trace for small, otherwise eps
    h=np.maximum(.5-1/d,0);E=np.array(ed);u,v=E.T;m=len(ed);N=n+m;L=np.zeros((N,N));eps=1e-7
    for w in(u,v):
        g=1/np.maximum(h[w],eps);a=n+np.arange(m);np.add.at(L,(a,a),g);np.add.at(L,(w,w),g);np.add.at(L,(a,w),-g);np.add.at(L,(w,a),-g)
    G=np.linalg.inv(L+1./N);D=np.diag(G);R=D[:,None]+D[None]-2*G;Re=R[n:,n:]
    # q via removal: R_uv in network, r=h_u+h_v ; q=1/(r+R')
    q=np.zeros(m);r=h[u]+h[v];Ruv=R[u,v]
    for i in range(m):
        if r[i]<1e-6:
            q[i]=np.nan
        else:
            x=1/Ruv[i]-1/r[i];q[i]=0 if x<1e-9 else 1/(r[i]+1/x)
    return Re,q,(2*Re.sum()+2*m*m-m)/(2*m),m
def build(s,t,blocks):
    A=list(range(s));C=list(range(s,s+t));e=cl(A)+cl(C);p=0;o=s+t
    for b in blocks:
        k,be,i,j=B[b];e+=[(x+o,y+o) for x,y in be]+[(p,o+i)];p=o+j;o+=k
    return o,e+[(p,s)]
def best(n,extra=('',)):
    r=[]
    for L in range(max(0,n//12-6),n//12+1):
        for ex in extra:
            bl=['K4']*L+[x for x in ex if x];used=sum(B[x][0] for x in bl);m=n-used
            for s in (m//2,m//2-1,m//2-2):
                if s<4: continue
                r.append((K(*build(s,m-s,bl)),s,m-s,L,ex))
    return max(r)
if __name__=="__main__":
    ex=[('',),('K5',),('K5-',),('K4-',)]
    prev=None
    for n in range(190,225):
        kn=K(n,cl(list(range(n))));b=best(n,ex);print(n,'%.4f %.4f %+.3f'%(kn,b[0],b[0]-kn),b[1:],flush=True)
