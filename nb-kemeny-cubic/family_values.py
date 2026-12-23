# compare K_n with clique / K4-chain / clique, via fast kernel formula in numpy
import numpy as np
def K(n,ed):
    d=np.zeros(n,int)
    for u,v in ed:d[u]+=1;d[v]+=1
    assert d.min()>2
    h=.5-1/d;ed=np.array(ed);u,v=ed.T;r=h[u]+h[v];L=np.zeros((n,n));np.add.at(L,(u,u),1/r);np.add.at(L,(v,v),1/r);np.add.at(L,(u,v),-1/r);np.add.at(L,(v,u),-1/r)
    G=np.linalg.inv(L+1./n);a=h[v]/r;b=h[u]/r;m=len(ed)
    self_=h[u]*h[v]/r;Gee=self_+a*a*G[u,u]+b*b*G[v,v]+2*a*b*G[u,v]
    W=np.bincount(u,a,n)+np.bincount(v,b,n);S=2*m*Gee.sum()-2*(W@G@W+self_.sum());R=G[u,u]+G[v,v]-2*G[u,v];q=((1-R/r)/r).sum()
    return (2*S+2*m*m+m*q-m)/(2*m)
def cl(vs):return[(a,b) for i,a in enumerate(vs) for b in vs[i+1:]]
def barbell(s,t,L):
    n=s+t+4*L;A=list(range(s));B=list(range(s,s+t));e=cl(A)+cl(B);p=0
    for i in range(L):
        q=[s+t+4*i+j for j in range(4)];e+=cl(q)+[(p,q[0])];p=q[1]
    return n,e+[(p,s)]
if __name__=="__main__":
    for n in (20,60,100,120,140,160,180,200,240,300):
        kn=K(n,cl(list(range(n))));best=max((K(*barbell(s,n-4*L-s,L)),s,n-4*L-s,L) for L in range(0,n//8) for s in [(n-4*L)//2] )
        print(n,round(kn,2),'barbell',best, 'ratio n^3/297: %.3f'%(best[0]*297/n**3),flush=True)
    print("limit check: K*297/n^3 for balanced clique/K4-chain/clique")
    for n in (600,1200,2400):
        L=round(n/12);s=(n-4*L)//2;print(n,K(*barbell(s,n-4*L-s,L))*297/n**3,flush=True)
