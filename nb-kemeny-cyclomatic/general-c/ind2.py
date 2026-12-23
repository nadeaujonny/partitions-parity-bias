import numpy as np, nbk_resist as R, sys, glob
from ind import fA, delete
def S(ker):
    A,q=fA(ker);Rm=(A-2-(q[:,None]+q[None])/2)/2;n=len(ker)
    s=R.qpf(Rm,np.zeros(n),1.0);k=len(s);M=np.zeros((k+1,k+1));M[:k,:k]=2*Rm[np.ix_(s,s)];M[:k,k]=-1;M[k,:k]=1
    y=np.linalg.solve(M,np.r_[np.zeros(k),1.]);mu=np.zeros(n);mu[s]=y[:k];return y[k]/2,mu,Rm,q
if __name__=="__main__":
  for c in map(int,sys.argv[1:]):
    W=[];top=[];pick={}
    for ker in R.readbin(sorted(glob.glob(f"b/b{c}_v*.bin"))):
        a,mu,Rm,q=S(ker);top.append((a,ker));L=[]
        for e in range(len(ker)):
            if q[e]<1e-9:continue
            k=delete(ker,e)
            if k is None or len(k)-(1+max(map(max,k)))+1!=c-1:continue
            L.append((S(k)[0],e))
        b,e=max(L);W.append((a-b,a,ker,e,round(float(mu[e]),3)))
        # weaker choice: only deletions of zero-mass edges
        z=[x for x in L if mu[x[1]]<1e-9];pick.setdefault("zero" if z and a-max(z)[0]<=.25+1e-9 else "no",[]).append((a,ker))
    top.sort(key=lambda x:-x[0]);W.sort(key=lambda x:-x[0]);print("c",c,"max S",top[0][0],"target",c/4-5/24,"n at top",sum(x[0]>top[0][0]-1e-9 for x in top),"over target",sum(x[0]>c/4-5/24+1e-9 for x in top))
    for x in top[:4]:print("   top",x)
    print(" max loss",W[0][0],"over 1/4:",sum(x[0]>.25+1e-9 for x in W),"; zero-mass deletion enough:",{k:len(v) for k,v in pick.items()})
    for x in W[:3]:print("   ",x)
    for x in pick.get("no",[])[:5]:print("   nozero",x)
