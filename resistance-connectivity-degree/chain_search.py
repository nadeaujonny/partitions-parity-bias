"""Best periodic chains of clusters for edge-connectivity L (min degree >= L).
Cells i=0..m-1 (sizes n_i, potential x_i), copy k has potential x_i+k. b_e = number of edges between two
cells (0..n_i n_j) or inside a cell. Minimise c = N * energy per period (resistance per vertex = 1/c).
Alternate: LP in b for fixed x (degrees >= L on average in each cell, every potential cut >= L), then exact x for fixed b.
Usage: nt.py worker seconds_per_round outdir L1 L2 ...   (loops forever over the L's until TIME LIMIT hours env NT_HOURS)"""
import sys, os, time, json, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
def build(n):
    m=len(n); E=[];cap=[]
    for i in range(m):
        if n[i]>1: E.append((i,i,0)); cap.append(n[i]*(n[i]-1)//2)
        for k in (0,1,2):
            for j in range(m):
                if k==0 and j<=i: continue
                if k==2 and j>i: continue
                E.append((i,j,k)); cap.append(n[i]*n[j])
    return E,np.array(cap,float)
def solve_x(m,E,b):
    A=np.zeros((m,m)); r=np.zeros(m); c=0.
    for (i,j,k),w in zip(E,b):
        if w<1e-9 or (i==j and k==0): continue
        c+=w*k*k
        if i!=j:
            A[i,i]+=w;A[j,j]+=w;A[i,j]-=w;A[j,i]-=w
            r[i]+=w*k; r[j]-=w*k     # energy w (x_j+k-x_i)^2
    A[0,:]=0;A[0,0]=1;r[0]=0
    try: x=np.linalg.solve(A,r)
    except np.linalg.LinAlgError: return None,1e18
    e=sum(w*(x[j]+k-x[i])**2 for (i,j,k),w in zip(E,b) if w>0)
    return x,e
def lp(n,L,E,cap,x,integ=False):
    m=len(n); cost=np.array([(x[j]+k-x[i])**2 for i,j,k in E])
    rows=[];lo=[]
    for i in range(m):
        r=np.zeros(len(E))
        for t,(a,c,k) in enumerate(E):
            r[t]=(a==i)+(c==i)
        rows.append(r);lo.append(L*n[i])
    f=np.sort(np.unique(np.round(x%1.0,9))); 
    mids=[(f[t]+f[t+1])/2 for t in range(len(f)-1)]+[((f[-1]+f[0]+1)/2)%1]
    for t0 in mids:
        r=np.zeros(len(E))
        for t,(a,c,k) in enumerate(E):
            u,v=x[a],x[c]+k
            if u>v:u,v=v,u
            r[t]=np.floor(v-t0)-np.floor(u-t0)
        rows.append(r);lo.append(L)
    s=milp(cost,constraints=LinearConstraint(np.array(rows),np.array(lo),np.inf),bounds=Bounds(0,cap),integrality=np.ones(len(E)) if integ else None,options={"time_limit":10})
    return (s.x,s.fun) if s.x is not None else (None,1e18)
def ev(n,L,x,integ=False,it=12):
    n=[int(a) for a in n];E,cap=build(n);best=1e18;bb=None;N=sum(n)
    for _ in range(it):
        b,_e=lp(n,L,E,cap,x,integ)
        if b is None: break
        if integ:b=np.round(b)
        x2,e=solve_x(len(n),E,b)
        if x2 is None or e>best-1e-9: break
        # the cuts at the new potentials must hold too
        best=e;bb=(b.copy(),x2.copy());x=x2
    if bb is None: return 1e18,None,x
    # valid only if cuts hold at the final potentials: recheck
    b,xf=bb; fr=np.sort(np.unique(np.round(xf%1.0,7)))
    for t0 in [(fr[t]+fr[t+1])/2 for t in range(len(fr)-1)]+[((fr[-1]+fr[0]+1)/2)%1]:
        s=0
        for (a,c,k),w in zip(E,b):
            u,v=xf[a],xf[c]+k
            if u>v:u,v=v,u
            s+=w*(np.floor(v-t0)-np.floor(u-t0))
        if s<L-1e-6: return 1e18,None,xf
    return N*best,bb,xf
def anneal(L,rng,T,seed_state=None):
    t0=time.time()
    if seed_state: n,x=list(seed_state[0]),np.array(seed_state[1])
    else:
        m=rng.integers(2,8); big=rng.integers(1,3 if m>3 else 2)
        n=[max(1,int(L*rng.uniform(.7,1.1)/1)) if i in set((np.arange(big)*m//big).tolist()) else int(rng.integers(1,max(2,int(L**.5)+2))) for i in range(m)]
        x=np.sort(rng.random(m));x-=x[0]
    cur,bb,x=ev(n,L,x);best=(cur,list(n),x.copy())
    while time.time()-t0<T:
        fr=(time.time()-t0)/T; temp=.03*L*L*(1-fr)**2+1e-3
        n2=list(n);x2=x.copy();r=rng.random()
        if r<.55:
            for _ in range(rng.integers(1,3)):
                i=rng.integers(len(n2));n2[i]=max(1,n2[i]+int(rng.choice([-2,-1,1,2])))
        elif r<.7 and len(n2)<9:
            i=rng.integers(len(n2));q=int(rng.integers(1,max(2,n2[i])));q=min(q,3) if rng.random()<.7 else q
            if n2[i]>q: n2[i]-=q
            n2.append(q);x2=np.append(x2,x2[i]+rng.normal(0,.15))
        elif r<.82 and len(n2)>2:
            i=rng.integers(1,len(n2)); j=rng.integers(len(n2))
            if j!=i and rng.random()<.6: n2[j]+=n2[i]
            del n2[i]; x2=np.delete(x2,i)
        else: x2=x2+np.r_[0,rng.normal(0,.12,len(x2)-1)]
        if sum(n2)>3*L+6: continue
        c,b2,x3=ev(n2,L,x2)
        if c<cur or rng.random()<np.exp(-(c-cur)/temp):
            cur,n,x=c,n2,x3
            if c<best[0]-1e-9: best=(c,list(n),x.copy())
    return best
if __name__=="__main__":
    w=int(sys.argv[1]);T=float(sys.argv[2]);out=sys.argv[3];Ls=[int(a) for a in sys.argv[4:]]
    rng=np.random.default_rng(1000+w);end=time.time()+3600*float(os.environ.get("NT_HOURS","1"))
    B={}
    rd=0
    while time.time()<end:
        for L in Ls:
            seed=None
            if rd%3==2 and L in B: seed=(B[L][1],B[L][2])
            c,n,x=anneal(L,rng,T,seed)
            if c<1e17:
                ci,bi,xi=ev(n,L,x,True)
                o=B.get(L)
                if o is None or c<o[0]-1e-7: B[L]=(c,n,x.tolist())
                E,_c=build(n)
                rec=dict(L=L,round=rd,lp=round(c,6),int=round(ci,6) if ci<1e17 else None,n=n,x=[round(float(a),5) for a in (xi if bi else x)],
                         b=[[*e,int(v)] for e,v in zip(E,bi[0]) if v>.5] if bi else None,t=round(time.time()))
                with open(f"{out}/w{w}.jsonl","a") as f:f.write(json.dumps(rec)+"\n")
            if time.time()>end:break
        rd+=1
    open(f"{out}/done.txt","a").write(f"w{w} done rounds={rd}\n")
