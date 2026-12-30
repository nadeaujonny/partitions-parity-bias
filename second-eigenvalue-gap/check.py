"""All connected graphs with 6 <= n <= N vertices: mu - lam - 1 - g_k >= 0 for lam > 2.
usage: python3 check.py N [path of nauty's geng]   (numpy; N = 10 takes about two minutes)"""
import numpy as np, subprocess, sys
GENG=sys.argv[2] if len(sys.argv)>2 else "geng"
def run(n):
    p=subprocess.Popen([GENG,"-cq",str(n)],stdout=subprocess.PIPE); iu=[(i,j) for j in range(1,n) for i in range(j)]
    tot=big=0; res=[]; lem=0
    while True:
        L=p.stdout.readlines(4_000_000)
        if not L: break
        B=np.frombuffer(b"".join(L),np.uint8).reshape(len(L),-1)[:,1:-1]-63
        bits=((B[:,:,None]>>np.arange(5,-1,-1))&1).reshape(len(L),-1)[:,:len(iu)].astype(float)
        A=np.zeros((len(L),n,n)); 
        for c,(i,j) in enumerate(iu): A[:,i,j]=A[:,j,i]=bits[:,c]
        l=np.linalg.eigvalsh(A)[:,-2]; tot+=len(L); s=l>2+1e-9; big+=s.sum()
        if s.any():
            A=A[s];l=l[s];D=np.einsum('ijk->ij',A); La=-A; La[:,range(n),range(n)]+=D
            m=np.linalg.eigvalsh(La)[:,-2]; k=np.ceil(l-1e-9); g=(k+2-np.sqrt(k*k+4*k))/2; v=m-l-1-g
            G=np.array([x.strip() for x in L])[s]
            for q in np.argsort(v)[:3]: res.append((round(float(v[q]),6),G[q].decode(),round(float(l[q]),4),round(float(m[q]),4)))
            t=l>k-g+1e-9
            if t.any(): lem=min(lem or 9,(m-k-1)[t].min())
            res=sorted(res)[:4]
    print(n,tot,"connected graphs,",big,"with lam>2; smallest excess:",res,"; min mu-k-1 for lam>k-g:",lem,flush=True)
for n in range(6,int(sys.argv[1])+1): run(n)
