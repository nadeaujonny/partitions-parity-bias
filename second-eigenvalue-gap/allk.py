"""All connected graphs with 4 <= n <= N vertices: if lam_k >= 1 then mu_k >= lam_k + 1, for every k.
usage: python3 allk.py N [geng]"""
import numpy as np, subprocess, sys
GENG=sys.argv[2] if len(sys.argv)>2 else "geng"
for n in range(4,int(sys.argv[1])+1):
    p=subprocess.Popen([GENG,"-cq",str(n)],stdout=subprocess.PIPE); iu=[(i,j) for j in range(1,n) for i in range(j)]
    tot=0; worst=np.full(n,9.); arg=[None]*n
    while True:
        L=p.stdout.readlines(3_000_000)
        if not L: break
        B=np.frombuffer(b"".join(L),np.uint8).reshape(len(L),-1)[:,1:-1]-63
        bits=((B[:,:,None]>>np.arange(5,-1,-1))&1).reshape(len(L),-1)[:,:len(iu)].astype(float)
        A=np.zeros((len(L),n,n))
        for c,(i,j) in enumerate(iu): A[:,i,j]=A[:,j,i]=bits[:,c]
        D=np.zeros_like(A); D[:,range(n),range(n)]=A.sum(1)
        l=np.linalg.eigvalsh(A)[:,::-1]; m=np.linalg.eigvalsh(D-A)[:,::-1]; tot+=len(L)
        d=np.where(l>=1-1e-9,m-l-1,9.)
        for k in range(n):
            q=d[:,k].argmin()
            if d[q,k]<worst[k]: worst[k]=d[q,k]; arg[k]=L[q].strip().decode()
    print(n,tot,"graphs; smallest mu_k - lam_k - 1 over lam_k >= 1, k = 1..:",[(k+1,round(float(worst[k]),4)) for k in range(n) if worst[k]<9],flush=True)
    if worst.min()< -1e-9: print("COUNTEREXAMPLE",arg)
