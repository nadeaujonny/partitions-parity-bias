"""All regular cluster types with at most MAX special vertices: lam*(local minimum + lam^2/E*), claimed >= 1 for non-winners, 0 for winners."""
import numpy as np, itertools, sys
S=[(),(0,),(1,),(0,1)]
def formula(lam):
    m=(lam+1)//2
    return (lam*lam-lam+4)/2-(0 if lam%2==0 else (m+1)/(2*m*m-1))
def types(lam,maxsp):
    sp=[(r,l) for r in S for l in S if r and l]
    for n in range(maxsp+1):
        for c in itertools.combinations_with_replacement(range(9),n):
            v=[sp[i] for i in c]
            if sum(len(r)+len(l)-2 for r,l in v)!=2: continue
            A=lam-sum(len(r) for r,_ in v);B=lam-sum(len(l) for _,l in v)
            if A%2 or B%2 or A//2+B//2+n!=lam-1: continue
            yield A//2,B//2,v
def side(v,k):  # number at vertex 0 minus number at vertex 1 of the gap on side k
    return sum((0 in t[k])-(1 in t[k]) for t in v)
def localmin(lam,a,b,v,kindl,kindr):
    # variables: R,L,specials..., dl,dr ; Pl=0, Pr=X; minimise over X as well: E - 2 lam X
    n=len(v);N=n+5; iR,iL,idl,idr,iX=0,1,n+2,n+3,n+4
    Q=np.zeros((N,N));g=np.zeros(N)
    def sq(vec,w):  # w*(vec.x)^2
        nonlocal Q; vec=np.array(vec);Q+=w*np.outer(vec,vec)
    def e(i,c=1.): z=np.zeros(N);z[i]=c;return z
    cn=[a,b]+[1]*n; rs=[(0,1),()]+[t[0] for t in v]; ls=[(),(0,1)]+[t[1] for t in v]
    ex=[i+2 for i,t in enumerate(v) if len(t[0])+len(t[1])==3]
    ex4=[i for i,t in enumerate(v) if len(t[0])+len(t[1])==4]
    for i in range(n+2):
        for j in range(i):
            if len(ex)==2 and {i,j}==set(ex): continue
            sq(e(i)-e(j),cn[i]*cn[j])
        for q in rs[i]: sq(e(i)-e(iX)-e(idr,.5 if q==0 else -.5),cn[i])
        for q in ls[i]: sq(e(i)-e(idl,.5 if q==0 else -.5),cn[i])
    g[iX]-=2*lam
    for i,kind,k,sgn in ((idl,kindl,1,-1),(idr,kindr,0,1)):
        s=side(v,k)
        if lam%2==0:
            if s!=0: sq(e(i),lam/4+1)            # credit from the equal side, whole edge uw
            elif kind=='give': sq(e(i),-(lam/4-1))
            elif kind=='giveall':
                sq(e(i),-lam/4)
        else:
            sq(e(i),.5)
            if kind=='P': g[i]-=sgn*s*1.0         # telescoping linear term 
    try:
        w=np.linalg.eigvalsh(Q)
    except Exception: return None
    x,res,rk,_=np.linalg.lstsq(2*Q,-g,rcond=1e-13)
    if np.linalg.norm(2*Q@x+g)>1e-6*lam or w[0]<-1e-6: return None
    return x@Q@x+g@x
for lam in map(int,(sys.argv[1:] or [200,201,2000,2001])):
    E=formula(lam)/(lam+1);out={}
    for a,b,v in types(lam,5):
        n21=sum(len(r)+len(l)==3 for r,l in v);n22=sum(len(r)+len(l)==4 for r,l in v);n11=len(v)-n21-n22
        sl,sr=side(v,1),side(v,0)
        if lam%2==0:
            if abs(sl) not in(0,2) or abs(sr) not in (0,2): continue
            z=(sl!=0)+(sr!=0); win=(n11==0 and ((n22==1) or z==1))
            kinds=[('giveall' if win else 'give',)*2]
            pred=4*(2+n11+.75*n21+n22-z/2-3)
        else:
            if abs(sl)!=1 or abs(sr)!=1: continue
            kinds=[(p,q) for p in 'QP' for q in 'QP']; pred=None
        for kl,kr in kinds:
            if lam%2:
                p=(kl=='P')+(kr=='P'); win=(n11==0 and n21==2 and p==0); pred=4*(2+n11+.75*n21+n22-3)-2+p
            val=localmin(lam,a,b,v,kl,kr)
            key=(n11,n21,n22,z if lam%2==0 else p,win,round(pred,3))
            val=None if val is None else lam*(val+lam*lam/E)
            out.setdefault(key,[]).append(val)
    print("lam",lam)
    for k in sorted(out):
        q=out[k]; print("  n11,n21,n22,z/p,win,pred:",k,"count",len(q),"unbounded",sum(x is None for x in q),"range",["%.4f"%f(x for x in q if x is not None) for f in (min,max)] if any(x is not None for x in q) else None)
