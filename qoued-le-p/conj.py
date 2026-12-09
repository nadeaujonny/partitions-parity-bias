import sys
from cand import parts, S, srt
def conj(l):
    return tuple(sum(1 for x in l if x>=j) for j in range(1,(l[0] if l else 0)+1))
def Sp(m):
    out=[]
    for r in range(0,m+1):
        for rho in parts(m-r):
            vals=set(rho); M=max(rho) if rho else 0
            if r==0:
                if vals==set(range(1,M+1)): out.append((rho,0))
            else:
                if M<2*r: continue
                if all(v in vals for v in range(2*r+1,M+1)): out.append((rho,r))
    return out
if __name__=='__main__':
    for m in range(1,16): assert len(Sp(m))==len(S(m)),m
    print('conjugate model counts agree m<=15')
    F={'insert r':lambda rho,r: srt(rho+((r,) if r else ())),
       'add1 first r':lambda rho,r: srt(tuple(x+1 if i<r else x for i,x in enumerate(rho))),
       'add1 last r':lambda rho,r: srt(tuple(x+1 if i>=len(rho)-r else x for i,x in enumerate(rho))),
       'add r to max':lambda rho,r: srt((rho[0]+r,)+rho[1:]) if rho else (),
       'append 1^r':lambda rho,r: srt(rho+(1,)*r),}
    for name,f in F.items():
        bad=None
        for m in range(1,int(sys.argv[1])+1):
            seen={}
            for rho,r in Sp(m):
                nu=f(rho,r); assert sum(nu)==m
                if nu in seen: bad=(m,seen[nu],(rho,r),nu); break
                seen[nu]=(rho,r)
            if bad: break
        print(name,bad)
