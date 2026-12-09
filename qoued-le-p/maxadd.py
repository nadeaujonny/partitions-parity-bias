import sys
from conj import Sp
from cand import parts, srt
def f(rho,r): return srt((rho[0]+r,)+rho[1:])
for m in range(1,int(sys.argv[1])+1):
    seen={}; bad=None
    for rho,r in Sp(m):
        if r==0: continue
        nu=f(rho,r)
        if nu in seen: bad=(seen[nu],(rho,r),nu); break
        seen[nu]=(rho,r)
    comp=[rho for rho,r in Sp(m) if r==0]
    hitcomp=sum(1 for c in comp if c in seen)
    free=sum(1 for nu in parts(m) if nu not in seen)
    print(m,'collision' if bad else 'inj', bad if bad else '', 'complete hit:',hitcomp,'free:',free,'#complete:',len(comp))
    if bad: break
