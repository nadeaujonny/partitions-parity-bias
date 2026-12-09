from akms import *
from collections import Counter
def fam(mu):
    U=[x for x in mu if x%2]; V=[x for x in mu if x%2==0]; s,t=len(U),len(V)
    if s==1 and t%2==0 and t>=2 and U[0]<=V[0]+t+1: return 'F2'
    if t%2==1 and s==t and U[-1]==V[0]+1: return 'F1'
    if t%2==1 and s>t:
        c=(s-t)//2
        if U[s-c-1]==U[s-c]: return 'F3'
    if t%2==1 and s<t:
        c=(t-s)//2
        if V[c-1]==V[c]+2: return 'F4'
    return 'other(s=%d,t=%d)'%(s,t) if t%2==0 else 'X'
for n in range(13,46,2):
    L=list(parts_ge2(n)); EO=[l for l in L if is_eo(l)]
    img=set(phi(l)[0] for l in EO)
    spare=[l for l in L if is_oe(l) and not allodd(l) and l not in img]
    bad=[l for l in EO if allodd(phi(l)[0])]
    print(n,len(bad),Counter(fam(m) for m in spare))
