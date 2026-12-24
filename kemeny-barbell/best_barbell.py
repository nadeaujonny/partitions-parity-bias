"""Best barbell for 6<=n<=400, all clique orders (exact-formula floats, ties reported)."""
from barbell import *
f=sp.lambdify((a,b,N),formula()[0]);bad=[]
for v in range(6,401):
    L=sorted(((f(float(p),float(q),float(v-p-q)),p,q) for p in range(1,v) for q in range(1,p+1) if v-p-q>=0 and 2 not in(p,q)),reverse=True)
    k=(v+1)//3
    if L[0][1:]!=(k,k): bad.append((v,L[:2]))
    assert L[0][0]-L[1][0]>1e-3
print('n in 6..400 where the best barbell is not a=b=floor((n+1)/3) (K_2 ends counted as path):',bad)
