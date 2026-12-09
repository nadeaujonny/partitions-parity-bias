from pairgf import *
def Q(i):  # non-strict with exactly 2i+2 parts, level i
    l=2*i+2; base=inv_qpoch(l)
    return shift([a-b for a,b in zip(shift(base,l),shift(base,T(l)))],i)
def neg(i):
    tot=[0]*(D+1)
    for l in (2*i+1,2*i+2):
        for j in range(0,l):
            for h in range(1,l):
                t=l-h
                if h>=2*j+2 and t>=2*j+2: tot=[a+b for a,b in zip(tot,shift(G(h,t),j))]
    tot=[a+b for a,b in zip(tot,shift(inv_qpoch(2*i+1),T(2*i+1)+i))]
    return tot
for i in range(1,9):
    d=[a-b for a,b in zip(Q(i),neg(i))]
    print(i,'neg at',[m for m in range(D+1) if d[m]<0][:8],'first',d[:28])
