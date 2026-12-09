from cand import parts
def strict(x): return all(x[i]>x[i+1] for i in range(len(x)-1))
for m in (10,16,22,28):
    a=b=ok=0
    for t in range(1,m):
        for k in parts(m-t):
            L=len(k)
            if L<2*t: continue
            if not strict(k[-min(2*t+1,L):]): continue
            if L==2*t: a+=1
            elif strict(k[2*t:]): ok+=1
            else: b+=1
    print(m,'identity ok',ok,'(a) strict 2t parts',a,'(b) repeated head beyond 2t',b)
