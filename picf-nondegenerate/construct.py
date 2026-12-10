# End-to-end check of the proof that M_{1,l} = M*_{1,l}:
# for Pell matrices P = [[u, m v],[v, u]] and every l with d(inf,u/v) <= l <= d+S, build the walk of Lemma W,
# turn it into a word via the Farey path <-> ICF correspondence, close it with the paper's Lemma (c_l formula),
# and verify: all period entries nonzero, BEJ convergence, value +sqrt(m) (after negation if needed).
import sys, math
sys.path.insert(0,'.')
from geo import F, INF, mob, dist, geos, cf_eval, fund
def mmul(A,B): return (A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3], A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3])
def Mc(c): return (c,1,1,0)
def inv(A):
    a,b,c,d=A; det=a*d-b*c; return (d*det, -b*det, -c*det, a*det)  # det = +-1 so inverse = det*adj
def lemma_W(m,u,v,l):
    P=(u,m*v,v,u); w=F(u,v); d=dist(w); s=l-d; assert s>=0
    if d==1:
        wi=int(w); delta=m-wi*wi  # m = w^2 + delta
        for eps in (1,-1):
            if 2*wi+eps*s != delta*eps or s==0:
                return [INF]+[F(wi+eps*j) for j in range(s,0,-1)]+[w]
        raise Exception("d=1 fail")
    g=[INF]+[cf_eval(geos(w)[0][:k]) for k in range(1,d)]+[w]
    g1=int(g[1]); pi=mob(inv(P),g[d-1]); assert pi.denominator==1; pi=int(pi)
    eps=1
    choices=range(0,s+1) if d>=3 else ([0,s] if s>0 else [0])
    for s1 in choices:
        s2=s-s1
        if g1+eps*s1 != pi+eps*s2:
            walk=[INF]+[F(g1+eps*j) for j in range(s1,0,-1)]+g[1:d]+[mob(P,F(pi+eps*j)) for j in range(1,s2+1)]+[w]
            return walk
    raise Exception("no split")
def walk_to_word(walk):
    G=(1,0,0,1); word=[]
    for k in range(len(walk)-1):
        c=mob(inv(G),walk[k+1]); assert c is not INF and c.denominator==1, (walk,k,c)
        c=int(c); word.append(c); G=mmul(G,Mc(c))
    return word
def adjacent(x,y):
    def pq(z): return (1,0) if z is INF else (z.numerator,z.denominator)
    a,b=pq(x); c,d=pq(y); return abs(a*d-b*c)==1
def check(m,u,v,l):
    walk=lemma_W(m,u,v,l)
    assert len(walk)==l+1
    assert all(adjacent(walk[i],walk[i+1]) for i in range(l))
    assert all(walk[i+1]!=walk[i-1] for i in range(1,l))           # no backtracking
    word=walk_to_word(walk)                                          # c_0..c_{l-1}
    assert all(c!=0 for c in word[1:])
    # Lemma pell_fICF: C = M(c_1..c_{l-1}); normalize (u,v) so that alpha=v; c_l = c_0 + (u-gamma)/v
    C=(1,0,0,1)
    for c in word[1:]: C=mmul(C,Mc(c))
    al,ga,be,de=C[0],C[1],C[2],C[3]
    uu,vv=u,v
    if al==-vv: uu,vv=-uu,-vv
    assert al==vv and be==uu-word[0]*vv, (C,uu,vv,word)
    assert (uu-ga)%vv==0
    cl=word[0]+(uu-ga)//vv
    b=word[0]; a=word[1:]+[cl]
    assert cl!=0, ("closing zero",m,u,v,l,walk)
    # verify E = M(b) M(a) M(b)^-1 = [[U, m V],[V, U]], value +sqrt(m) (else negate all), BEJ convergence (ii),(iii)
    A=(1,0,0,1)
    for c in a: A=mmul(A,Mc(c))
    E=mmul(mmul(Mc(b),A),inv(Mc(b)))
    assert E[0]==E[3] and E[1]==m*E[2] and E[2]!=0
    if E[0]*E[2]<0: b=-b; a=[-c for c in a]
    for j in range(l):
        W=(1,0,0,1)
        for i in range(l): W=mmul(W,Mc(a[(j+i)%l]))
        assert W[2]!=0 or abs(W[3])<=1
    assert l%2==1 or E[0]!=0
    return True
if __name__=="__main__":
    Mmax=int(sys.argv[1]); K=int(sys.argv[2]); S=int(sys.argv[3]); n=0
    for m in range(2,Mmax+1):
        if math.isqrt(m)**2==m: continue
        u1,v1=fund(m); N1=u1*u1-m*v1*v1; u,v=u1,v1
        for k in range(1,K+1):
            w=F(u,v); d=dist(w); norm=N1**k
            if d<=14:
                for vv,uu in ((v,u),(-v,u)):      # P and P^{-1} type (u,-v)
                    for l in range(max(d,2),d+S+1):
                        if (-1)**l!=norm: continue
                        check(m,uu,vv,l); n+=1
            u,v=u*u1+m*v*v1, u*v1+v*u1
    print("all checks passed:",n,"(m, P, l) cases")
