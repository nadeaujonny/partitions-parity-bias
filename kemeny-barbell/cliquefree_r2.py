"""Triangle-free case (r=2) of cliquefree.py in closed form: expansion of K at order n and comparison of the candidates."""
import sympy as sp
k,n,z,D=sp.symbols('k n z D')
def R(p,q,i,j,same):
    P=(p,q);s=p+q
    return sp.Integer(2)/(s-P[i]) if same else (1-sp.Integer(1)/P[i] if False else (P[i]-1)/(P[i]*(s-P[i])))+(P[j]-1)/(P[j]*(s-P[j]))+(1/P[i]+1/P[j])/s
def core(p,q): # port in part of size p
    p,q=sp.sympify(p),sp.sympify(q);s=p+q
    D=2*p*q+1; a=q*(p-1)*R(p,q,0,0,True)+p*q*R(p,q,1,0,False)
    I=q**2*p*(p-1)*R(p,q,0,0,True)+p**2*q*(q-1)*R(p,q,1,1,True)+2*p*q*p*q*R(p,q,0,1,False)
    return D,a,I+2*a
def K(c1,c2,N):
    D1,a1,I1=c1;D2,a2,I2=c2
    return sp.cancel(sp.together((2*(N+1)*D1*D2+2*N*(N+1)*(D1+D2)+sp.Rational(4,3)*(N-1)*N*(N+1)+2*a1*(D2+2*N)+2*a2*(D1+2*N)+I1+I2)/(2*(D1+D2+2*N))))
def T(s,odd): return core((s+odd)/2,(s-odd)/2)   # Turan graph T_2(s), port in a largest part
print('checks:',K(core(3,2),core(2,2),3),sp.Rational(519,14))
for o1,o2 in ((0,0),(1,0),(1,1)):
    N=n/3+z;s=n-N;g=K(T((s+D)/2,o1),T((s-D)/2,o2),N);r=[]
    for e in (3,2,1):
        l=sp.limit(sp.cancel(g/n**e),n,sp.oo);r.append(sp.expand(l));g=sp.cancel(g-l*n**e)
    print('odd cores:',o1+o2,'coefficients of n^3, n^2, n:',r)
def val(s1,s2,N,p1,p2): return K(T(s1,p1),T(s2,p2),N)
A=val(2*k-1,2*k-1,2*k+3,1,1)
print('n=6k+1:  (2k-1,2k-1;2k+3) - (2k,2k;2k+1) ->',sp.limit(sp.cancel(A-val(2*k,2*k,2*k+1,0,0)),k,sp.oo))
print('n=6k+1:  (2k-1,2k-1;2k+3) - (2k,2k-1;2k+2) ->',sp.limit(sp.cancel(A-val(2*k,2*k-1,2*k+2,0,1)),k,sp.oo))
B=val(2*k,2*k,2*k+5,0,0)
print('n=6k+5:  (2k,2k;2k+5) - (2k+1,2k;2k+4) ->',sp.limit(sp.cancel(B-val(2*k+1,2*k,2*k+4,1,0)),k,sp.oo),'; - (2k+1,2k+1;2k+3) ->',sp.limit(sp.cancel(B-val(2*k+1,2*k+1,2*k+3,1,1)),k,sp.oo))
S=sp.Rational
for rr in range(6):
    L=[]
    for nn in range(-3,9):       # N=2k+nn
        for a in range(-8,12):   # s1=2k+a
            b=rr-nn-a            # s2=2k+b
            if b>a: continue
            zz=S(3*nn-rr,3);d=a-b;L.append((-zz**2/16+zz/4-S(d*d,16)-S(a%2+b%2,24),a,b,nn))
    L.sort(reverse=True);print('n=6k+%d best (s1,s2;N)-2k by the n-coefficient:'%rr,[(str(x[0]),)+x[1:] for x in L[:4]])
