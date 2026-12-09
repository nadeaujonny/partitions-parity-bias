import sympy as sp
q=sp.symbols('q')
def qp(l): return sp.prod([1-q**k for k in range(1,l+1)])
T=lambda t:t*(t+1)//2
def G(h,t): return q**(T(t)+h*t)*(1-q**h)/qp(h+t)
def per_len(l):
    tot=0
    for j in range(0,l+1):
        for h in range(1,l):
            t=l-h
            if l>=2*j+2 and h<=2*j+1 and t<=2*j+1: tot+=q**j*G(h,t)
            if h>=2*j+2 and t>=2*j+2: tot-=q**j*G(h,t)
        if l==2*j+1: tot-=q**(j+T(l))/qp(l)
    return tot
for i in range(1,5):
    e=sp.factor(sp.together(per_len(2*i+1)+per_len(2*i+2)))
    num,den=sp.fraction(e)
    print('pair',2*i+1,2*i+2,':', e)
