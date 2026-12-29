"""Local inequality for one regular cluster B (order lam-1) between two gaps with two gap vertices each.
Left gap: u,w at Pl +- dl/2, right gap at Pr +- dr/2.  Minimum over all inner potentials and dl, dr of
  energy(B and its edges) + corrections - 2 lam (Pr-Pl)   compared with  -lam^2/E*."""
import sympy as sp, numpy as np, itertools
h=sp.symbols('h',positive=True)
def Estar(lam):
    if lam is None: return None
def solve(expr,vars_):
    s=sp.solve([sp.diff(expr,v) for v in vars_],vars_,dict=True)[0]; return sp.factor(sp.simplify(expr.subs(s)))
X,R,L,m,dl,dr,a,b=sp.symbols('X R L m dl dr a b')
# ---- W1 (lam=2h): RR h-1, LL h-1, m ; both sides full. energy minus (lam/4)d^2 on each side
lam=2*h
E=(h-1)*2*(R-X)**2+(h-1)*2*L**2+2*m**2+2*(X-m)**2+(h-1)**2*(R-L)**2+(h-1)*((R-m)**2+(L-m)**2)
e=solve(E,[R,L,m]); Es=lam/2-1+3/(lam+1)
print("W1:",sp.simplify(e/X**2-Es))
# ---- W2 (lam=2h): left gap y_u=h-1,y_w=h+1, edge uw, credit (lam/4)dl^2 from the other side. RR h-2, LL h-1, z1,z2 (right both, left w)
u,w=dl/2,-dl/2
E=(h-2)*2*(R-X)**2+(h-1)*((L-u)**2+(L-w)**2)+2*(2*(a-X)**2+(a-w)**2)+(h-2)*(h-1)*(R-L)**2+2*(h-2)*(R-a)**2+2*(h-1)*(L-a)**2+dl**2+lam/4*dl**2
print("W2:",sp.simplify(solve(E,[R,L,a,dl])/X**2-Es))
# ---- W3 (lam=2k+1): y=(k,k+1), x=(k+1,k) ; edge uw weight 1/2 at each side
k=h; lam=2*k+1; mm=k+1
Es=((lam**2-lam+4)/sp.Integer(2)-(mm+1)/(2*mm**2-1))/(lam+1)
u,w=dl/2,-dl/2; U,W=X+dr/2,X-dr/2
E=(k-1)*((R-U)**2+(R-W)**2)+(k-1)*((L-u)**2+(L-w)**2)+(a-U)**2+(a-W)**2+(a-w)**2+(b-u)**2+(b-w)**2+(b-U)**2 \
 +(k-1)**2*(R-L)**2+(k-1)*((R-a)**2+(R-b)**2+(L-a)**2+(L-b)**2)+(dl**2+dr**2)/2
print("W3:",sp.simplify(solve(E,[R,L,a,b,dl,dr])/X**2-Es))
