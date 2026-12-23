"""Finite part of the clique-free theorem in nb-kemeny-note/nb-kemeny-cubic-sharp.pdf (rational arithmetic, about 15 s).
cls = tf (triangle-free, rho = 2/15) or k4f (K4-free, rho = 1/6). kind: cc two separators, ec one end and one separator, ee two ends.
Prints the sizes k = 2+t+u for which the bound is not negative; these are covered by the enumerations end_pieces.cpp (ec) and class_blocks.cpp (ee)."""
from fractions import Fraction as F
import functools
h=lambda d:F(1,2)-F(1)/d
# for tangent point d0: half*h(d) <= A+B d ; Gam = min over (d,r) of (A+B d - (1/2-r/8) h(d))/r, r=1,2, d>=2+r
TAN=[]
for d0 in [F(k,4) for k in range(8,61)]:
    B=1/(2*d0*d0);A=F(1,4)-1/d0
    G=min([A+B*d-F(3,8)*h(d) for d in range(3,80)]+[(A+B*d-F(1,4)*h(d))/2 for d in range(4,80)])
    TAN.append((A,B,max(G,F(0))))
@functools.lru_cache(None)
def inner(t,G,N1): # max over X of min over tangents
    best=None
    for X in range(0,N1+1):
        v=min(A*t+B*(2*t+G+2*N1+2*X)-4*Ga*X for A,B,Ga in TAN)
        if best is None or v>best: best=v
    return best
def nonempty(cls,t,a0):
    if a0: return 0
    return t-1 if cls!='tf' else max(0,-(-(t-3)//2))
def run(cls,rho,base,N=22):
    B=F(base);sh=(F(1,2)-2/B+4/B**2)/2-rho/2;cut=lambda x:sh+F(x)/B**2
    end=lambda x:F(3,2)*h(3+x)-rho
    mx={}
    def rec(t,u,x,y,G,N1,tag):
        b=inner(t,G,N1)-rho*(t+u);k=2+t+u
        for kind,v in (('cc',cut(x)+cut(y)+b),('ec',max(end(x)+cut(y),end(y)+cut(x))+b),('ee',end(x)+end(y)+b)):
            key=(kind,k)
            if key not in mx or v>mx[key][0]: mx[key]=(v,(tag,t,u,x,y,G))
    for u in range(N):
        if cls=='tf':
            for z in range(u+1): rec(2,u,z,z,2*(u-z),0,'I')
        if cls=='k4f':
            for i in range(u+1):
                for j in range(u-i+1): rec(1,u,u-j,u-i,i+j,0,'I1')
            rec(2,u,u,u,2*u,0,'I2 no chord')
            for z in range(u+1): rec(2,u,z,z,z+2*(u-z),1,'I2 chord')
        o,o1={'tf':(4,2),'k4f':(6,4),'all':(6,4)}[cls]
        for t in range(2,N):
            for x in range(u+1):
                for y in range(u-x+1):
                    e=x+y
                    if t>2: rec(t,u,x,y,o*(u-e)+o1*e,nonempty(cls,t,False),'II')
                    rec(t,u,x,y,(o//2)*(u-e)+(o1//2)*e if t>2 else 2*(u-e)//(2 if cls=='tf' else 1)+(o1//2)*e,0,'II edge')
    print(cls,'rho =',rho)
    for key in sorted(mx): 
        if mx[key][0]>=0: print('   bound not negative:',key,'%.4f'%float(mx[key][0]),mx[key][1])
    pos={kind:sorted(k for (kd,k),v in mx.items() if kd==kind and v[0]>=0) for kind in ('cc','ec','ee')}
    return pos
if __name__=="__main__":
    a=run('tf',F(2,15),4);b=run('k4f',F(1,6),4)
    assert not a['cc'] and not b['cc'] and max(a['ec'])<=9 and max(a['ee'])<=13 and max(b['ec'])<=7 and max(b['ee'])<=9
    print("OK: everything else is negative for t,u < 22")
