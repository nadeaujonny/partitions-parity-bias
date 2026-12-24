"""Second-order term of K_E for two cliques joined by a chain of K_4: (K_E - n^3/297)/n^2 -> 113/396."""
from family_values import K,barbell
print('113/396 =',113/396)
prev=None
for n in (300,600,1200,2400):
    L=n//12;s=(n-4*L)//2; v=K(*barbell(s,n-4*L-s,L)); c=(v-n**3/297)/n**2
    print(n,L,s,round(c,6),'Richardson',None if prev is None else round(2*c-prev,6),flush=True); prev=c
