import mpmath as mp
mp.mp.dps=400
def sig(q):
    s=mp.mpc(0); den=mp.mpc(1); n=0
    while True:
        if n>0: den*=(1+q**n)
        t=q**(n*(n+1)//2)/den; s+=t
        if n>10 and abs(t)<mp.mpf(10)**-60: return s
        n+=1
for zz in [mp.mpf('0.01'), mp.mpf('0.005'), mp.mpf('0.002'), mp.mpc('0.01','0.007'), mp.mpc('0.002','-0.0015')]:
    m=-2-6*zz-29*zz**2-211*zz**3
    print('z=',mp.nstr(zz,5),' (sigma(-e^-z)-expansion)/z^4 =',mp.nstr((sig(-mp.e**(-zz))-m)/zz**4,8))
