import sys,time
N=int(sys.argv[1])
def sep(N, upper_odd, upper_distinct, lower_distinct, minpart):
    # parts >= minpart; upper class parity/distinctness above lower class; BW convention (pure allowed)
    A=[0]*(N+1); A[0]=1; B=[0]*(N+1)   # A: only upper parts so far (descending sizes), B: some lower part chosen
    for s in range(N,minpart-1,-1):
        isodd = s%2==1
        if isodd==upper_odd:
            if upper_distinct:
                for i in range(N,s-1,-1): A[i]+=A[i-s]
            else:
                for i in range(s,N+1): A[i]+=A[i-s]
        else:
            if lower_distinct:
                for i in range(N,s-1,-1): B[i]+=A[i-s]+B[i-s]
            else:
                # unrestricted multiplicity of s, at least one copy, from A or B
                C=[A[i]+B[i] for i in range(N+1)]
                # new B = B + sum_{t>=1} x^{ts} C  -> D = C*x^s/(1-x^s)
                D=[0]*(N+1)
                for i in range(s,N+1): D[i]=C[i-s]+D[i-s]
                for i in range(N+1): B[i]+=D[i]
    return A,B
t=time.time()
# Q^eu_od: upper even unrestricted, lower odd distinct, parts>=2
A1,B1=sep(N,False,False,True,2); qeu_od_BW=[A1[i]+B1[i] for i in range(N+1)]; qeu_od_A=B1   # A: needs a lower part
A2,B2=sep(N,True,False,True,2) ; # Q^ou_ed: upper odd unrestricted, lower even distinct
qou_ed_BW=[A2[i]+B2[i] for i in range(N+1)]; qou_ed_A=B2
A3,B3=sep(N,True,True,False,2); qod_eu=[A3[i]+B3[i] for i in range(N+1)]  # Q^od_eu: upper odd distinct, lower even unrestricted (same both conv.)
A4,B4=sep(N,False,True,False,1); ped_ou_BW=[A4[i]+B4[i] for i in range(N+1)]  # P^ed_ou unitary: upper even distinct, lower odd unrestricted
A5,B5=sep(N,True,False,True,1); pou_ed_BW=[A5[i]+B5[i] for i in range(N+1)]  # P^ou_ed: upper odd unrestricted, lower even distinct
print('checks n=8,9:',qeu_od_BW[8],qou_ed_BW[8],qou_ed_BW[9], 'qod_eu(9)=',qod_eu[9])
f1=[n for n in range(8,N+1,2) if not qeu_od_BW[n]>qou_ed_BW[n]]
f2=[n for n in range(17,N+1,2) if not qou_ed_A[n]>qeu_od_A[n]]
f3=[n for n in range(2,N+1,2) if not qod_eu[n]>5*qeu_od_A[n]]
f4=[n for n in [23]+list(range(25,N+1)) if not ped_ou_BW[n]>2*pou_ed_BW[n]]
print('10.1 BW even n>6 failures:',f1[:10]); print('10.1 A odd n>15 failures:',f2[:10]); print('10.3 A even failures:',f3[:10]); print('10.3 BW (1.16) failures:',f4[:10])
print('time',time.time()-t)
print('qeu_od_A 1..8', qeu_od_A[1:9], 'qou_ed_BW 1..8', qou_ed_BW[1:9], 'qod_eu 1..8', qod_eu[1:9])
print('ped_ou,pou_ed n=4..10', [(ped_ou_BW[n]-0, pou_ed_BW[n]) for n in range(4,11)])
