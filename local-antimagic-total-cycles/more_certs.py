import json, sys, time
from certs import solve_cert
certs=json.load(open('sCn_certificates.json'))
for spec in sys.argv[2:]:
    s,n=map(int,spec.split('x')); name=f'{s}C_{n}'
    if name in certs: print(name,'already'); continue
    c=2 if n%2==0 else 3; t=time.time()
    cert=solve_cert([(n,)]*s,c,tl=float(sys.argv[1]))
    if cert: certs[name]=dict(chi=c,**cert); json.dump(certs,open('sCn_certificates.json','w'))
    print(name, 'CERT' if cert else 'timeout', f'{time.time()-t:.0f}s', flush=True)
