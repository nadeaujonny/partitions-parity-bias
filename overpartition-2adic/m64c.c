// Mbar(N) mod 64 via  Mbar(N) = sum_k (-1)^k A(N-k^2),  A(m)=sum_lambda 4^{#part sizes}
//  mod 64: 2(-1)^r[N=r^2] + 4d(N) + 16 p2(N) + 8 sum_{k>=1}(-1)^k d(N-k^2) + 32 sum_{k>=1} p2(N-k^2)
// p2(N) exact = (T(N) - sigma(N) + d(N))/2, T(N)=sum_{m=1}^{N-1} d(m)d(N-m) (segmented sieve)
// p2(m) mod 2 = #{(i,j): ij=m, i<j, i=j mod 2} mod 2  (self-conjugate 2-size partitions)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64;
static int np; static u64 *pr;
static void primes(u64 lim){ char*s=calloc(lim+1,1); pr=malloc(8*(lim/2+10)); np=0;
 for(u64 i=2;i<=lim;i++) if(!s[i]){pr[np++]=i; for(u64 j=i*i;j<=lim;j+=i) s[j]=1;} free(s);}
// divisor list
static int divs(u64 m,u64*D){ u64 f[64];int e[64],nf=0; u64 x=m;
 for(int t=0;t<np && pr[t]*pr[t]<=x;t++) if(x%pr[t]==0){f[nf]=pr[t];e[nf]=0; while(x%pr[t]==0){x/=pr[t];e[nf]++;} nf++;}
 if(x>1){f[nf]=x;e[nf]=1;nf++;}
 int n=1; D[0]=1; for(int a=0;a<nf;a++){int c=n; u64 pw=1; for(int b=1;b<=e[a];b++){pw*=f[a]; for(int q=0;q<c;q++) D[n++]=D[q]*pw;}} return n;}
static u64 dfun(u64 m){ static u64 D[100000]; return divs(m,D);}
static u64 sigma(u64 m){ static u64 D[100000]; int n=divs(m,D); u64 s=0; for(int i=0;i<n;i++) s+=D[i]; return s;}
static int p2par(u64 m){ static u64 D[100000]; int n=divs(m,D); int c=0; for(int i=0;i<n;i++){u64 a=D[i],b=m/a; if(a<b && ((a^b)&1)==0) c++;} return c&1;}
// segmented divisor counts on [lo,hi)
static void segd(u64 lo,u64 hi,uint32_t*d){ u64 S=hi-lo; memset(d,0,4*S); u64 r=(u64)sqrtl((long double)(hi-1)); while((r+1)*(r+1)<=hi-1) r++; while(r*r>hi-1) r--;
 for(u64 i=1;i<=r;i++){ u64 st=((lo+i-1)/i)*i; if(st<i*i) st=i*i; for(u64 x=st;x<hi;x+=i){ d[x-lo]+= (x==i*i)?1:2; } } }
static u64 T(u64 N){ // sum_{m=1}^{N-1} d(m)d(N-m)
 u64 S=1<<20; uint32_t*a=malloc(4*S),*b=malloc(4*S); u64 tot=0; u64 half=(N-1)/2; // m=1..half paired, plus middle
 for(u64 lo=1; lo<=half; lo+=S){ u64 hi=lo+S; if(hi>half+1) hi=half+1; segd(lo,hi,a); segd(N-hi+1,N-lo+1,b);
   for(u64 m=lo;m<hi;m++) tot+= (u64)a[m-lo]*b[(N-m)-(N-hi+1)]; }
 tot*=2; if(N%2==0){u64 h=dfun(N/2); tot+=h*h;} free(a);free(b); return tot;}
int main(int c,char**v){ int mode=atoi(v[1]); primes(1<<19);

 for(int i=2;i<c;i++){ u64 N=strtoull(v[i],0,10);
   u64 dN=dfun(N), sN=sigma(N), TN=T(N); u64 p2N=(TN-sN+dN)/2;
   long long acc=4*dN+16*p2N; u64 r=(u64)sqrtl((long double)N); while(r*r>N) r--; while((r+1)*(r+1)<=N) r++;
   if(r*r==N) acc+= (r&1)? -2:2;
   for(u64 k=1;k*k<N;k++){ u64 m=N-k*k; long long sg=(k&1)?-1:1; acc+= 8*sg*(long long)dfun(m) + 32*(long long)p2par(m); }
   int res=((acc%64)+64)%64; long long cc=0; long long sp=0; for(u64 k=1;k*k<N;k++){u64 m=N-k*k; cc+=((k&1)?-1:1)*(long long)dfun(m); sp+=p2par(m);} printf("%llu %d %llu %lld %lld\n",N,res,p2N,cc,sp); fflush(stdout);} return 0;}
