// Differential spectrum of x^d over GF(3^n), d = (3^n-1)/2 + 3^k + 1, via Zech logarithms.
// usage: dspec n f0 .. f_{n-1}  k1 k2 ...   (f = primitive poly, low->high, monic x^n implied)
// For a power map, uniformity over all a != 0 equals that for a = 1. N(b) = #{x : (x+1)^d - x^d = b}.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef long long ll;
static ll gcdll(ll a,ll b){ while(b){ll t=a%b;a=b;b=t;} return a; }
int main(int argc,char**argv){
  int n=atoi(argv[1]); int f[32]; for(int i=0;i<n;i++) f[i]=atoi(argv[2+i]);
  ll q=1; for(int i=0;i<n;i++) q*=3; ll Q=q-1, h=Q/2;
  int32_t *lg=malloc(sizeof(int32_t)*q), *pw=malloc(sizeof(int32_t)*Q), *Z=malloc(sizeof(int32_t)*Q);
  for(ll i=0;i<q;i++) lg[i]=-1;
  int dig[32]={0}; dig[0]=1; ll p3[32]; p3[0]=1; for(int i=1;i<=n;i++) p3[i]=p3[i-1]*3;
  for(ll e=0;e<Q;e++){ ll v=0; for(int i=0;i<n;i++) v+=dig[i]*p3[i]; if(lg[v]!=-1){fprintf(stderr,"not primitive at %lld\n",e);return 1;} lg[v]=(int32_t)e; pw[e]=(int32_t)v;
    int top=dig[n-1]; for(int i=n-1;i>0;i--) dig[i]=dig[i-1]; dig[0]=0; if(top) for(int i=0;i<n;i++) dig[i]=((dig[i]-top*f[i])%3+3)%3; }
  for(ll e=0;e<Q;e++){ ll v=pw[e]; ll d0=v%3; ll w=v-d0+(d0+1)%3; Z[e]= (w==0)? -1 : lg[w]; }   // Z[e] = log(g^e + 1); -1 marks zero (e = h)
  if(Z[h]!=-1){fprintf(stderr,"Zech sanity fail\n");return 1;}
  uint16_t *cnt=malloc(sizeof(uint16_t)*(q)); // index: log b in [0,Q), Q = zero
  for(int a=2+n;a<argc;a++){ int k=atoi(argv[a]); ll d=(h + p3[k] + 1) % Q;
    memset(cnt,0,sizeof(uint16_t)*q);
    // x = 0: b = 1 ; x = -1: b = 0 - (-1)^d
    cnt[0]++; { ll a1 = (d%2)? h : 0; /* (-1)^d */ ll c=(a1+h)%Q; cnt[c]++; }
    for(ll i=0;i<Q;i++){ if(i==h) continue; ll A=Z[i]; ll a1=(A*(d%Q))%Q; ll a0=(i*(d%Q))%Q; ll c=(a0+h)%Q; ll t=(a1-c+Q)%Q;
      if(t==h) cnt[Q]++; else { ll zz=Z[t]; cnt[(c+zz)%Q]++; } }
    int maxc=0; ll spec[64]={0}; for(ll b=0;b<q;b++){ if(cnt[b]>maxc) maxc=cnt[b]; if(cnt[b]<64) spec[cnt[b]]++; }
    printf("n=%d k=%d d=%lld gcd(d,q-1)=%lld uniformity=%d spectrum:",n,k,d,gcdll(d,Q),maxc);
    for(int i=0;i<=maxc && i<64;i++) printf(" w%d=%lld",i,spec[i]); printf("  N(0)=%d\n",cnt[Q]); fflush(stdout);
  }
  return 0; }
