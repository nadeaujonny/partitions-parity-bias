// Walsh spectrum of F(x) = x^d over GF(3^n): W(a) = sum_x w^{Tr(x^d) - Tr(a x)}, w = e^{2 pi i/3}.
// For a power permutation, W(a,b) for b != 0 reduces to b = 1 (substitute x -> b^{-1/d} x), so the b = 1 row gives the multiset of |W|.
// Exact arithmetic in Z[w]: value u + v w, |.|^2 = u^2 - u v + v^2. Trace via the dual-basis trick: we transform over the
// coordinate vector of x in the polynomial basis, with a fixed linear functional; the multiset of |W(a)| over a is basis-independent.
// usage: walsh n f0..f_{n-1} d
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef long long ll;
int main(int argc,char**argv){
  int n=atoi(argv[1]); int f[32]; for(int i=0;i<n;i++) f[i]=atoi(argv[2+i]); ll d=atoll(argv[2+n]);
  ll q=1; for(int i=0;i<n;i++) q*=3; ll Q=q-1;
  int32_t *pw=malloc(4*Q); int8_t *tr=malloc(q); // tr[v] = absolute trace of element v
  int dig[32]={0}; dig[0]=1; ll p3[32]; p3[0]=1; for(int i=1;i<=n;i++) p3[i]=p3[i-1]*3;
  for(ll e=0;e<Q;e++){ ll v=0; for(int i=0;i<n;i++) v+=dig[i]*p3[i]; pw[e]=(int32_t)v;
    int top=dig[n-1]; for(int i=n-1;i>0;i--) dig[i]=dig[i-1]; dig[0]=0; if(top) for(int i=0;i<n;i++) dig[i]=((dig[i]-top*f[i])%3+3)%3; }
  // trace of basis elements x^i: Tr(x^i) = sum of conjugates = power sums of roots of f; compute via Newton: Tr(x^i) = s_i
  // simpler: Tr(y) = sum_{j<n} y^{3^j}; compute Tr of basis vectors x^0..x^{n-1} using the log table.
  int32_t *lg=malloc(4*q); for(ll i=0;i<q;i++) lg[i]=-1; for(ll e=0;e<Q;e++) lg[pw[e]]=(int32_t)e;
  int tb[32];
  for(int i=0;i<n;i++){ // element x^i has value 3^i, log = lg[p3[i]]
    ll L=lg[p3[i]]; int s=0; for(int j=0;j<n;j++){ ll e=(L*p3[j])%Q; ll v=pw[e]; s+= (int)(v%3); } tb[i]=s%3; }
  for(ll v=0;v<q;v++){ int s=0; ll t=v; for(int i=0;i<n;i++){ s+=(int)(t%3)*tb[i]; t/=3; } tr[v]=s%3; }
  // g(x) = Tr(x^d); array A[v] = w^{g(v)} as (u,v) ints
  ll *U=malloc(8*q),*V=malloc(8*q);
  for(ll v=0;v<q;v++){ int g; if(v==0) g=0; else { ll e=lg[v]; ll y=pw[(e*(d%Q))%Q]; g=tr[y]; } U[v]=(g==0); V[v]=(g==1); if(g==2){U[v]=-1;V[v]=-1;} }
  // ternary Hadamard transform with character chi_c(x) = w^{-<c,x>} over coordinate vectors (dot product mod 3).
  // multiplication by w: (u + v w) w = u w + v w^2 = u w + v(-1 - w) = -v + (u - v) w
  for(int i=0;i<n;i++){ ll st=p3[i];
    for(ll base=0;base<q;base+=3*st) for(ll j=base;j<base+st;j++){
      ll u0=U[j],v0=V[j],u1=U[j+st],v1=V[j+st],u2=U[j+2*st],v2=V[j+2*st];
      // out_c = sum_t w^{-c t} a_t ; w^{-1} = w^2, w^{-2} = w
      // mul by w: (u,v)->(-v,u-v); by w^2: (u,v)->(v-u,-u)
      ll a1u=-v1,a1v=u1-v1, a2u=v2-u2,a2v=-u2;        // w*a1, w^2*a2
      ll b1u=v1-u1,b1v=-u1, b2u=-v2,b2v=u2-v2;        // w^2*a1, w*a2
      U[j]=u0+u1+u2; V[j]=v0+v1+v2;
      U[j+st]=u0+b1u+b2u; V[j+st]=v0+b1v+b2v;          // c=1: a0 + w^{-1} a1 + w^{-2} a2 = a0 + w^2 a1 + w a2
      U[j+2*st]=u0+a1u+a2u; V[j+2*st]=v0+a1v+a2v;      // c=2: a0 + w a1 + w^2 a2
    } }
  // tally |W|^2 over all a (functional basis differs from Tr(a x) by an invertible linear change, so the multiset is the same)
  #define MAXK 4096
  ll keys[MAXK]; ll cnts[MAXK]; int nk=0; ll mx=0;
  for(ll v=0;v<q;v++){ ll m=U[v]*U[v]-U[v]*V[v]+V[v]*V[v]; if(m>mx) mx=m; int t; for(t=0;t<nk;t++) if(keys[t]==m) break; if(t==nk){ if(nk==MAXK){fprintf(stderr,"too many\n");return 1;} keys[nk]=m; cnts[nk]=0; nk++; } cnts[t]++; }
  // sort
  for(int a=0;a<nk;a++) for(int b=a+1;b<nk;b++) if(keys[b]<keys[a]){ ll t=keys[a];keys[a]=keys[b];keys[b]=t; t=cnts[a];cnts[a]=cnts[b];cnts[b]=t; }
  printf("n=%d d=%lld distinct|W|^2=%d max|W|^2=%lld (3^n=%lld, ratio max|W|^2/3^n=%.4f) :",n,d,nk,mx,q,(double)mx/q);
  for(int t=0;t<nk;t++) printf(" %lld^%lld",keys[t],cnts[t]); printf("\n");
  { __int128 S=0; for(int t=0;t<nk;t++) S+=(__int128)keys[t]*cnts[t]; printf("# Parseval sum |W|^2 = q^2 ? %s\n", S==(__int128)q*q?"yes":"NO"); }
  return 0; }
