// For d_k = (3^n-1)/2 + 3^k + 1: classify each solution x (not 0,-1) of (x+1)^d - x^d = b by (chi(x),chi(x+1)):
// S = equal signs (counted once per b via the x -> -1-x pairing), M+ = (chi(x),chi(x+1)) = (-1,+1), M- = (+1,-1).
// Output |B_S|, |B_+|, |B_-| and overlaps. usage: overlap n f.. k1 k2 ...
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef long long ll;
int main(int argc,char**argv){
  int n=atoi(argv[1]); int f[32]; for(int i=0;i<n;i++) f[i]=atoi(argv[2+i]);
  ll q=1; for(int i=0;i<n;i++) q*=3; ll Q=q-1, h=Q/2; ll p3[32]; p3[0]=1; for(int i=1;i<=n;i++) p3[i]=p3[i-1]*3;
  int32_t *lg=malloc(4*q),*pw=malloc(4*Q),*Z=malloc(4*Q); int dig[32]={0}; dig[0]=1;
  for(ll e=0;e<Q;e++){ ll v=0; for(int i=0;i<n;i++) v+=dig[i]*p3[i]; lg[v]=(int32_t)e; pw[e]=(int32_t)v;
    int top=dig[n-1]; for(int i=n-1;i>0;i--) dig[i]=dig[i-1]; dig[0]=0; if(top) for(int i=0;i<n;i++) dig[i]=((dig[i]-top*f[i])%3+3)%3; }
  for(ll e=0;e<Q;e++){ ll v=pw[e]; ll d0=v%3; ll w=v-d0+(d0+1)%3; Z[e]=(w==0)?-1:lg[w]; }
  uint8_t *fl=malloc(q);
  for(int a=2+n;a<argc;a++){ int k=atoi(argv[a]); ll d=(h+p3[k]+1)%Q; memset(fl,0,q);
    for(ll i=0;i<Q;i++){ if(i==h) continue; ll A=Z[i]; int cx=(i%2)?-1:1, cx1=(A%2)?-1:1;
      ll a1=(A*d)%Q, a0=(i*d)%Q, c=(a0+h)%Q, t=(a1-c+Q)%Q; ll bi = (t==h)? Q : (c+Z[t])%Q;
      if(cx==cx1) fl[bi]|=1; else if(cx==-1) fl[bi]|=2; else fl[bi]|=4; }
    ll nS=0,nP=0,nM=0,SP=0,SM=0,PM=0,SPM=0;
    for(ll b=0;b<q;b++){ int g=fl[b]; nS+=!!(g&1); nP+=!!(g&2); nM+=!!(g&4); SP+=((g&3)==3); SM+=((g&5)==5); PM+=((g&6)==6); SPM+=(g==7); }
    printf("n=%d k=%2d |BS|=%lld |B+|=%lld |B-|=%lld  S&+=%lld S&-=%lld +&-=%lld S&+&-=%lld  sum_pairs-3triple=%lld\n",n,k,nS,nP,nM,SP,SM,PM,SPM,SP+SM+PM-3*SPM);
  } return 0; }
