// Li–Zheng Conjecture 5.1(i) (arXiv 2612.10295): for every S ⊆ {2..n} and every d, the q-coefficient sequence
// of A^n_{V_{n,S},d}(q) is log-concave (no internal zeros, c_i^2 >= c_{i-1} c_{i+1}).
// Uses A_{j,d} = [d+e]_q A_{j-1,d} + q^{d+e-1} [j-d-e+1]_q A_{j-1,d-1}, e = j - |S ∩ [2,j]|, A_1 = 1
// (checked against brute force from the definitions for n <= 8, brute.py). Each node of the DFS is one pair (j, S∩[2,j]).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
#define MAXN 21
#define MAXDEG 220
int N;
static u64 A[MAXN+1][MAXN+2][MAXDEG]; static int len[MAXN+1][MAXN+2]; static int nd[MAXN+1];
static long long nodes[MAXN+1], polys[MAXN+1], fails[MAXN+1], izero[MAXN+1];
static double minratio[MAXN+1]; static int curS[MAXN+2]; static int argS[MAXN+1][MAXN+2],argd[MAXN+1],argi[MAXN+1],argD[MAXN+1];
static void mulq(const u64*a,int la,int m,u64*out,int*lo){ // out = [m]_q * a  (m>=1)
  int L=la+m-1; u64 s=0; for(int i=0;i<L;i++){ if(i<la) s+=a[i]; if(i-m>=0 && i-m<la) s-=a[i-m]; out[i]=s; } *lo=L; }
static void check(int j){
  for(int d=0; d<nd[j]; d++){ u64*c=A[j][d]; int L=len[j][d]; int a=0,b=L-1; while(a<L&&!c[a])a++; while(b>=0&&!c[b])b--; if(a>b) continue;
    polys[j]++;
    for(int i=a;i<=b;i++) if(!c[i]){ izero[j]++; if(izero[j]<=3) printf("INTERNAL ZERO n=%d d=%d i=%d\n",j,d,i); break; }
    for(int i=a+1;i<b;i++){ u128 l=(u128)c[i]*c[i], r=(u128)c[i-1]*c[i+1];
      if(l<r){ fails[j]++; if(fails[j]<=5) printf("FAIL n=%d d=%d i=%d\n",j,d,i); }
      else if(r>0){ double q=(double)l/(double)r; if(q<minratio[j]){ minratio[j]=q; argd[j]=d; argi[j]=i; argD[j]=b; for(int k=2;k<=j;k++) argS[j][k]=curS[k]; } } } } }
static void dfs(int j,int cnt){ // A[j-1] is set for S∩[2,j-1] with cnt elements; choose j in S or not
  for(int in=0; in<2; in++){
    curS[j]=in; int c2=cnt+in, e=j-c2, D=j-e+1; nd[j]=D;
    for(int d=0; d<D; d++){
      static u64 t1[MAXDEG],t2[MAXDEG]; int l1=0,l2=0;
      if(d<nd[j-1] && len[j-1][d]>0) mulq(A[j-1][d],len[j-1][d],d+e,t1,&l1);
      if(d>=1 && d-1<nd[j-1] && len[j-1][d-1]>0){ int m=j-d-e+1; if(m>=1){ mulq(A[j-1][d-1],len[j-1][d-1],m,t2,&l2);
          int sh=d+e-1; memmove(t2+sh,t2,sizeof(u64)*l2); memset(t2,0,sizeof(u64)*sh); l2+=sh; } }
      int L= l1>l2?l1:l2; if(L>MAXDEG){fprintf(stderr,"deg overflow\n");exit(1);}
      for(int i=0;i<L;i++) A[j][d][i]=(i<l1?t1[i]:0)+(i<l2?t2[i]:0); len[j][d]=L; }
    { u128 tot=0; for(int d=0;d<D;d++) for(int i=0;i<len[j][d];i++) tot+=A[j][d][i]; u128 f=1; for(int k=2;k<=j;k++) f*=k; if(tot!=f){fprintf(stderr,"SUM!=j! at j=%d\n",j); exit(2);} }
    nodes[j]++; check(j);
    if(j<N) dfs(j+1,c2);
  } }
int main(int argc,char**argv){ N=atoi(argv[1]); for(int j=0;j<=MAXN;j++) minratio[j]=1e300;
  A[1][0][0]=1; len[1][0]=1; nd[1]=1; nodes[1]=1; polys[1]=1;
  if(N>=2) dfs(2,0);
  printf("# n  subsets_S  nonzero_polys  LC_failures  internal_zeros  min c_i^2/(c_{i-1}c_{i+1})\n");
  for(int j=3;j<=N;j++){ printf("argmin n=%d: d=%d i=%d (q-deg %d) S={",j,argd[j],argi[j],argD[j]); for(int k=2;k<=j;k++) if(argS[j][k]) printf("%d,",k); printf("}\n"); }
  for(int j=1;j<=N;j++) printf("%d %lld %lld %lld %lld %.9f\n",j,nodes[j],polys[j],fails[j],izero[j],minratio[j]<1e299?minratio[j]:0.0);
}
