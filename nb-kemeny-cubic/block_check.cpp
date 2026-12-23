// independent check (not used in the proof): every connected graph on k vertices, min degree 2, all ends a<b: block resistance - 2k/11
// build: compile nauty geng.c with -DMAXN=WORDSIZE -DWORDSIZE=32 -DOUTPROC=myproc -DSUMMARY=mysum and link with this file; run: ./blk -cd2q k [res/mod]
#include <bits/stdc++.h>
typedef unsigned U; static long cnt=0; static int gn; static double best=-9,second=-9; static U bg[32]; static int ba,bb; static long pairs=0,viol=0;
static inline double hh(int d){return .5-1./d;}
static double RR(int n,const U*a,const int*deg,int s,int t){ double M[16][16],h[16];
  for(int i=0;i<n;i++){h[i]=hh(deg[i]+(i==s)+(i==t));for(int j=0;j<n;j++)M[i][j]=0;}
  for(int u=0;u<n;u++)for(U f=a[u]>>(u+1)<<(u+1);f;f&=f-1){int v=__builtin_ctz(f);double g=1/(h[u]+h[v]+1e-9);M[u][u]+=g;M[v][v]+=g;M[u][v]-=g;M[v][u]-=g;}
  // eliminate all but s,t
  bool used[16]={0};used[s]=used[t]=true;
  for(int k=0;k<n;k++){if(used[k])continue;used[k]=true;double p=1/M[k][k];for(int i=0;i<n;i++)if(i!=k&&(!used[i]||i==s||i==t)){double f=M[i][k]*p;if(f!=0)for(int j=0;j<n;j++)if(!used[j]||j==s||j==t)M[i][j]-=f*M[k][j];}}
  return h[s]+h[t]+1/M[s][s];}
extern "C" void myproc(FILE*,unsigned*g,int n){U a[32];int d[32];gn=n;for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n);for(int i=0;i<n;i++)d[i]=__builtin_popcount(a[i]);cnt++;
  for(int s=0;s<n;s++)for(int t=s+1;t<n;t++){double e=RR(n,a,d,s,t)-2.*n/11;pairs++;if(e>1e-7)viol++;if(e>best){if(e>best+1e-7)second=best;best=e;memcpy(bg,a,sizeof bg);ba=s;bb=t;}}}
extern "C" void mysum(unsigned long long,double){printf("k=%d graphs=%ld pairs=%ld violations=%ld max_excess=%.9f ends %d %d edges",gn,cnt,pairs,viol,best,ba,bb);for(int u=0;u<gn;u++)for(int v=u+1;v<gn;v++)if(bg[u]>>v&1)printf(" %d-%d",u,v);puts("");fflush(stdout);}
