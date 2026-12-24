// Exhaustive test of R <= rho(D) k: all connected graphs on k vertices, ends s<=t get one link each, D = minimum degree with links, D>=4.
// Output callbacks for nauty's geng. Build: compile geng.c with -DMAXN=32 -DOUTPROC=myproc -DSUMMARY=mysum (plus gtools, nauty, nautil,
// naugraph, schreier, naurng), this file with g++ -O3 -c, and link. Run: ./mdx -c -d3 -q k [res/mod]
#include <bits/stdc++.h>
typedef unsigned U; static long cnt=0,used=0; static int gn; static double best[16]; static U bg[16][32]; static int ba[16],bb[16]; static long pairs[16],viol[16],eq[16]; static bool init_=false;
static inline double hh(int d){return .5-1./d;}
static double RR(int n,const U*a,const int*deg,int s,int t){ double M[16][16],h[16];
  for(int i=0;i<n;i++){h[i]=hh(deg[i]+(i==s)+(i==t));for(int j=0;j<n;j++)M[i][j]=0;}
  if(s==t)return 2*h[s];
  for(int u=0;u<n;u++)for(U f=a[u]>>(u+1)<<(u+1);f;f&=f-1){int v=__builtin_ctz(f);double g=1/(h[u]+h[v]);M[u][u]+=g;M[v][v]+=g;M[u][v]-=g;M[v][u]-=g;}
  bool us[16]={0};us[s]=us[t]=true;
  for(int k=0;k<n;k++){if(us[k])continue;us[k]=true;double p=1/M[k][k];for(int i=0;i<n;i++)if(i!=k&&(!us[i]||i==s||i==t)){double f=M[i][k]*p;if(f!=0)for(int j=0;j<n;j++)if(!us[j]||j==s||j==t)M[i][j]-=f*M[k][j];}}
  return h[s]+h[t]+1/M[s][s];}
extern "C" void myproc(FILE*,unsigned*g,int n){ if(!init_){init_=true;for(double&x:best)x=-99;}
  cnt++; gn=n; int d[32],low=0,L[3]={-1,-1,-1};
  for(int i=0;i<n;i++){d[n-1-i]=__builtin_popcount(g[i]);if(d[n-1-i]==3){if(low>=2)return;L[low++]=n-1-i;}}
  U a[32];for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n); used++;
  for(int s=0;s<n;s++)for(int t=s;t<n;t++){ if(low>=1&&L[0]!=s&&L[0]!=t)continue; if(low==2&&L[1]!=s&&L[1]!=t)continue;
    int D=99;for(int v=0;v<n;v++)D=std::min(D,d[v]+(v==s)+(v==t)); if(D<4)continue; double e=RR(n,a,d,s,t)-n*(D-2.)/(D*(D-1.)); pairs[D]++; if(e>1e-9)viol[D]++; if(fabs(e)<=1e-9)eq[D]++;
    if(e>best[D]){best[D]=e;memcpy(bg[D],a,sizeof a);ba[D]=s;bb[D]=t;}}}
extern "C" void mysum(unsigned long long,double){for(int D=4;D<16;D++)if(pairs[D]){printf("k=%d graphs=%ld used=%ld D=%d pairs=%ld violations=%ld equal=%ld max_excess=%.9f ends %d %d edges",gn,cnt,used,D,pairs[D],viol[D],eq[D],best[D],ba[D],bb[D]);for(int u=0;u<gn;u++)for(int v=u+1;v<gn;v++)if(bg[D][u]>>v&1)printf(" %d-%d",u,v);puts("");}if(!cnt||!used)printf("k=%d graphs=%ld used=%ld none\n",gn,cnt,used);fflush(stdout);}
