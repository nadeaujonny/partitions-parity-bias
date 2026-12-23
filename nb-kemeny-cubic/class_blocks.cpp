// blocks (no edge separates the two ends a!=b, link edges at both ends): max of R - RHO*k
#include <bits/stdc++.h>
typedef unsigned U; static int gn; static long cnt=0,npc=0,near_=0; static double RHO; static double best=-9; static std::string bs;
static inline double hh(int d){return .5-1./d;}
static double RR(int n,const U*a,const int*deg,int s,int t){ double M[16][16],h[16];
  for(int i=0;i<n;i++){h[i]=hh(deg[i]+(i==s)+(i==t));for(int j=0;j<n;j++)M[i][j]=0;}
  for(int u=0;u<n;u++)for(U f=a[u]>>(u+1)<<(u+1);f;f&=f-1){int v=__builtin_ctz(f);double g=1/(h[u]+h[v]+1e-9);M[u][u]+=g;M[v][v]+=g;M[u][v]-=g;M[v][u]-=g;}
  bool used[16]={0};used[s]=used[t]=true;
  for(int k=0;k<n;k++){if(used[k])continue;used[k]=true;double p=1/M[k][k];for(int i=0;i<n;i++)if(i!=k&&(!used[i]||i==s||i==t)){double f=M[i][k]*p;if(f!=0)for(int j=0;j<n;j++)if(!used[j]||j==s||j==t)M[i][j]-=f*M[k][j];}}
  return h[s]+h[t]+1/M[s][s];}
static bool sep(int n,const U*a,int s,int t){ // is there a bridge between s and t: BFS path then test its edges
  int par[16];U seen=1u<<s;std::vector<int>q{s};for(size_t i=0;i<q.size();i++){U x=a[q[i]]&~seen;for(;x;x&=x-1){int v=__builtin_ctz(x);par[v]=q[i];q.push_back(v);}seen|=a[q[i]];}
  for(int v=t;v!=s;v=par[v]){int u=par[v];U S=1u<<s,f=S;while(f){U x=0;for(U g=f;g;g&=g-1){int w=__builtin_ctz(g);U y=a[w];if(w==u)y&=~(1u<<v);if(w==v)y&=~(1u<<u);x|=y;}f=x&~S;S|=x;}if(!(S>>t&1))return true;}return false;}
extern "C" void myproc(FILE*,unsigned*g,int n){static bool init=false;if(!init){init=true;RHO=atof(getenv("RHO"));}
  U a[32];int d[32];gn=n;for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n);for(int i=0;i<n;i++)d[i]=__builtin_popcount(a[i]);cnt++;
  for(int s=0;s<n;s++)for(int t=s+1;t<n;t++){double e=RR(n,a,d,s,t)-RHO*n;if(e<best-1e-9&&e<-1e-3)continue;if(sep(n,a,s,t))continue;npc++;if(e>-1e-3)near_++;
    if(e>best+1e-9){best=e;bs=std::to_string(s)+","+std::to_string(t)+":";for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(a[u]>>v&1)bs+=" "+std::to_string(u)+"-"+std::to_string(v);}}}
extern "C" void mysum(unsigned long long,double){printf("k=%d graphs=%ld near_or_above_0=%ld max_excess=%.7f %s\n",gn,cnt,near_,best,bs.c_str());}
