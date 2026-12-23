// maximize R(s,t) over simple graphs: terminals s,t (h=1/2, external large degree) + N interior vertices of degree >=2, h=1/2-1/d
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; mt19937_64 rg;
int N,V; U adj[32]; double M[32][33];
static double R(){ // connectivity of interior to {s,t} required
  U seen=1,fr=1;while(fr){U nx=0;for(U f=fr;f;f&=f-1)nx|=adj[__builtin_ctz(f)];nx&=~seen;seen|=nx;fr=nx;}
  if(seen!=(V==32?~0u:(1u<<V)-1))return -1;
  double h[32];for(int v=0;v<V;v++){int d=__builtin_popcount(adj[v]);if(v>=2&&d<2)return -1;h[v]=v<2?.5:.5-1./d;}
  // unknown potentials for all but t(=1); s injects 1
  int n=V-1;auto id=[&](int v){return v==0?0:v-1;};
  for(int i=0;i<n;i++)for(int j=0;j<=n;j++)M[i][j]=0;
  for(int u=0;u<V;u++)for(U f=adj[u]>>(u+1)<<(u+1);f;f&=f-1){int v=__builtin_ctz(f);if(u==31)break;double g=1/(h[u]+h[v]+1e-9);
    if(u!=1)M[id(u)][id(u)]+=g;if(v!=1)M[id(v)][id(v)]+=g;if(u!=1&&v!=1){M[id(u)][id(v)]-=g;M[id(v)][id(u)]-=g;}}
  M[0][n]=1;
  for(int c=n-1;c>0;c--){double p=M[c][c];if(p<1e-12)return -1;for(int r=0;r<c;r++){double f=M[r][c]/p;if(f!=0){for(int j=0;j<c;j++)M[r][j]-=f*M[c][j];}}}
  return M[0][n]/M[0][0];}
int main(int c,char**a){N=atoi(a[1]);V=N+2;vector<pair<int,int>>P;for(int u=0;u<V;u++)for(int v=max(u+1,2);v<V;v++)P.push_back({u,v});
 long T=1L<<P.size();double best=-1;long cnt=0,ties=0;for(int i=0;i<V;i++)adj[i]=0;
 for(long k=0;k<T;k++){if(k){int b=__builtin_ctzl(k);auto[u,v]=P[b];adj[u]^=1u<<v;adj[v]^=1u<<u;}
  if(!adj[0]||!adj[1])continue;bool ok=1;for(int v=2;v<V&&ok;v++)ok=__builtin_popcount(adj[v])>=2;if(!ok)continue;
  // relabelling: sort interior degrees
  for(int v=3;v<V&&ok;v++)ok=__builtin_popcount(adj[v-1])<=__builtin_popcount(adj[v]);if(!ok)continue;
  double x=R();if(x<0)continue;cnt++;if(x>best+1e-7){best=x;ties=1;}else if(x>best-1e-7)ties++;}
 printf("N=%d graphs=%ld max R=%.6f bound 1+2N/11=%.6f\n",N,cnt,best,1+2.*N/11);}