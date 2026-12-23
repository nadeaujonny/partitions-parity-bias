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
int main(int c,char**a){N=atoi(a[1]);V=N+2;rg.seed(atoi(a[2]));long IT=atol(a[3]);int runs=atoi(a[4]);double best=-1;U bA[32];auto rnd=[&](){return (rg()>>11)*0x1p-53;};
 for(int r=0;r<runs;r++){double cur;do{for(int i=0;i<V;i++)adj[i]=0;vector<int>o(N);iota(o.begin(),o.end(),2);shuffle(o.begin(),o.end(),rg);int p=0;for(int v:o){adj[p]|=1u<<v;adj[v]|=1u<<p;p=v;}adj[p]|=2;adj[1]|=1u<<p;cur=R();}while(cur<-.5);
  for(long k=0;k<IT;k++){double T=.12*pow(.002/.12,double(k)/IT);U sv[32];memcpy(sv,adj,sizeof sv);int m=1+(rnd()<.5)+(rnd()<.2);while(m--){int u=rg()%V,v=rg()%V;if(u==v||(u<2&&v<2))continue;
     if(rnd()<.35&&adj[u]){int w;do w=rg()%V;while(!(adj[u]>>w&1));if(w!=v&&!(u<2&&v<2)&&!(adj[u]>>v&1)){adj[u]^=1u<<w|1u<<v;adj[w]^=1u<<u;adj[v]^=1u<<u;continue;}}
     adj[u]^=1u<<v;adj[v]^=1u<<u;}
   double x=R();if(x>=0&&(x>=cur||rnd()<exp((x-cur)/T)))cur=x;else memcpy(adj,sv,sizeof sv);
   if(cur>best+1e-7){best=cur;memcpy(bA,adj,sizeof bA);}}}
 printf("N=%d R=%.6f  R-N/6=%.6f  edges:",N,best,best-N/6.);for(int u=0;u<V;u++)for(int v=u+1;v<V;v++)if(bA[u]>>v&1)printf(" %d-%d",u,v);puts("");}
