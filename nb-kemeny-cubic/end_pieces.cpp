// end pieces: link end a (degree+1, unit current enters), separator c (two pieces meet). Finds a flow with sum of squares at c <= 1/2.
// excess = inner cost + s/4 + x/16 - rho*(k-1/2), x = deg(c)-2 ; pieces only: no vertex or edge separating a from c
#include <bits/stdc++.h>
typedef unsigned U; static int gn; static long cnt=0,npc=0,npos=0; static double RHO=1/6.; static double best=-9; static std::string bs;
static bool conn(int n,const U*a,int s,int t,int del,int eu,int ev){U seen=1u<<s,f=seen;while(f){U x=0;for(U g=f;g;g&=g-1){int v=__builtin_ctz(g);U y=a[v];if(v==eu)y&=~(1u<<ev);if(v==ev)y&=~(1u<<eu);x|=y;}if(del>=0)x&=~(1u<<del);f=x&~seen;seen|=x;}return seen>>t&1;}
static void flow(int n,const U*a,const int*d,int s,int c,double H,double&cost,double&sc){
  double h[16];for(int i=0;i<n;i++)h[i]=.5-1./(d[i]+(i==s));h[c]=H; int m=n-1;double M[16][17];memset(M,0,sizeof M);auto id=[&](int v){return v<c?v:v-1;};
  auto G=[&](int u,int v){return 1/(h[u]+h[v]+1e-10);};
  for(int u=0;u<n;u++)if(u!=c)for(U f=a[u];f;f&=f-1){int v=__builtin_ctz(f);double g=G(u,v);M[id(u)][id(u)]+=g;if(v!=c)M[id(u)][id(v)]-=g;}
  M[id(s)][m]=1;for(int k=0;k<m;k++){double p=1/M[k][k];for(int i=0;i<m;i++)if(i!=k){double f=M[i][k]*p;if(f!=0)for(int j=k;j<=m;j++)M[i][j]-=f*M[k][j];}}
  double pot[16];for(int i=0;i<m;i++)pot[i<c?i:i+1]=M[i][m]/M[i][i];pot[c]=0;
  cost=h[s];sc=0;for(int u=0;u<n;u++)for(U f=a[u];f;f&=f-1){int v=__builtin_ctz(f);double q=(pot[u]-pot[v])*G(u,v);if(u==c)sc+=q*q;else cost+=h[u]*q*q;}}
// equal split over the neighbours of c that lie in the component of s in G-c
static void eqflow(int n,const U*a,const int*d,int s,int c,double&cost,double&sc){
  U comp=1u<<s,f=comp;while(f){U x=0;for(U g=f;g;g&=g-1)x|=a[__builtin_ctz(g)];x&=~(1u<<c);f=x&~comp;comp|=x;}
  U nb=a[c]&comp;int k=__builtin_popcount(nb);sc=1./k;double h[16];for(int i=0;i<n;i++)h[i]=.5-1./(d[i]+(i==s));
  double M[16][17];memset(M,0,sizeof M);auto G=[&](int u,int v){return 1/(h[u]+h[v]+1e-10);};
  for(int u=0;u<n;u++){if(u==s||!(comp>>u&1)){M[u][u]=1;continue;}for(U f=a[u]&comp;f;f&=f-1){int v=__builtin_ctz(f);double g=G(u,v);M[u][u]+=g;M[u][v]-=g;}if(nb>>u&1)M[u][n]-=1./k;}
  for(int q=0;q<n;q++){int pv=q;for(int i=q;i<n;i++)if(fabs(M[i][q])>fabs(M[pv][q]))pv=i;if(pv!=q)std::swap_ranges(M[q],M[q]+17,M[pv]);double p=1/M[q][q];for(int i=0;i<n;i++)if(i!=q){double f=M[i][q]*p;if(f!=0)for(int j=q;j<=n;j++)M[i][j]-=f*M[q][j];}}
  double pot[16];for(int i=0;i<n;i++)pot[i]=M[i][n]/M[i][i];
  cost=h[s];for(int u=0;u<n;u++)if(comp>>u&1){for(U f=a[u]&comp;f;f&=f-1){int v=__builtin_ctz(f);double q=(pot[u]-pot[v])*G(u,v);cost+=h[u]*q*q;}if(nb>>u&1)cost+=h[u]/k/k;}}
extern "C" void myproc(FILE*,unsigned*g,int n){static bool init=false;if(!init){init=true;if(getenv("RHO"))RHO=atof(getenv("RHO"));}
  U a[32];int d[32];gn=n;for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n);for(int i=0;i<n;i++)d[i]=__builtin_popcount(a[i]);cnt++;
  int l1=0;for(int i=0;i<n;i++)l1+=d[i]<2;if(l1>1)return;
  for(int s=0;s<n;s++)for(int c=0;c<n;c++)if(s!=c&&d[c]>=2){bool ok=true;for(int i=0;i<n&&ok;i++)if(d[i]+(i==s)<2)ok=false;
    for(int v=0;v<n&&ok;v++)if(v!=s&&v!=c&&!conn(n,a,s,c,v,-1,-1))ok=false;
    if(ok&&(a[s]>>c&1)&&!conn(n,a,s,c,-1,s,c))ok=false; if(ok&&d[s]<2)ok=false; if(!ok)continue; npc++;
    double e=9;for(double H:{.25,.3,.4,.5,.7,1.,2.,4.,10.,1e3,1e6}){double q,z;flow(n,a,d,s,c,H,q,z);if(z<=.5+1e-7)e=std::min(e,q+z/4+(d[c]-2)/16.-RHO*(n-.5));}
    {double q,z;eqflow(n,a,d,s,c,q,z);e=std::min(e,q+z/4+(d[c]-2)/16.-RHO*(n-.5));}
    if(e>1e-7)npos++; if(e>best+1e-9){best=e;bs=std::to_string(s)+","+std::to_string(c)+":";for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(a[u]>>v&1)bs+=" "+std::to_string(u)+"-"+std::to_string(v);}}}
extern "C" void mysum(unsigned long long,double){printf("k=%d graphs=%ld pieces=%ld positive=%ld max=%.7f %s\n",gn,cnt,npc,npos,best,bs.c_str());}
