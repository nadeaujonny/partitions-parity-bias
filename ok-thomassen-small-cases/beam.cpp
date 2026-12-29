// Beam search over K-edge-connected multigraphs, n = 2,3,4,...  Steps (inverse of splitting off):
// Usage: ./beam K N_MAX BEAM_WIDTH
//  A: pinch (K+1)/2 edges into a new vertex (degree K+1);  B: pinch (K-1)/2 edges into a new vertex and join it to an old vertex;
//  C: B twice, with the two new vertices joined (n -> n+2). Then edges are removed greedily while K-edge-connectivity remains.
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef vector<signed char> G; int K; mt19937_64 R(1);
struct S{D t;G w;};
D lt(const G&w,int n){D a[24][24];int m=n-1;for(int i=0;i<m;i++){D s=0;for(int j=0;j<n;j++)s+=w[i*n+j];for(int j=0;j<m;j++)a[i][j]=-w[i*n+j];a[i][i]=s;}D l=0;for(int i=0;i<m;i++){if(a[i][i]<1e-9)return 1e9;l+=log(a[i][i]);for(int j=i+1;j<m;j++){D f=a[j][i]/a[i][i];for(int k=i;k<m;k++)a[j][k]-=f*a[i][k];}}return l;}
bool conn(const G&w,int n){int g[24][24];for(int i=0;i<n;i++)for(int j=0;j<n;j++)g[i][j]=w[i*n+j];int v[24];int m=n;for(int i=0;i<n;i++)v[i]=i;
 while(m>1){int d[24]={0};char u[24]={0};int p=-1,q=-1,l=0;for(int i=0;i<m;i++){int s=-1;for(int j=0;j<m;j++)if(!u[j]&&(s<0||d[j]>d[s]))s=j;u[s]=1;p=q;q=s;l=d[s];for(int j=0;j<m;j++)if(!u[j])d[j]+=g[v[s]][v[j]];}
  if(l<K)return false;for(int j=0;j<m;j++){g[v[p]][v[j]]+=g[v[q]][v[j]];g[v[j]][v[p]]=g[v[p]][v[j]];}g[v[p]][v[p]]=0;v[q]=v[m-1];m--;}return true;}
vector<pair<int,int>> ed(const G&w,int n){vector<pair<int,int>>e;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(w[i*n+j])e.push_back({i,j});return e;}
void prune(G&w,int n){ // remove edges between vertices of degree > K if possible (keeps the best)
 for(;;){vector<int>d(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i]+=w[i*n+j];D b=1e18;int bi=-1,bj=-1;for(auto[i,j]:ed(w,n))if(d[i]>K&&d[j]>K){w[i*n+j]--;w[j*n+i]--;if(conn(w,n)){D t=lt(w,n);if(t<b){b=t;bi=i;bj=j;}}w[i*n+j]++;w[j*n+i]++;}if(bi<0)return;w[bi*n+bj]--;w[bj*n+bi]--;}}
G ext(const G&w,int n){G x((n+1)*(n+1),0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)x[i*(n+1)+j]=w[i*n+j];return x;}
// all multisets of r edges pinched to vertex n (already extended, size N=n+1)
void pinch(G&x,int N,int z,int r,int from,const vector<pair<int,int>>&e,vector<G>&out){if(r==0){out.push_back(x);return;}for(int k=from;k<(int)e.size();k++){auto[i,j]=e[k];if(!x[i*N+j]||i==z||j==z)continue;auto ch=[&](int s){x[i*N+j]-=s;x[j*N+i]-=s;x[i*N+z]+=s;x[z*N+i]+=s;x[j*N+z]+=s;x[z*N+j]+=s;};ch(1);pinch(x,N,z,r-1,k,e,out);ch(-1);}}
int main(int c,char**v){K=atoi(v[1]);int M=atoi(v[2]);size_t W=atoi(v[3]);map<int,map<long long,S>>L;auto put=[&](int n,G&w){prune(w,n);if(!conn(w,n))return;D t=lt(w,n);auto&m=L[n];long long h=llround(t*1e8);if(m.size()>3*W&&t>prev(m.end())->second.t)return;m.emplace(h,S{t,w});while(m.size()>4*W)m.erase(prev(m.end()));};
 G w2={0,(signed char)K,(signed char)K,0};put(2,w2);
 for(int n=2;n<=M;n++){auto&m=L[n];while(m.size()>W)m.erase(prev(m.end()));auto&b=m.begin()->second;D f=log((1+(n-1)*(K-1.)/(K+1)))+(n-1)*log((K+1)/2.);
  printf("K=%d n=%d kept=%zu best=%.0f conj=%.0f ratio=%.5f reg=%d :",K,n,m.size(),exp(b.t),exp(f),exp(b.t-f),[&]{for(int i=0;i<n;i++){int d=0;for(int j=0;j<n;j++)d+=b.w[i*n+j];if(d!=K)return 0;}return 1;}());for(auto[i,j]:ed(b.w,n))printf(" %d-%d:%d",i,j,b.w[i*n+j]);
  int q=0;printf(" | next:");for(auto&[h,s]:m){if(q++>5)break;printf(" %.4f",exp(s.t-f));}puts("");fflush(stdout);if(n==M)break;
  for(auto&[h,s]:m){G x=ext(s.w,n);auto e=ed(x,n+1);vector<G>o;pinch(x,n+1,n,(K+1)/2,0,e,o);for(auto&y:o)put(n+1,y);o.clear();pinch(x,n+1,n,(K-1)/2,0,e,o);
   for(auto&y:o){for(int a=0;a<n;a++){G z=y;z[a*(n+1)+n]++;z[n*(n+1)+a]++;put(n+1,z);}
    if(n+2<=M&&(o.size()<40||R()%o.size()<40)){G z=ext(y,n+1);auto e2=ed(z,n+2);vector<G>o2;pinch(z,n+2,n+1,(K-1)/2,0,e2,o2);for(auto&u:o2){u[n*(n+2)+n+1]++;u[(n+1)*(n+2)+n]++;put(n+2,u);}}}}
  m.clear();}
}
