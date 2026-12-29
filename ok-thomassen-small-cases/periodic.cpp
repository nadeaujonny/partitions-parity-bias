// Usage: ./periodic K REGULAR(0/1) MAX_PERIOD BEAM_WIDTH SAMPLES SEED   (runs of 2026-12-29: 3 0 16 300 0 1; 5 0 9 200 1500 1; 7 0 6 100 1500 1; 5 1 12 200 4000 1; 7 1 8 100 3000 1)
// Beam search over Z-periodic K-edge-connected multigraphs (period p = 1,2,...), growing by pinching edges.
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef complex<double> C; int K,REG; mt19937_64 R;
struct E{signed char u,v,s,m;}; // u in cell 0, v in cell s>=0, multiplicity m
typedef vector<E> G; struct St{D t;int p;G g;};
void norm(G&g){map<array<int,3>,int>M;for(auto e:g){int u=e.u,v=e.v,s=e.s;if(s<0||(s==0&&u>v)){swap(u,v);s=-s;}if(s==0&&u==v)continue;M[{u,v,s}]+=e.m;}g.clear();for(auto&[k,m]:M)if(m>0)g.push_back({(signed char)k[0],(signed char)k[1],(signed char)k[2],(signed char)m});}
D rate(const G&g,int p){const int Q=32;D tot=0;static C a[20][20];for(int q=0;q<Q/2;q++){D th=M_PI*(2*q+1)/Q;C z[4];for(int s=0;s<4;s++)z[s]=polar(1.0,s*th);for(int i=0;i<p;i++)for(int j=0;j<p;j++)a[i][j]=0;
 for(auto e:g){a[e.u][e.u]+=(D)e.m;a[e.v][e.v]+=(D)e.m;a[e.u][e.v]-=(D)e.m*z[(int)e.s];a[e.v][e.u]-=(D)e.m*conj(z[(int)e.s]);}
 D l=0;for(int i=0;i<p;i++){D r=a[i][i].real();if(r<1e-12)return 1e9;l+=log(r);for(int j=i+1;j<p;j++){C f=a[j][i]/r;if(f!=0.0)for(int k=i;k<p;k++)a[j][k]-=f*a[i][k];}}tot+=l-log(2-2*cos(th));}return tot/(Q/2)/p;}
bool conn(const G&g,int p){int N=p==1?9:p==2?6:p<=4?5:4;int n=N*p;static int h[80][80];for(int i=0;i<n;i++)for(int j=0;j<n;j++)h[i][j]=0;for(auto e:g)for(int c=0;c<N;c++){int x=c*p+e.u,y=((c+e.s)%N)*p+e.v;if(x!=y){h[x][y]+=e.m;h[y][x]+=e.m;}}
 for(int i=0;i<p;i++){int d=0;for(int j=0;j<n;j++)d+=h[i][j];if(d<K)return 0;}
 static int v[80];int m=n;for(int i=0;i<n;i++)v[i]=i;while(m>1){int d[80]={0};char u[80]={0};int P=-1,q=-1,l=0;for(int i=0;i<m;i++){int s=-1;for(int j=0;j<m;j++)if(!u[j]&&(s<0||d[j]>d[s]))s=j;u[s]=1;P=q;q=s;l=d[s];for(int j=0;j<m;j++)if(!u[j])d[j]+=h[v[s]][v[j]];}if(l<K)return 0;for(int j=0;j<m;j++){h[v[P]][v[j]]+=h[v[q]][v[j]];h[v[j]][v[P]]=h[v[P]][v[j]];}h[v[P]][v[P]]=0;v[q]=v[m-1];m--;}return 1;}
vector<int> degs(const G&g,int p){vector<int>d(p,0);for(auto e:g){d[e.u]+=e.m;d[e.v]+=e.m;}return d;}
void prune(G&g,int p){for(;;){auto d=degs(g,p);D b=1e18;int bi=-1;for(int i=0;i<(int)g.size();i++){int need=(g[i].u==g[i].v)?2:1;if(d[g[i].u]>=K+need&&d[g[i].v]>=K+need){g[i].m--;G h=g;norm(h);if(conn(h,p)){D t=rate(h,p);if(t<b){b=t;bi=i;}}g[i].m++;}}if(bi<0)return;g[bi].m--;norm(g);}}
bool pinch(G&g,int z,int i,int d){auto e=g[i];if(e.m<=0||e.u==z||e.v==z)return 0;g[i].m--;g.push_back({e.u,(signed char)z,(signed char)-d,1});g.push_back({(signed char)z,e.v,(signed char)(d+e.s),1});return 1;}
int main(int c,char**v){K=atoi(v[1]);REG=atoi(v[2]);int M=atoi(v[3]);size_t W=atoi(v[4]);int samp=atoi(v[5]);R.seed(atoi(v[6]));map<int,map<long long,St>>L;
 auto put=[&](G g,int p){norm(g);for(auto e:g)if(e.s>3)return;if(!conn(g,p))return;prune(g,p);if(REG)for(int d:degs(g,p))if(d!=K)return;D t=rate(g,p);auto&m=L[p];if(m.size()>2*W&&t>prev(m.end())->second.t)return;m.emplace(llround(t*1e9),St{t,p,g});while(m.size()>3*W)m.erase(prev(m.end()));};
 int h=(K+1)/2; put({{0,0,1,(signed char)h}},1); for(int a=1;a<=h;a++)for(int b=0;b<=h;b++)for(int e=0;e<=h;e++){put({{0,0,1,(signed char)a},{0,0,2,(signed char)b},{0,0,3,(signed char)e}},1);}
 for(int x=0;x<=K;x++)for(int y=0;y<=h;y++)for(int a=0;a<=h;a++)for(int b=0;b<=h;b++)for(int q=0;q<=h;q++)put({{0,1,0,(signed char)x},{1,0,1,(signed char)y},{0,0,1,(signed char)a},{1,1,1,(signed char)b},{0,1,1,(signed char)q}},2);
 D best=1e9;for(int p=1;p<=M;p++){auto&m=L[p];while(m.size()>W)m.erase(prev(m.end()));if(m.empty()){printf("K=%d reg=%d p=%d none\n",K,REG,p);continue;}auto&b=m.begin()->second;printf("K=%d reg=%d p=%d kept=%zu rate=%.9f :",K,REG,p,m.size(),exp(b.t));for(auto e:b.g)printf(" %d-%d%s:%d",e.u,e.v,string(e.s,'\'').c_str(),e.m);printf(" | next:");int q=0;for(auto&[k,s]:m){if(q++>6)break;printf(" %.6f",exp(s.t));}puts("");fflush(stdout);if(p==M)break;
  int cnt=0;for(auto&[k,s]:m){if(cnt++<40&&2*p<=M){G g;for(auto e:s.g)for(int c=0;c<2;c++){int y=c+e.s;g.push_back({(signed char)(e.u+c*p),(signed char)(e.v+(y%2)*p),(signed char)(y/2),e.m});}put(g,2*p);}
   int ne=s.g.size();auto rnd=[&](G&g,int z,int r){for(int i=0;i<r;i++)if(!pinch(g,z,R()%ne,(int)(R()%3)-1))return false;return true;};
   if(K==3&&p+2<=M){for(int i=0;i<ne;i++)for(int j=i;j<ne;j++)for(int d=-1;d<=1;d++){if(i==j&&s.g[i].m<2&&d==0){ // same edge twice gives a double edge: not 3-edge-connected
       continue;}G g=s.g;if(!pinch(g,p,i,0))continue;if(!pinch(g,p+1,j,d))continue;g.push_back({(signed char)p,(signed char)(p+1),0,1});put(g,p+2);}}
   for(int t=0;t<samp;t++){G g=s.g;int ty=R()%3;if(REG)ty=2;if(ty==0&&p+1<=M){if(rnd(g,p,h))put(g,p+1);}else if(ty==1&&p+1<=M){if(rnd(g,p,h-1)){g.push_back({(signed char)(R()%p),(signed char)p,(signed char)(R()%2),1});put(g,p+1);}}else if(p+2<=M&&K>3){if(rnd(g,p,h-1)&&rnd(g,p+1,h-1)){g.push_back({(signed char)p,(signed char)(p+1),0,1});put(g,p+2);}}}}
  m.clear();}
}
