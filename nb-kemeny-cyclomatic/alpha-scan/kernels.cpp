// All kernels (connected multigraphs, loops allowed, minimum degree 3) of cyclomatic number c, one per isomorphism class.
// usage: kernels c OUTDIR THREADS  ->  OUTDIR/b<c>_v<V>.bin, records [V][E][u v]*E (bytes)
// Cubic multigraphs are grown from cyclomatic number c-1, then every contraction of a non-loop edge is taken, order by order.
// Duplicates are removed by a 128-bit hash of an exact canonical form. Build: g++ -O3 -march=native -fopenmp -o kernels kernels.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
using namespace std; typedef pair<int,int> Ed; typedef vector<Ed> G;
struct Can{int V;int M[24][24];string best;bool has;
 void refine(vector<int>&col){vector<vector<int>> sig(V);while(1){for(int v=0;v<V;v++){vector<int>&s=sig[v];s.clear();vector<pair<int,int>> t;for(int w=0;w<V;w++)if(w!=v&&M[v][w])t.push_back({col[w],M[v][w]});sort(t.begin(),t.end());s.push_back(col[v]);for(auto&p:t){s.push_back(p.first);s.push_back(p.second);}}
   vector<vector<int>> u(sig);sort(u.begin(),u.end());u.erase(unique(u.begin(),u.end()),u.end());vector<int> o(col);sort(o.begin(),o.end());size_t k=unique(o.begin(),o.end())-o.begin();
   for(int v=0;v<V;v++)col[v]=lower_bound(u.begin(),u.end(),sig[v])-u.begin();if(u.size()==k)return;}}
 void search(vector<int> col){vector<int> cnt(V,0);for(int x:col)cnt[x]++;int t=-1;for(int x=0;x<V;x++)if(cnt[x]>1){t=x;break;}
  if(t<0){vector<int> inv(V);for(int v=0;v<V;v++)inv[col[v]]=v;string s;s.push_back((char)V);int nib=-1;for(int i=0;i<V;i++)for(int j=i;j<V;j++){int x=M[inv[i]][inv[j]];if(nib<0)nib=x;else{s.push_back((char)(nib<<4|x));nib=-1;}}if(nib>=0)s.push_back((char)(nib<<4));if(!has||s<best){best=s;has=true;}return;}
  for(int v=0;v<V;v++)if(col[v]==t){vector<int> d(V);for(int u=0;u<V;u++)d[u]=2*col[u]+((col[u]==t&&u!=v)?1:0);refine(d);search(d);}}
 string run(int V_,const G&e){V=V_;memset(M,0,sizeof M);for(auto&p:e){if(p.first==p.second)M[p.first][p.first]++;else{M[p.first][p.second]++;M[p.second][p.first]++;}}
  vector<int> col(V);for(int v=0;v<V;v++){int s=0;for(int w=0;w<V;w++)if(w!=v)s+=M[v][w];col[v]=M[v][v]*64+s;}has=false;refine(col);search(col);return best;}};
static Can C;
static G dec(const string&s){int V=s[0];G e;int p=2;auto nx=[&](){int b=(unsigned char)s[p/2];int x=p&1?b&15:b>>4;p++;return x;};for(int i=0;i<V;i++)for(int j=i;j<V;j++){int x=nx();while(x--)e.push_back({i,j});}return e;}
typedef unordered_set<string> Set;
static Set cubic(int c){Set o;if(c==2){o.insert(C.run(2,{{0,1},{0,1},{0,1}}));o.insert(C.run(2,{{0,0},{0,1},{1,1}}));return o;}
 Set p=cubic(c-1);for(auto&s:p){int V=s[0];G e=dec(s);int n=e.size(),a=V,b=V+1;for(int i=0;i<n;i++){G r;for(int k=0;k<n;k++)if(k!=i)r.push_back(e[k]);int u=e[i].first,v=e[i].second;
  G x=r;x.insert(x.end(),{{u,a},{a,v},{a,b},{b,b}});o.insert(C.run(V+2,x));x=r;x.insert(x.end(),{{u,a},{a,b},{a,b},{b,v}});o.insert(C.run(V+2,x));
  for(int j=0;j<i;j++){G y;for(int k=0;k<n;k++)if(k!=i&&k!=j)y.push_back(e[k]);y.insert(y.end(),{{u,a},{a,v},{e[j].first,b},{b,e[j].second},{a,b}});o.insert(C.run(V+2,y));}}}return o;}

#include <omp.h>
#include <cstdint>
#include <ctime>
struct H{uint64_t a,b;};
static H hs(const string&s){uint64_t a=0x9E3779B97F4A7C15ULL^s.size(),b=0xC2B2AE3D27D4EB4FULL+s.size();for(unsigned char c:s){a^=c;a*=0x100000001B3ULL;a^=a>>29;b+=c;b*=0xFF51AFD7ED558CCDULL;b^=b>>32;}a^=b>>7;a*=0x94D049BB133111EBULL;a^=a>>31;b^=a<<3;b*=0xBF58476D1CE4E5B9ULL;b^=b>>30;if(!a&&!b)a=1;return{a,b};}
struct HS{vector<H> t;size_t n=0,m;HS(size_t k=1<<16):t(k,H{0,0}),m(k-1){}
 bool add(H h){if(n*10>t.size()*7){vector<H> o;o.swap(t);t.assign(o.size()*2,H{0,0});m=t.size()-1;for(H&x:o)if(x.a||x.b){size_t p=x.a&m;while(t[p].a||t[p].b)p=(p+1)&m;t[p]=x;}}
  size_t p=h.a&m;while(t[p].a||t[p].b){if(t[p].a==h.a&&t[p].b==h.b)return false;p=(p+1)&m;}t[p]=h;n++;return true;}};
static void put(FILE*f,int V,const G&e){unsigned char b[128];b[0]=V;b[1]=e.size();for(size_t i=0;i<e.size();i++){b[2+2*i]=e[i].first;b[3+2*i]=e[i].second;}fwrite(b,1,2+2*e.size(),f);}
int main(int ac,char**av){int c=atoi(av[1]);string dir=av[2];omp_set_num_threads(atoi(av[3]));time_t t0=time(0);long tot=0;char fn[400];int V=2*(c-1);
 auto name=[&](int v){snprintf(fn,400,"%s/b%d_v%02d.bin",dir.c_str(),c,v);return string(fn);};
 /* cubic level, parallel */
 Set p=cubic(c-1);vector<string> pv(p.begin(),p.end());p.clear();long n=0;{FILE*f=fopen(name(V).c_str(),"wb");HS seen;
 #pragma omp parallel for schedule(dynamic,16)
 for(size_t q=0;q<pv.size();q++){static thread_local Can K;int V0=pv[q][0];G e=dec(pv[q]);int ne=e.size(),a=V0,b=V0+1;vector<pair<H,G>> o;auto add=[&](G&x){string s=K.run(V0+2,x);o.push_back({hs(s),x});};
  for(int i=0;i<ne;i++){G r;for(int k=0;k<ne;k++)if(k!=i)r.push_back(e[k]);int u=e[i].first,v=e[i].second;G x=r;x.insert(x.end(),{{u,a},{a,v},{a,b},{b,b}});add(x);x=r;x.insert(x.end(),{{u,a},{a,b},{a,b},{b,v}});add(x);
   for(int j=0;j<i;j++){G y;for(int k=0;k<ne;k++)if(k!=i&&k!=j)y.push_back(e[k]);y.insert(y.end(),{{u,a},{a,v},{e[j].first,b},{b,e[j].second},{a,b}});add(y);}}
  #pragma omp critical
  for(auto&z:o)if(seen.add(z.first)){put(f,V,z.second);n++;}}
 fclose(f);}
 while(n>0){tot+=n;printf("V=%d %ld (total %ld) %ld s\n",V,n,tot,(long)(time(0)-t0));fflush(stdout);snprintf(fn,400,"%s/b%d_v%02d.ok",dir.c_str(),c,V);{FILE*g=fopen(fn,"w");fprintf(g,"%ld\n",n);fclose(g);}if(V==1)break;
  FILE*in=fopen(name(V).c_str(),"rb");FILE*f=fopen(name(V-1).c_str(),"wb");HS seen;long nn=0;const int B=1<<15;vector<G> bt;bool eof=false;
  while(!eof){bt.clear();while((int)bt.size()<B){int v=fgetc(in);if(v==EOF){eof=true;break;}int E=fgetc(in);G e(E);for(auto&x:e){x.first=fgetc(in);x.second=fgetc(in);}bt.push_back(e);}
   vector<vector<pair<H,G>>> out(bt.size());
   #pragma omp parallel for schedule(dynamic,64)
   for(size_t q=0;q<bt.size();q++){static thread_local Can K;G e=bt[q];for(auto&x:e)if(x.first>x.second)swap(x.first,x.second);sort(e.begin(),e.end());
    for(size_t i=0;i<e.size();i++){if(i&&e[i]==e[i-1])continue;int u=e[i].first,v=e[i].second;if(u==v)continue;G x;for(size_t k=0;k<e.size();k++)if(k!=i){auto g=[&](int q){return q==v?u:(q>v?q-1:q);};x.push_back({g(e[k].first),g(e[k].second)});}out[q].push_back({hs(K.run(V-1,x)),x});}}
   for(auto&o:out)for(auto&z:o)if(seen.add(z.first)){put(f,V-1,z.second);nn++;}}
  fclose(in);fclose(f);n=nn;V--;}
 printf("c=%d total %ld  %ld s\n",c,tot,(long)(time(0)-t0));}
