// per class: maximal block resistance / k ; also a==b
#include <bits/stdc++.h>
typedef unsigned U; static int gn; struct T{double r;std::string s;}; static std::vector<T> top; static long cnt=0;
static inline double hh(int d){return .5-1./d;}
static double RR(int n,const U*a,const int*deg,int s,int t){ double M[16][16],h[16];
  if(s==t)return 2*hh(deg[s]+2);
  for(int i=0;i<n;i++){h[i]=hh(deg[i]+(i==s)+(i==t));for(int j=0;j<n;j++)M[i][j]=0;}
  for(int u=0;u<n;u++)for(U f=a[u]>>(u+1)<<(u+1);f;f&=f-1){int v=__builtin_ctz(f);double g=1/(h[u]+h[v]+1e-9);M[u][u]+=g;M[v][v]+=g;M[u][v]-=g;M[v][u]-=g;}
  bool used[16]={0};used[s]=used[t]=true;
  for(int k=0;k<n;k++){if(used[k])continue;used[k]=true;double p=1/M[k][k];for(int i=0;i<n;i++)if(i!=k&&(!used[i]||i==s||i==t)){double f=M[i][k]*p;if(f!=0)for(int j=0;j<n;j++)if(!used[j]||j==s||j==t)M[i][j]-=f*M[k][j];}}
  return h[s]+h[t]+1/M[s][s];}
static int MIND=2;
extern "C" void myproc(FILE*,unsigned*g,int n){static bool init=false;if(!init){init=true;if(getenv("MIND"))MIND=atoi(getenv("MIND"));}
  U a[32];int d[32];gn=n;for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n);int low=0,lv[32];for(int i=0;i<n;i++){d[i]=__builtin_popcount(a[i]);if(d[i]<MIND)lv[low++]=i;}cnt++;
  if(low>2)return;
  for(int s=0;s<n;s++)for(int t=s;t<n;t++){bool ok=true;for(int i=0;i<low;i++){int v=lv[i];if(d[v]+(v==s)+(v==t)<MIND)ok=false;}if(!ok)continue;
    double r=RR(n,a,d,s,t);if(top.size()<4||r>top.back().r+1e-7){bool dup=false;for(auto&x:top)if(fabs(x.r-r)<1e-7)dup=true;if(dup)continue;
      std::string S=std::to_string(s)+","+std::to_string(t)+":";for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(a[u]>>v&1)S+=" "+std::to_string(u)+"-"+std::to_string(v);
      top.push_back({r,S});std::sort(top.begin(),top.end(),[](const T&x,const T&y){return x.r>y.r;});if(top.size()>4)top.pop_back();}}}
extern "C" void mysum(unsigned long long,double){printf("k=%d graphs=%ld\n",gn,cnt);for(int i=0;i<2&&i<(int)top.size();i++)printf("   R=%.8f R/k=%.6f  %s\n",top[i].r,top[i].r/gn,top[i].s.c_str());fflush(stdout);}
