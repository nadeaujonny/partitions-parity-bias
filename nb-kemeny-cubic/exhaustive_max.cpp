#include "kval.h"
static std::vector<std::pair<double,std::vector<U>>> top; static long cnt=0; static int gn;
extern "C" void myproc(FILE*,unsigned*g,int n){U a[32];gn=n;for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n);double k=Kval(n,a);cnt++;if(k<0)return;
  if(top.size()<12||k>top.back().first){top.push_back({k,std::vector<U>(a,a+n)});std::sort(top.begin(),top.end(),[](auto&x,auto&y){return x.first>y.first;});if(top.size()>12)top.pop_back();}}
extern "C" void mysum(unsigned long long,double){printf("COUNT n=%d %ld\n",gn,cnt);for(auto&t:top){printf("K %.10f n=%d :",t.first,gn);for(int u=0;u<gn;u++)for(int v=u+1;v<gn;v++)if(t.second[u]>>v&1)printf(" %d-%d",u,v);puts("");}fflush(stdout);}
