#include "kval.h"
using namespace std; mt19937_64 rg; static double rnd(){return (rg()>>11)*0x1p-53;}
static bool conn(int n,U*a){U s=1,f=1,all=n==32?~0u:(1u<<n)-1;while(f){U x=0;for(U g=f;g;g&=g-1)x|=a[__builtin_ctz(g)];f=x&~s;s|=x;}return s==all;}
int main(int c,char**v){int n=atoi(v[1]);rg.seed(atol(v[2])*1000+n);long IT=atol(v[3]);int runs=atoi(v[4]);double best=-1;U B[32];int hit=0;
 for(int r=0;r<runs;r++){U a[32];double cur;double p=.15+.5*rnd();do{for(int i=0;i<n;i++)a[i]=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(rnd()<p)a[i]|=1u<<j,a[j]|=1u<<i;cur=conn(n,a)?Kval(n,a):-1;p=min(.9,p+.01);}while(cur<0);
  double T0=.02*n*n*n/297+.3,rb=cur;U RB[32];memcpy(RB,a,sizeof a);
  for(long k=0;k<IT;k++){double T=T0*pow(.002,double(k)/IT);U s[32];memcpy(s,a,sizeof s);int m=1+(rnd()<.5)+(rnd()<.25);double w=rnd();
    if(w<.15){ // rewire a vertex: copy neighbourhood of another
      int x=rg()%n,y=rg()%n;if(x==y)continue;for(int i=0;i<n;i++)if(a[x]>>i&1)a[i]&=~(1u<<x);a[x]=(a[y]|1u<<y)&~(1u<<x);for(int i=0;i<n;i++)if(a[x]>>i&1)a[i]|=1u<<x;m=rnd()<.3;}
    while(m--){int x=rg()%n,y=rg()%n;if(x==y)continue;if(rnd()<.4&&a[x]){int z;do z=rg()%n;while(!(a[x]>>z&1));if(z!=y&&!(a[x]>>y&1)){a[x]^=1u<<z|1u<<y;a[z]^=1u<<x;a[y]^=1u<<x;continue;}}a[x]^=1u<<y;a[y]^=1u<<x;}
    double K=conn(n,a)?Kval(n,a):-1;if(K>=0&&(K>=cur||rnd()<exp((K-cur)/T)))cur=K;else memcpy(a,s,sizeof s);
    if(cur>rb+1e-9)rb=cur,memcpy(RB,a,sizeof a);}
  if(rb>best+1e-7)best=rb,hit=1,memcpy(B,RB,sizeof B);else if(rb>best-1e-7)hit++;}
 printf("n=%d K=%.9f K/n^3*297=%.4f hits=%d/%d edges:",n,best,best*297/n/n/n,hit,runs);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(B[i]>>j&1)printf(" %d-%d",i,j);puts("");}
